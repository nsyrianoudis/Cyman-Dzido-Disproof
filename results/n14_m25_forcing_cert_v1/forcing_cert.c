/* forcing_cert.c -- certificate-logging copy of forcing.c (the original is left unchanged).
 *
 * Same decision procedure as forcing.c: for each graph F, search the empty matching
 * then all maximal matchings until one M yields a local forcing contradiction in F-M.
 * For every certified graph, write one replayable certificate line to stdout.
 * Graphs with no certificate are written to the file given by -u (default: none).
 * Stats on stderr.
 *
 * Certificate format v1, one line, four whitespace-separated fields:
 *   <graph6> <M> <T> <X>
 *   M  matching edges, "u-v,u-v,..." with u<v, or "-" if M is empty
 *   T  forcing trace, "Fu-v,Du-v,..." in the order steps were applied, or "-" if empty
 *      F = force an edge (rule (i): a current-degree-2 vertex forces both its edges)
 *      D = delete an edge (rule (ii): a vertex with 2 forced edges deletes its other edges)
 *   X  contradiction: "d:v" (deg(v)<2), "f:v" (>2 forced edges at v),
 *      or "c:v0-v1-...-v{k-1}" (forced cycle of length k, 3<=k<n, walk order)
 *
 * Options: -3  restrict M to edges with a degree-3 endpoint (same as forcing.c)
 *          -d D  cap propagation at D rounds (sound for any D; same as forcing.c)
 *          -u FILE  write uncertified graph6 to FILE
 *
 * Rules: proof-obstacles.md §3, Lemma FC0. Full format spec: meta-work/CERT_FORMAT.md.
 * Fail-loud (Referee R-C): if a trace would exceed MAXSTEPS steps, or a forced cycle has more
 * than 31 vertices, the program prints an error and exits with status 3 (no silent truncation).
 */
#include <stdio.h>
#include <string.h>
#include <stdint.h>
#include <stdlib.h>

static int n;
static uint32_t A[32], AM[32];
static int maxround=1000, only3=0;

typedef struct { char typ; int u,v; } Step;
#define MAXSTEPS 256
static Step steps[MAXSTEPS];
static void too_long(void){ fprintf(stderr,"forcing_cert: FATAL trace exceeds %d steps\n",MAXSTEPS); exit(3); }
static int nsteps, why, why_v, why_cyc[32], why_clen;

static int contra(uint32_t *H){
  nsteps=0; why=0; why_v=-1; why_clen=0;
  uint32_t Fo[32]; memset(Fo,0,sizeof Fo);
  int ch=1, round=0;
  while(ch && round<maxround){
    ch=0; round++;
    for(int v=0;v<n;v++){
      int d=__builtin_popcount(H[v]);
      if(d<2){ why='d'; why_v=v; return 1; }
      if(d==2 && Fo[v]!=H[v]){
        for(uint32_t c=H[v]&~Fo[v];c;c&=c-1){
          int w=__builtin_ctz(c);
          if(!((Fo[v]>>w)&1)){
            int a=v<w?v:w, b=v<w?w:v;
            if(nsteps>=MAXSTEPS) too_long();
            steps[nsteps++] = (Step){'F',a,b};
          }
          Fo[v]|=1u<<w; Fo[w]|=1u<<v;
        }
        ch=1;
      }
      int f=__builtin_popcount(Fo[v]);
      if(f>2){ why='f'; why_v=v; return 1; }
      if(f==2 && H[v]!=Fo[v]){
        for(uint32_t c=H[v]&~Fo[v];c;c&=c-1){
          int w=__builtin_ctz(c);
          int a=v<w?v:w, b=v<w?w:v;
          if(nsteps>=MAXSTEPS) too_long();
            steps[nsteps++] = (Step){'D',a,b};
          H[w]&=~(1u<<v);
        }
        H[v]=Fo[v];
        ch=1;
      }
    }
  }
  uint32_t seen=0;
  for(int v=0;v<n;v++){
    if((seen>>v)&1) continue;
    uint32_t comp=1u<<v, fr=1u<<v;
    while(fr){int x=__builtin_ctz(fr); fr&=fr-1; uint32_t nb=Fo[x]&~comp; comp|=nb; fr|=nb;}
    seen|=comp;
    int cyc=1;
    for(uint32_t t=comp;t;t&=t-1){int x=__builtin_ctz(t); if(__builtin_popcount(Fo[x])!=2) cyc=0;}
    int sz=__builtin_popcount(comp);
    if(cyc && sz>=3 && sz<n){
      why='c'; why_clen=0;
      int start=__builtin_ctz(comp), cur=start, prev=-1;
      for(int i=0;i<sz;i++){
        if(why_clen>=32){ fprintf(stderr,"forcing_cert: FATAL cycle too long\n"); exit(3); }
        why_cyc[why_clen++]=cur;
        uint32_t nb=Fo[cur];
        int a=__builtin_ctz(nb);
        int b=__builtin_ctz(nb&~(1u<<a));
        int nxt=(a==prev)?b:a;
        prev=cur; cur=nxt;
      }
      return 1;
    }
  }
  return 0;
}

static uint32_t mt;
static int mu[16], mv[16], mk, found;
static int cert_mu[16], cert_mv[16], cert_mk;

static void emit_cert(const char *g6){
  fputs(g6, stdout);
  fputc(' ', stdout);
  if(cert_mk==0) fputc('-', stdout);
  else {
    for(int i=0;i<cert_mk;i++){
      int a=cert_mu[i], b=cert_mv[i];
      if(a>b){int t=a;a=b;b=t;}
      if(i) fputc(',', stdout);
      fprintf(stdout, "%d-%d", a, b);
    }
  }
  fputc(' ', stdout);
  if(nsteps==0) fputc('-', stdout);
  else {
    for(int i=0;i<nsteps;i++){
      if(i) fputc(',', stdout);
      fprintf(stdout, "%c%d-%d", steps[i].typ, steps[i].u, steps[i].v);
    }
  }
  fputc(' ', stdout);
  if(why=='d' || why=='f') fprintf(stdout, "%c:%d", why, why_v);
  else if(why=='c'){
    fputc('c', stdout); fputc(':', stdout);
    for(int i=0;i<why_clen;i++){
      if(i) fputc('-', stdout);
      fprintf(stdout, "%d", why_cyc[i]);
    }
  }
  else fputc('?', stdout);
  fputc('\n', stdout);
}

static void save_cert_state(void){
  cert_mk=mk;
  for(int i=0;i<mk;i++){ cert_mu[i]=mu[i]; cert_mv[i]=mv[i]; }
}

static void leaf(void){
  for(int i=0;i<n;i++) if(!((mt>>i)&1)&&(AM[i]&~mt)) return;
  uint32_t H[32]; memcpy(H,A,sizeof H);
  for(int t=0;t<mk;t++){ H[mu[t]]&=~(1u<<mv[t]); H[mv[t]]&=~(1u<<mu[t]); }
  if(contra(H)){ found=1; save_cert_state(); }
}

static void rec(int v,uint32_t dec){
  if(found) return;
  while(v<n&&((dec>>v)&1)) v++;
  if(v==n){ leaf(); return; }
  for(uint32_t c=AM[v]&~dec;c;c&=c-1){
    int u=__builtin_ctz(c);
    mt|=(1u<<v)|(1u<<u); mu[mk]=v; mv[mk]=u; mk++;
    rec(v+1, dec|(1u<<v)|(1u<<u));
    mk--; mt&=~((1u<<v)|(1u<<u));
    if(found) return;
  }
  rec(v+1, dec|(1u<<v));
}

int main(int argc,char**argv){
  const char *uncert_path=NULL;
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"-3")) only3=1;
    else if(!strcmp(argv[i],"-d")) maxround=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-u") && i+1<argc) uncert_path=argv[++i];
  }
  FILE *uf=NULL;
  if(uncert_path){
    uf=fopen(uncert_path,"w");
    if(!uf){ perror(uncert_path); return 2; }
  }
  setvbuf(stdout, NULL, _IOFBF, 1<<20);
  char s[1024];
  long long r=0, nc=0, ncert=0;
  while(fgets(s,sizeof s,stdin)){
    s[strcspn(s,"\r\n")]=0;
    if(!s[0]||s[0]=='>') continue;
    r++;
    const unsigned char *q=(const unsigned char*)s;
    n=*q++-63;
    if(n>31){ fprintf(stderr,"n>31 unsupported\n"); return 2; }
    memset(A,0,sizeof A);
    int k=0,x=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){
      if(k==0){ x=*q++-63; k=6; }
      k--;
      if((x>>k)&1){ A[i]|=1u<<j; A[j]|=1u<<i; }
    }
    memcpy(AM,A,sizeof A);
    if(only3){
      for(int i=0;i<n;i++){
        if(__builtin_popcount(A[i])!=3){
          uint32_t c3=0;
          for(int j=0;j<n;j++) if(__builtin_popcount(A[j])==3) c3|=1u<<j;
          AM[i]=A[i]&c3;
        }
      }
    }
    found=0; mt=0; mk=0; cert_mk=0;
    { uint32_t H[32]; memcpy(H,A,sizeof H); if(contra(H)){ found=1; save_cert_state(); } }
    if(!found) rec(0,0);
    if(found){ ncert++; emit_cert(s); }
    else { nc++; if(uf){ fputs(s,uf); fputc('\n',uf); } }
  }
  if(uf) fclose(uf);
  fprintf(stderr,"forcing_cert: read %lld, certificates %lld, no-certificate %lld\n", r, ncert, nc);
  return 0;
}
