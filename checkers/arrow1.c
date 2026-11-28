/* arrow1.c -- Method 1: decide F -> (P3, C_n) for graphs F on n vertices.
 * F -> (P3,C_n)  <=>  for every matching M of F, F - M has a Hamiltonian cycle
 *               <=>  there is NO matching M meeting every Hamiltonian cycle of F.
 * Algorithm: enumerate all Hamiltonian cycles of F (as edge bitmasks), then search for a
 * matching that hits all of them (branching on the edges of an unhit cycle).
 * Input: graph6 on stdin. Output: graphs that arrow (graph6) on stdout; stats on stderr.
 * Options: -a  apply no prefilter (default applies none; filters only with -f)
 *          -c  SELF-VERIFYING certificate prefilter (sound, independent of any lemma): for each vertex w with >=3 neighbours
 *              x,y,z of degree 3, try every choice of one non-w edge at each of x,y,z; if the chosen edges form a matching M, compute
 *              G-M and reject G only if G-M visibly has no HC: some vertex of degree < 2, or some vertex with >= 3 neighbours of degree 2.
 *              (Each such check is a valid non-Hamiltonicity certificate, so rejection is always correct.)
 *          -f  apply Lemma-A prefilter (NOT ADMISSIBLE for computed claims, SPEC 4b ruling 1) (reject if some vertex has >=3 neighbours of degree 3,
 *              or min degree < 3). Used only for speed; validated against no-filter runs.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
#define MAXN 32
static int n, m;
static uint32_t adj[MAXN];
static int eu[64], ev[64];
static int eid[MAXN][MAXN];
static u64 *cyc; static size_t ncyc, capcyc;
static long long cyclimit = 50000000LL;

static int parse_g6(const char *s){
  const unsigned char *p=(const unsigned char*)s;
  if(*p=='>' ) return -1;
  n = *p++ - 63; if(n>MAXN||n<1) return -1;
  memset(adj,0,sizeof adj);
  int bit=0, val=0;
  for(int j=1;j<n;j++) for(int i=0;i<j;i++){
    if(bit==0){ val = *p++ - 63; bit=6; }
    bit--;
    if((val>>bit)&1){ adj[i]|=1u<<j; adj[j]|=1u<<i; }
  }
  m=0;
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(adj[i]>>j&1){ if(m>=64) return -2; eu[m]=i; ev[m]=j; eid[i][j]=eid[j][i]=m; m++; }
  return 0;
}
static void addcyc(u64 c){
  if(ncyc==capcyc){ capcyc = capcyc? 2*capcyc: 1024; cyc = realloc(cyc, capcyc*sizeof(u64)); }
  cyc[ncyc++]=c;
}
static int path[MAXN];
static void hc_dfs(int v, uint32_t vis, int len, u64 em){
  if(len==n){
    if(adj[v]&1u){ /* close to 0; count each cycle once: require path[1] < path[n-1] */
      if(path[1] < v) addcyc(em | (1ULL<<eid[v][0]));
    }
    return;
  }
  uint32_t c = adj[v] & ~vis;
  while(c){ int w=__builtin_ctz(c); c&=c-1;
    path[len]=w;
    hc_dfs(w, vis|(1u<<w), len+1, em | (1ULL<<eid[v][w]));
  }
}
/* search for matching hitting all cycles in list idx[0..k) */
static long long nodes;
static int hit(size_t *idx, size_t k, uint32_t usedv, u64 forb, size_t *buf){
  nodes++;
  if(k==0) return 1;
  /* pick cycle with fewest available edges */
  size_t best=0; int bestc=1000; u64 bestav=0;
  for(size_t t=0;t<k;t++){
    u64 c = cyc[idx[t]] & ~forb; u64 av=0; 
    while(c){ int e=__builtin_ctzll(c); c&=c-1; if(!((usedv>>eu[e])&1) && !((usedv>>ev[e])&1)) av|=1ULL<<e; }
    int pc=__builtin_popcountll(av);
    if(pc<bestc){ bestc=pc; best=t; bestav=av; if(pc==0) return 0; }
  }
  (void)best;
  u64 av=bestav; u64 f=forb;
  while(av){ int e=__builtin_ctzll(av); av&=av-1;
    size_t k2=0; size_t *nidx=buf; 
    for(size_t t=0;t<k;t++) if(!((cyc[idx[t]]>>e)&1)) nidx[k2++]=idx[t];
    if(hit(nidx,k2, usedv|(1u<<eu[e])|(1u<<ev[e]), f, buf+k2)) return 1;
    f |= 1ULL<<e;
  }
  return 0;
}

static int visibly_nonham(uint32_t *H){
  int d[MAXN]; uint32_t d2=0;
  for(int i=0;i<n;i++){ d[i]=__builtin_popcount(H[i]); if(d[i]<2) return 1; if(d[i]==2) d2|=1u<<i; }
  for(int i=0;i<n;i++) if(__builtin_popcount(H[i]&d2)>=3) return 1;
  return 0;
}
static long long certified;
static int cert_filter(void){
  int deg[MAXN]; uint32_t d3=0; for(int i=0;i<n;i++){ deg[i]=__builtin_popcount(adj[i]); if(deg[i]==3) d3|=1u<<i; }
  for(int w=0;w<n;w++){
    uint32_t N3=adj[w]&d3; if(__builtin_popcount(N3)<3) continue;
    int L[MAXN],k=0; for(uint32_t c=N3;c;c&=c-1) L[k++]=__builtin_ctz(c);
    for(int a=0;a<k;a++)for(int b=a+1;b<k;b++)for(int c=b+1;c<k;c++){
      int X[3]={L[a],L[b],L[c]};
      int opt[3][2];
      for(int t=0;t<3;t++){ int q=0; for(uint32_t cc=adj[X[t]]&~(1u<<w);cc;cc&=cc-1) opt[t][q++]=__builtin_ctz(cc); }
      for(int msk=0;msk<8;msk++){
        int eu2[3],ev2[3]; uint32_t used=0; int ok=1; int ne=0;
        for(int t=0;t<3&&ok;t++){ int p=X[t], q=opt[t][(msk>>t)&1];
          int dup=0; for(int r=0;r<ne;r++) if((eu2[r]==p&&ev2[r]==q)||(eu2[r]==q&&ev2[r]==p)) dup=1;
          if(dup) continue;
          if(((used>>p)&1)||((used>>q)&1)){ ok=0; break; }
          used|=(1u<<p)|(1u<<q); eu2[ne]=p; ev2[ne]=q; ne++; }
        if(!ok) continue;
        uint32_t H[MAXN]; memcpy(H,adj,sizeof H);
        for(int r=0;r<ne;r++){ H[eu2[r]]&=~(1u<<ev2[r]); H[ev2[r]]&=~(1u<<eu2[r]); }
        if(visibly_nonham(H)) return 1;
      }
    }
  }
  return 0;
}
int main(int argc,char**argv){
  int filt=0, cf=0; for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"-f")) filt=1; if(!strcmp(argv[i],"-c")) cf=1; }
  char line[1024]; long long tot=0, pass=0, filtered=0, nohc=0; size_t maxc=0;
  size_t *idxbuf=NULL; size_t idxcap=0;
  while(fgets(line,sizeof line,stdin)){
    line[strcspn(line,"\r\n")]=0; if(!line[0]) continue;
    int r=parse_g6(line); if(r==-1) continue; if(r==-2){ fprintf(stderr,"too many edges\n"); return 2; }
    tot++;
    int deg[MAXN]; int mindeg=99; for(int i=0;i<n;i++){ deg[i]=__builtin_popcount(adj[i]); if(deg[i]<mindeg) mindeg=deg[i]; }
    if(filt){
      if(mindeg<3){ filtered++; continue; }
      uint32_t d3=0; for(int i=0;i<n;i++) if(deg[i]==3) d3|=1u<<i;
      int bad=0; for(int i=0;i<n;i++) if(__builtin_popcount(adj[i]&d3)>=3){ bad=1; break; }
      if(bad){ filtered++; continue; }
    }
    if(cf){ if(mindeg<3){ filtered++; continue; } if(cert_filter()){ certified++; continue; } }
    ncyc=0; path[0]=0; hc_dfs(0,1u,1,0);
    if(ncyc==0){ nohc++; continue; }
    if(ncyc>maxc) maxc=ncyc;
    if(idxcap < ncyc*(size_t)(n/2+2)){ idxcap=ncyc*(size_t)(n/2+2); idxbuf=realloc(idxbuf,idxcap*sizeof(size_t)); }
    for(size_t t=0;t<ncyc;t++) idxbuf[t]=t;
    if(!hit(idxbuf,ncyc,0,0,idxbuf+ncyc)){ pass++; printf("%s\n",line); }
  }
  fprintf(stderr,"arrow1: read %lld, filtered %lld, noHC %lld, ARROW %lld, maxcycles %zu, nodes %lld, certified %lld\n",tot,filtered,nohc,pass,maxc,nodes,certified);
  return 0;
}
