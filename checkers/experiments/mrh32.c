/* mrh.c -- Method 3 (lazy / counterexample-guided), written independently of src/arrow1.c and src/arrow2.c.
 * Decides, for a graph F on n >= 4 vertices (graph6 on stdin), whether F -> (P3, C_n), i.e. whether
 * F - M is Hamiltonian for EVERY matching M of F ("matching-robust Hamiltonian", MRH).
 *
 * Algorithm (exact):
 *   L := {} (a list of Hamiltonian cycles of F, as edge bitmasks)
 *   loop:
 *     search for a matching M of F that meets every cycle in L (exhaustive branching);
 *     if none exists  -> every matching misses some HC in L, so F - M keeps that HC: F is MRH.  ACCEPT.
 *     else test F - M for a Hamiltonian cycle (exhaustive backtracking);
 *       if none -> M is a certificate that F is not MRH.  REJECT (certificate re-verified by an
 *                 independent second Hamiltonicity routine when -v is given).
 *       else add the found HC to L (it is new, since M meets all old ones) and repeat.
 * Terminates because F has finitely many HCs.
 * Output: graph6 of every MRH graph on stdout. Stats line on stderr.
 * Options: -v  re-verify each rejection certificate with a second, DP-based Hamiltonicity test (slow-ish, n<=20).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64; typedef uint32_t u32;
#define MAXN 32
#define MAXCYC 1000000
static int n, m;
static u32 adj[MAXN];
static int eu[64], ev[64], eid[MAXN][MAXN];
static u64 cycles[MAXCYC]; static int ncyc;

static int readg6(const char *s){
  const unsigned char *p=(const unsigned char*)s;
  if(*p=='>') return -1;
  n=*p++-63; if(n<1||n>MAXN) return -3;
  memset(adj,0,sizeof adj); int k=0,x=0;
  for(int j=1;j<n;j++) for(int i=0;i<j;i++){ if(!k){x=*p++-63;k=6;} k--; if((x>>k)&1){adj[i]|=1u<<j; adj[j]|=1u<<i;} }
  m=0; for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if((adj[i]>>j)&1){ if(m==64) return -2; eu[m]=i; ev[m]=j; eid[i][j]=eid[j][i]=m; m++; }
  return 0;
}
/* ---------- Hamiltonian cycle search in H (backtracking), returns edge mask in *out ---------- */
static u32 H[MAXN]; static int hs; static int hpath[MAXN];
static int hext(int v, u32 vis, int len){
  if(len==n){ if((H[v]>>hs)&1){ hpath[len-1]=v; return 1;} return 0; }
  u32 full=(1u<<n)-1, unv=full&~vis;
  u32 endpts=(1u<<v)|(1u<<hs);
  /* prune: each unvisited vertex needs >=2 neighbours in unvisited U {v,hs}; if exactly the forced ... */
  u32 t=unv; while(t){ int w=__builtin_ctz(t); t&=t-1; u32 a=H[w]&(unv|endpts); if(__builtin_popcount(a)<2) return 0; }
  hpath[len-1]=v;
  u32 c=H[v]&unv;
  /* if some unvisited neighbour w of v has only 2 options and one of them is v, prefer it (forced) */
  while(c){ int w=__builtin_ctz(c); c&=c-1; if(hext(w,vis|(1u<<w),len+1)) return 1; }
  return 0;
}
static int hamcycle(u64 removed, u64 *out){
  for(int i=0;i<n;i++) H[i]=adj[i];
  for(int e=0;e<m;e++) if((removed>>e)&1){ H[eu[e]]&=~(1u<<ev[e]); H[ev[e]]&=~(1u<<eu[e]); }
  int best=-1,bd=99; for(int i=0;i<n;i++){ int d=__builtin_popcount(H[i]); if(d<2) return 0; if(d<bd){bd=d;best=i;} }
  hs=best;
  if(!hext(hs,1u<<hs,1)) return 0;
  u64 c=0; for(int i=0;i<n;i++){ int a=hpath[i], b=hpath[(i+1)%n]; c|=1ULL<<eid[a][b]; }
  *out=c; return 1;
}
/* independent check: Held-Karp style DP over subsets containing vertex 0 */
static unsigned char *dp; /* dp[S*n+v] reachable path from 0 covering S ending at v */
static int ham_dp(u64 removed){
  u32 G[MAXN]; for(int i=0;i<n;i++) G[i]=adj[i];
  for(int e=0;e<m;e++) if((removed>>e)&1){ G[eu[e]]&=~(1u<<ev[e]); G[ev[e]]&=~(1u<<eu[e]); }
  size_t N=(size_t)1<<n; if(!dp) dp=malloc(((size_t)1<<20)*20 > N*n ? ((size_t)1<<20)*20 : N*n);
  u32 *R=(u32*)malloc(sizeof(u32)*N); /* R[S] = set of end vertices */
  memset(R,0,sizeof(u32)*N); R[1]=1;
  for(size_t S=1;S<N;S+=2){ u32 e=R[S]; if(!e) continue; u32 t=e; while(t){ int v=__builtin_ctz(t); t&=t-1; u32 nx=G[v]&~(u32)S; while(nx){int w=__builtin_ctz(nx); nx&=nx-1; R[S|(1u<<w)]|=1u<<w;} } }
  int ok = (R[N-1] & G[0]) != 0; free(R); return ok;
}
/* ---------- matching hitting all cycles in list ---------- */
static long long hnodes;
static int hitsearch(int *idx, int k, u32 usedv, u64 forb, u64 M, u64 *outM, int *buf){
  hnodes++;
  if(k==0){ *outM=M; return 1; }
  int bestc=999; u64 bestav=0;
  for(int t=0;t<k;t++){ u64 c=cycles[idx[t]]&~forb, av=0;
    while(c){ int e=__builtin_ctzll(c); c&=c-1; if(!(((usedv>>eu[e])|(usedv>>ev[e]))&1)) av|=1ULL<<e; }
    int pc=__builtin_popcountll(av); if(pc<bestc){bestc=pc;bestav=av; if(!pc) return 0;} }
  u64 av=bestav;
  while(av){ int e=__builtin_ctzll(av); av&=av-1;
    int k2=0; for(int t=0;t<k;t++) if(!((cycles[idx[t]]>>e)&1)) buf[k2++]=idx[t];
    if(hitsearch(buf,k2,usedv|(1u<<eu[e])|(1u<<ev[e]),forb,M|(1ULL<<e),outM,buf+k2)) return 1;
    forb|=1ULL<<e; /* later branches: e not in M */
  }
  return 0;
}
static int *ibuf; static size_t ibufcap;
/* returns 1 if MRH; 0 otherwise (cert in *cert) ; -1 if no HC at all */
static int decide(u64 *cert, int *iters){
  ncyc=0; *iters=0; u64 M=0;
  for(;;){
    u64 c; (*iters)++;
    if(!hamcycle(M,&c)){ *cert=M; return ncyc==0 ? -1 : 0; }
    if(ncyc==MAXCYC){ fprintf(stderr,"MAXCYC exceeded\n"); exit(3); }
    cycles[ncyc++]=c;
    size_t need=(size_t)ncyc*(n/2+2)+16; if(need>ibufcap){ ibufcap=2*need; ibuf=realloc(ibuf,ibufcap*sizeof(int)); }
    for(int t=0;t<ncyc;t++) ibuf[t]=t;
    if(!hitsearch(ibuf,ncyc,0,0,0,&M,ibuf+ncyc)) return 1;
  }
}
int main(int argc,char**argv){
  int verify=0; for(int i=1;i<argc;i++) if(!strcmp(argv[i],"-v")) verify=1;
  static char line[4096]; long long tot=0,nohc=0,mrh=0,rej=0,itsum=0,maxit=0;
  while(fgets(line,sizeof line,stdin)){
    line[strcspn(line,"\r\n")]=0; if(!line[0]) continue;
    int r=readg6(line); if(r==-1) continue; if(r<0){ fprintf(stderr,"bad input %d\n",r); return 2; }
    tot++; u64 cert; int it;
    int d=decide(&cert,&it); itsum+=it; if(it>maxit) maxit=it;
    if(d==1){ mrh++; printf("%s\n",line); fflush(stdout); }
    else { if(d==-1) nohc++; else rej++;
      if(verify){ /* certificate must be a matching and F-cert must be non-Hamiltonian */
        u32 cov=0; for(int e=0;e<m;e++) if((cert>>e)&1){ if(((cov>>eu[e])|(cov>>ev[e]))&1){fprintf(stderr,"CERT NOT MATCHING %s\n",line);return 4;} cov|=(1u<<eu[e])|(1u<<ev[e]); }
        if(ham_dp(cert)){ fprintf(stderr,"CERT FAILS (DP finds HC) %s\n",line); return 4; }
      }
    }
  }
  fprintf(stderr,"mrh: read %lld nonHam %lld rejected_by_matching %lld MRH %lld iters_total %lld iters_max %lld hitnodes %lld\n",tot,nohc,rej,mrh,itsum,maxit,hnodes);
  return 0;
}
