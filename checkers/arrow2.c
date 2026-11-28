/* arrow2.c -- Method 2 (independent of arrow1): decide F -> (P3, C_n).
 * Enumerates every MAXIMAL matching M of F (every matching is contained in one, and deleting
 * fewer edges only helps), and for each tests whether F - M is Hamiltonian using a separate
 * backtracking Hamiltonicity test (start at a minimum-degree vertex, extend path, prune when an
 * unvisited vertex has < 2 usable neighbours). F arrows iff every F - M is Hamiltonian.
 * Input graph6 on stdin; prints arrowing graphs; stats on stderr.
 * Writes nothing else. No prefilters except an explicit min-degree>=3 test (necessary: a vertex
 * of degree <=2 loses an edge to a one-edge matching; degree<=1 trivially fails).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 32
static int n;
static uint32_t A[MAXN];      /* adjacency of F */
static uint32_t H[MAXN];      /* adjacency of F - M */
static int g6(const char*s){
  const unsigned char*p=(const unsigned char*)s; if(*p=='>')return -1;
  n=*p++-63; memset(A,0,sizeof A); int k=0,x=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(k==0){x=*p++-63;k=6;} k--; if((x>>k)&1){A[i]|=1u<<j;A[j]|=1u<<i;} }
  return 0;
}
/* Hamiltonicity of H by backtracking */
static int start;
static int ham_ext(int v, uint32_t vis, int len){
  if(len==n) return (H[v]>>start)&1;
  uint32_t full=(n==32)?0xffffffffu:((1u<<n)-1);
  uint32_t unv = full & ~vis;
  /* prune: every unvisited vertex needs >=2 neighbours among (unvisited U {v, start}),
     counting v and start as possible attachment points */
  uint32_t allow = unv | (1u<<v) | (1u<<start);
  uint32_t t=unv; while(t){ int w=__builtin_ctz(t); t&=t-1; if(__builtin_popcount(H[w]&allow & ~(1u<<w))<2) return 0; }
  uint32_t c=H[v]&unv;
  while(c){ int w=__builtin_ctz(c); c&=c-1; if(ham_ext(w,vis|(1u<<w),len+1)) return 1; }
  return 0;
}
static int hamiltonian(void){
  int best=0,bd=99; for(int i=0;i<n;i++){int d=__builtin_popcount(H[i]); if(d<2) return 0; if(d<bd){bd=d;best=i;}}
  start=best; return ham_ext(start,1u<<start,1);
}
/* enumerate maximal matchings: process vertices in order; for the lowest vertex v not yet decided,
   either match v with a free neighbour u>... or leave v unmatched (then all its neighbours must end
   up matched for maximality -- checked at the end). */
static int bad; /* set when a matching kills all HCs */
static long long nmatch;
static uint32_t matched;
static int medge_u[MAXN], medge_v[MAXN], mk;
static void check_matching(void){
  /* maximality: no edge with both ends unmatched */
  for(int i=0;i<n;i++) if(!((matched>>i)&1) && (A[i]&~matched)) return;
  nmatch++;
  memcpy(H,A,sizeof H);
  for(int t=0;t<mk;t++){ H[medge_u[t]]&=~(1u<<medge_v[t]); H[medge_v[t]]&=~(1u<<medge_u[t]); }
  if(!hamiltonian()) bad=1;
}
static void enum_m(int v, uint32_t decided){
  if(bad) return;
  while(v<n && ((decided>>v)&1)) v++;
  if(v==n){ check_matching(); return; }
  /* option: match v with an undecided neighbour u */
  uint32_t c=A[v]&~decided&~(1u<<v);
  while(c){ int u=__builtin_ctz(c); c&=c-1;
    matched|=(1u<<v)|(1u<<u); medge_u[mk]=v; medge_v[mk]=u; mk++;
    enum_m(v+1, decided|(1u<<v)|(1u<<u));
    mk--; matched&=~((1u<<v)|(1u<<u));
    if(bad) return;
  }
  /* option: v unmatched */
  enum_m(v+1, decided|(1u<<v));
}
int main(void){
  char line[1024]; long long tot=0,pass=0,lowdeg=0;
  while(fgets(line,sizeof line,stdin)){
    line[strcspn(line,"\r\n")]=0; if(!line[0]) continue; if(g6(line)) continue; tot++;
    int ok=1; for(int i=0;i<n;i++) if(__builtin_popcount(A[i])<3) ok=0;
    if(!ok){ lowdeg++; continue; }
    bad=0; matched=0; mk=0; enum_m(0,0);
    if(!bad){ pass++; printf("%s\n",line); }
  }
  fprintf(stderr,"arrow2: read %lld, lowdeg %lld, ARROW %lld, maximal-matchings-checked %lld\n",tot,lowdeg,pass,nmatch);
  return 0;
}
