/* verify_mrh.c -- Method 3 (written independently of arrow1.c and arrow2.c).
 * Decides whether F -> (P3, C_n), i.e. whether F - M is Hamiltonian for EVERY matching M of F.
 * Algorithm ("lazy hitting-set branching"): start with M = {}. Find ONE Hamiltonian cycle C of
 * F - M (backtracking DFS). If none exists, M is a witness that F does not arrow. Otherwise any
 * matching M* containing M that kills every Ham cycle must contain an edge of C that is vertex-
 * disjoint from M, so branch on adding each such edge. Visited matchings are memoised (hash set),
 * so each matching is expanded at most once. Completeness: if a killing matching M* exists, the
 * branch that always adds an edge of M* \ M reaches it (|M*| <= n/2 levels).
 * Input: graph6 lines (n <= 32, m <= 64). Output per line: "<g6> ARROWS nodes=<#>" or
 * "<g6> FAILS witness=<edge list>". No prefilters.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static int n, m; static uint32_t A[32]; static int eu[64], ev[64], eid[32][32];
static uint32_t H[32];
static int path[32];
static int dfs(int v, uint32_t vis, int len){
  if(len==n) return (H[v]>>0)&1;
  uint32_t full=(n==32)?0xffffffffu:((1u<<n)-1), unv=full&~vis;
  /* prune: unvisited vertices need >=2 neighbours in unvisited+{v,0}; vertex 0 must keep an unvisited nbr */
  uint32_t ok=unv|(1u<<v)|1u;
  for(uint32_t t=unv;t;t&=t-1){int w=__builtin_ctz(t); if(__builtin_popcount(H[w]&ok)<2) return 0;}
  if(!(H[0]&unv)) return 0;
  uint32_t nb=H[v]&unv;
  while(nb){int w=__builtin_ctz(nb); nb&=nb-1; path[len]=w; if(dfs(w,vis|1u<<w,len+1)) return 1;}
  return 0;
}
static int findHC(u64 M, u64 *cyc){
  for(int v=0;v<n;v++) H[v]=A[v];
  for(int e=0;e<m;e++) if((M>>e)&1){H[eu[e]]&=~(1u<<ev[e]);H[ev[e]]&=~(1u<<eu[e]);}
  path[0]=0; if(!dfs(0,1u,1)) return 0;
  u64 c=0; for(int i=0;i<n;i++){int a=path[i],b=path[(i+1)%n]; c|=1ULL<<eid[a][b];} *cyc=c; return 1;
}
/* hash set of visited matchings */
static u64 *tab; static size_t cap, cnt; static size_t *usedslot;
static int seen(u64 x){ size_t h=(x*0x9E3779B97F4A7C15ULL)>>20; h&=cap-1;
  while(tab[h]){ if(tab[h]==x+1) return 1; h=(h+1)&(cap-1);} tab[h]=x+1; usedslot[cnt]=h; cnt++;
  if(cnt*2>cap){ fprintf(stderr,"hash full\n"); exit(2);} return 0; }
static u64 witness; static int found; static long nodes;
static void rec(u64 M, uint32_t cov){
  if(found||seen(M)) return; nodes++;
  u64 C; if(!findHC(M,&C)){found=1;witness=M;return;}
  for(u64 t=C;t;t&=t-1){int e=__builtin_ctzll(t); if(((cov>>eu[e])&1)||((cov>>ev[e])&1)) continue;
    rec(M|1ULL<<e, cov|1u<<eu[e]|1u<<ev[e]); if(found) return;}
}
int main(){ char s[512]; cap=1ULL<<26; tab=calloc(cap,sizeof(u64)); usedslot=malloc(cap/2*sizeof(size_t));
  while(fgets(s,sizeof s,stdin)){ s[strcspn(s,"\n")]=0; const unsigned char*p=(const unsigned char*)s;
    n=*p++-63; memset(A,0,sizeof A); int k=0,x=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){if(!k){x=*p++-63;k=6;}k--;if((x>>k)&1){A[i]|=1u<<j;A[j]|=1u<<i;}}
    m=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if((A[i]>>j)&1){eid[i][j]=eid[j][i]=m;eu[m]=i;ev[m]=j;m++;}
    if(m>64){printf("%s TOO_MANY_EDGES\n",s);continue;}
    for(size_t i=0;i<cnt;i++) tab[usedslot[i]]=0; cnt=0; found=0; nodes=0; rec(0,0);
    if(found){printf("%s FAILS witness=",s); for(int e=0;e<m;e++) if((witness>>e)&1) printf("%d-%d,",eu[e],ev[e]); printf("\n");}
    else printf("%s ARROWS n=%d m=%d nodes=%ld\n",s,n,m,nodes);
    fflush(stdout);
  }
  return 0; }
