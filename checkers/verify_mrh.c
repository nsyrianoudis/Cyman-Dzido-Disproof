/* verify_mrh.c -- independent plain checker (no SAT, no shared code with hitmatch.c or
 * with ../arrow1.c / ../arrow2.c). Decides F -> (P3, C_n) for a graph F on n vertices
 * (n = r(P3,C_n) for n>=4), using the equivalence: a red P3-free graph is a matching and a
 * blue C_n on n vertices is a Hamiltonian cycle, so F arrows iff F - M is Hamiltonian
 * for every matching M of F; it suffices to test every MAXIMAL matching M (if M is
 * contained in M' then F - M' is a subgraph of F - M).
 * Hamiltonicity: Held-Karp bitmask DP (reach[S] = set of end vertices v such that a path
 * from vertex 0 covering exactly S ends at v).
 * Input (stdin): first line "n m", then m lines "u v" (0-based). Output: ARROWS / NOT_ARROWS
 * plus counts; on failure prints the bad matching.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static int n,m,U[400],V[400]; static uint32_t adj[32];
static uint32_t *reach;
static int ham(const uint32_t *g){
  uint32_t full=(1u<<n)-1; memset(reach,0,sizeof(uint32_t)<<n);
  reach[1]=1;
  for(uint32_t S=1;S<=full;S++){ if(!(S&1)||!reach[S]) continue; uint32_t r=reach[S];
    while(r){int v=__builtin_ctz(r); r&=r-1; uint32_t nb=g[v]&~S; while(nb){int w=__builtin_ctz(nb); nb&=nb-1; reach[S|(1u<<w)]|=1u<<w;}}}
  return (reach[full] & g[0])!=0;
}
static long nmax=0, nbad=0; static int inM[400];
static void rec(int i, uint32_t covered){
  if(nbad) return;
  if(i==m){
    /* maximality: every edge not in M must touch a covered vertex */
    for(int j=0;j<m;j++) if(!inM[j] && !((covered>>U[j])&1) && !((covered>>V[j])&1)) return;
    nmax++;
    uint32_t g[32]; memcpy(g,adj,sizeof g);
    for(int j=0;j<m;j++) if(inM[j]){g[U[j]]&=~(1u<<V[j]); g[V[j]]&=~(1u<<U[j]);}
    if(!ham(g)){ nbad++; printf("NOT_ARROWS bad matching:"); for(int j=0;j<m;j++) if(inM[j]) printf(" %d-%d",U[j],V[j]); printf("\n"); }
    return;
  }
  if(!((covered>>U[i])&1) && !((covered>>V[i])&1)){ inM[i]=1; rec(i+1,covered|(1u<<U[i])|(1u<<V[i])); inM[i]=0; }
  rec(i+1,covered);
}
int main(void){
  if(scanf("%d %d",&n,&m)!=2) return 2;
  for(int i=0;i<m;i++){ if(scanf("%d %d",&U[i],&V[i])!=2) return 2; if(U[i]==V[i]||U[i]<0||V[i]>=n||U[i]>=n||V[i]<0) {printf("BAD_INPUT\n");return 2;}
    if((adj[U[i]]>>V[i])&1){printf("BAD_INPUT duplicate edge\n");return 2;}
    adj[U[i]]|=1u<<V[i]; adj[V[i]]|=1u<<U[i]; }
  reach=malloc(sizeof(uint32_t)<<n);
  rec(0,0);
  if(nbad==0) printf("ARROWS n=%d edges=%d maximal_matchings_tested=%ld\n",n,m,nmax);
  else printf("n=%d edges=%d\n",n,m);
  return nbad?1:0;
}
