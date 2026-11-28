/* hitmatch.c -- CEGAR oracle (used only to *generate* candidate constraints; its
 * correctness does not affect soundness of UNSAT certificates, see SAT_README.md).
 * find_hitting(n, adj, out): F given by adjacency bitmasks adj[0..n-1].
 *  Enumerates all Hamiltonian cycles of F (as edge-index bitmasks), then searches for
 *  a matching M of F meeting every HC. Returns: 1 = F is MRH (no such M; F arrows),
 *  0 = M found (written to out as pairs u,v, terminated by -1), -1 = too many HCs.
 */
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#define MAXN 20
#define MAXHC 2000000
static int N; static uint32_t A[MAXN]; static int eid[MAXN][MAXN]; static int eu[200], ev[200]; static int E;
static uint64_t *hc; static long nhc; static uint64_t path;
/* edges up to 128 -> use two words */
typedef struct {uint64_t w[2];} m128;
static m128 *H; static m128 cur;
static int overflow;
static void dfs(int v, uint32_t vis, int len){
  if(overflow) return;
  if(len==N){ if((A[v]>>0)&1){ m128 c=cur; int e=eid[v][0]; c.w[e>>6]|=1ull<<(e&63);
      /* each undirected HC found twice; keep one: require second vertex < last vertex */
      H[nhc++]=c; if(nhc>=MAXHC) overflow=1; } return; }
  uint32_t c=A[v]&~vis;
  while(c){ int w=__builtin_ctz(c); c&=c-1; int e=eid[v][w];
    cur.w[e>>6]^=1ull<<(e&63); dfs(w,vis|(1u<<w),len+1); cur.w[e>>6]^=1ull<<(e&63); }
}
static int Mlist[64], nM; static uint32_t used;
static int hit(m128 h, m128 m){ return (h.w[0]&m.w[0])||(h.w[1]&m.w[1]); }
static m128 Mm;
static int search(void){
  /* find an HC not hit */
  long i; for(i=0;i<nhc;i++) if(!hit(H[i],Mm)) break;
  if(i==nhc) return 1;
  m128 h=H[i];
  for(int e=0;e<E;e++) if((h.w[e>>6]>>(e&63))&1){
    if(((used>>eu[e])&1)||((used>>ev[e])&1)) continue;
    used|=(1u<<eu[e])|(1u<<ev[e]); Mm.w[e>>6]|=1ull<<(e&63); Mlist[nM++]=e;
    if(search()) return 1;
    nM--; Mm.w[e>>6]&=~(1ull<<(e&63)); used&=~((1u<<eu[e])|(1u<<ev[e]));
  }
  return 0;
}
int find_hitting(int n, const uint32_t *adj, int *out){
  N=n; memcpy(A,adj,n*sizeof(uint32_t)); E=0;
  for(int u=0;u<n;u++)for(int v=u+1;v<n;v++) if((A[u]>>v)&1){eid[u][v]=eid[v][u]=E;eu[E]=u;ev[E]=v;E++;}
  if(E>128) return -2;
  if(!H) H=malloc(sizeof(m128)*MAXHC);
  nhc=0; overflow=0; memset(&cur,0,sizeof cur);
  dfs(0,1u,1);
  if(overflow) return -1;
  nM=0; used=0; memset(&Mm,0,sizeof Mm);
  if(nhc==0){ out[0]=-1; return 0; }
  if(search()){ int k=0; for(int i=0;i<nM;i++){out[k++]=eu[Mlist[i]];out[k++]=ev[Mlist[i]];} out[k]=-1; return 0; }
  return 1;
}
long last_nhc(void){return nhc;}
