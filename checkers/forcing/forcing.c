/* forcing.c -- For each graph F (graph6), decide whether some maximal matching M yields a LOCAL FORCING CONTRADICTION in F-M:
 * propagate: every vertex of current degree 2 forces both its edges; a vertex with 2 forced edges deletes its other edges;
 * repeat to fixpoint. Contradiction if some vertex has degree <2, or >2 forced edges, or the forced edges contain a cycle
 * of length < n. A contradiction certifies F-M non-Hamiltonian, hence F not MRH.
 * Output: graphs with NO forcing certificate (stdout), stats on stderr. Option -k: output only those graphs that also
 * Options: -3 restrict M to edges with an endpoint of degree 3; -d D cap the propagation at D rounds (sound for any D). */
#include <stdio.h>
#include <string.h>
#include <stdint.h>
#include <stdlib.h>
static int n; static uint32_t A[32]; static uint32_t AM[32]; static int maxround=1000, only3=0;
static int contra(uint32_t *H){
  uint32_t Fo[32]; memset(Fo,0,sizeof Fo); int ch=1;
  int round=0; while(ch && round<maxround){ ch=0; round++;
    for(int v=0;v<n;v++){ int d=__builtin_popcount(H[v]); if(d<2) return 1;
      if(d==2 && Fo[v]!=H[v]){ for(uint32_t c=H[v]&~Fo[v];c;c&=c-1){int w=__builtin_ctz(c); Fo[v]|=1u<<w; Fo[w]|=1u<<v;} ch=1; }
      int f=__builtin_popcount(Fo[v]); if(f>2) return 1;
      if(f==2 && H[v]!=Fo[v]){ for(uint32_t c=H[v]&~Fo[v];c;c&=c-1){int w=__builtin_ctz(c); H[w]&=~(1u<<v);} H[v]=Fo[v]; ch=1; }
    } }
  /* short cycle in forced edges: walk components where all vertices have forced degree 2 */
  uint32_t seen=0;
  for(int v=0;v<n;v++){ if((seen>>v)&1) continue; /* BFS component of forced graph */
    uint32_t comp=1u<<v, fr=1u<<v; while(fr){int x=__builtin_ctz(fr); fr&=fr-1; uint32_t nb=Fo[x]&~comp; comp|=nb; fr|=nb;}
    seen|=comp; int cyc=1; int edges=0; for(uint32_t t=comp;t;t&=t-1){int x=__builtin_ctz(t); edges+=__builtin_popcount(Fo[x]); if(__builtin_popcount(Fo[x])!=2) cyc=0;}
    if(cyc && __builtin_popcount(comp)>=3 && __builtin_popcount(comp)<n) return 1; }
  return 0;
}
static uint32_t mt; static int mu[16],mv[16],mk,found;
static void leaf(void){ for(int i=0;i<n;i++) if(!((mt>>i)&1)&&(AM[i]&~mt)) return;
  uint32_t H[32]; memcpy(H,A,sizeof H); for(int t=0;t<mk;t++){H[mu[t]]&=~(1u<<mv[t]);H[mv[t]]&=~(1u<<mu[t]);} if(contra(H)) found=1; }
static void rec(int v,uint32_t dec){ if(found) return; while(v<n&&((dec>>v)&1)) v++; if(v==n){leaf();return;}
  for(uint32_t c=AM[v]&~dec;c;c&=c-1){int u=__builtin_ctz(c); mt|=(1u<<v)|(1u<<u); mu[mk]=v;mv[mk]=u;mk++; rec(v+1,dec|(1u<<v)|(1u<<u)); mk--; mt&=~((1u<<v)|(1u<<u)); if(found) return;}
  rec(v+1,dec|(1u<<v)); }
int main(int argc,char**argv){ for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"-3")) only3=1; if(!strcmp(argv[i],"-d")) maxround=atoi(argv[++i]); }
  char s[1024]; long long r=0,nc=0; while(fgets(s,sizeof s,stdin)){ s[strcspn(s,"\r\n")]=0; if(!s[0]||s[0]=='>')continue; r++;
  const unsigned char*q=(const unsigned char*)s; n=*q++-63; memset(A,0,sizeof A); int k=0,x=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(k==0){x=*q++-63;k=6;} k--; if((x>>k)&1){A[i]|=1u<<j;A[j]|=1u<<i;} }
  memcpy(AM,A,sizeof A); if(only3){ for(int i=0;i<n;i++){ if(__builtin_popcount(A[i])!=3){ uint32_t c3=0; for(int j=0;j<n;j++) if(__builtin_popcount(A[j])==3) c3|=1u<<j; AM[i]=A[i]&c3; } } }
  found=0; mt=0; mk=0; { uint32_t H[32]; memcpy(H,A,sizeof H); if(contra(H)) found=1; } if(!found) rec(0,0);
  if(!found){nc++; puts(s);} } fprintf(stderr,"forcing: read %lld, no-certificate %lld\n",r,nc); return 0; }
