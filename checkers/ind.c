/* Independent check (P/NP coordinator): F arrows (P3,C_n) iff F-M Hamiltonian for every matching M.
   Enumerates ALL matchings (not just maximal), Held-Karp bitmask DP for Hamiltonicity. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,m,eu[200],ev[200],adj[32]; unsigned char *dp; long long cnt=0,bad=0;
int ham(int *a){ int full=1<<n; memset(dp,0,(size_t)full*n);
 dp[1*n+0]=1; for(int S=1;S<full;S+=2) for(int v=0;v<n;v++) if(dp[(size_t)S*n+v]){
  int nb=a[v]&~S; while(nb){int w=__builtin_ctz(nb); nb&=nb-1; dp[(size_t)(S|1<<w)*n+w]=1;}}
 for(int v=1;v<n;v++) if(dp[(size_t)(full-1)*n+v] && (a[v]&1)) return 1; return 0;}
void rec(int i,int used,int *a){ if(i==m){cnt++; if(!ham(a)){bad++; if(bad<3) fprintf(stderr,"fail\n");} return;}
 rec(i+1,used,a); int u=eu[i],v=ev[i]; if(!(used>>u&1)&&!(used>>v&1)){ a[u]&=~(1<<v); a[v]&=~(1<<u);
 rec(i+1,used|1<<u|1<<v,a); a[u]|=1<<v; a[v]|=1<<u;}}
int main(){ char s[400]; while(scanf("%s",s)==1){ n=s[0]-63; int k=1,b=0,bits=0; m=0; memset(adj,0,sizeof adj);
 for(int j=1;j<n;j++) for(int i=0;i<j;i++){ if(bits==0){b=s[k++]-63;bits=6;} bits--; if(b>>bits&1){eu[m]=i;ev[m]=j;m++;adj[i]|=1<<j;adj[j]|=1<<i;}}
 dp=malloc((size_t)(1<<n)*n); cnt=bad=0; rec(0,0,adj); printf("%s n=%d m=%d 2n-3=%d matchings=%lld nonham=%lld %s\n",s,n,m,2*n-3,cnt,bad,bad?"NOT ARROW":"ARROWS"); free(dp);} }
