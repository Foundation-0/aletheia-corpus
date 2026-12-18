#include <stdint.h>
#include <stdlib.h>
#include <string.h>
/* exact check: returns 1 if graph is "good" (every cycle has fewer chords than vertices),
   i.e. no vertex set S with G[S] Hamiltonian (|S|>=3) and e(G[S]) >= 2|S|.
   If restrict_uv>=0 pair given, only masks containing both u and v are tested (incremental). */
static uint32_t *DP; static uint8_t *EC; static int CAP=-1;
static int good_check(int n, const uint32_t *adj, int u, int v, uint32_t *badmask){
  if(CAP<n){ free(DP); free(EC); DP=malloc(sizeof(uint32_t)<<n); EC=malloc((size_t)1<<n); CAP=n; }
  uint32_t full=(n==32)?0xffffffffu:((1u<<n)-1);
  memset(DP,0,sizeof(uint32_t)<<n); EC[0]=0;
  for(uint32_t m=1;m<=full && m; m++){ int b=__builtin_ctz(m); uint32_t r=m&(m-1); EC[m]=EC[r]+__builtin_popcount(adj[b]&r); }
  for(int s=0;s<n;s++) DP[1u<<s]=1u<<s;
  for(uint32_t m=1;m<=full && m;m++){ uint32_t e=DP[m]; if(!e) continue; int s=__builtin_ctz(m);
    uint32_t hi = ~((2u<<s)-1); /* vertices > s */
    int k=__builtin_popcount(m);
    if(k>=3 && (e & adj[s]) && EC[m] >= 2*k){
      if(u<0 || ((m>>u)&1 && (m>>v)&1)){ if(badmask)*badmask=m; return 0; } }
    while(e){ int x=__builtin_ctz(e); e&=e-1; uint32_t nb=adj[x]&~m&hi; while(nb){int w=__builtin_ctz(nb); nb&=nb-1; DP[m|(1u<<w)]|=1u<<w;} }
  }
  return 1;
}
