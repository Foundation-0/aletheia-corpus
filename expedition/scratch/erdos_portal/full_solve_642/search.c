#include <stdio.h>
#include "good.h"
static uint64_t rs=88172645463325252ULL; static uint64_t rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int n; uint32_t adj[32], best[32];
int ecount(uint32_t*a){int c=0;for(int i=0;i<n;i++)c+=__builtin_popcount(a[i]);return c/2;}
int mindeg(uint32_t*a){int m=99;for(int i=0;i<n;i++){int d=__builtin_popcount(a[i]);if(d<m)m=d;}return m;}
int main(int argc,char**argv){ n=atoi(argv[1]); long iters=atol(argv[2]); rs^=atol(argv[3])*0x9E3779B97F4A7C15ULL; int target=argc>4?atoi(argv[4]):0;
  memset(adj,0,sizeof adj); int bestE=-1;
  for(long it=0;it<iters;it++){
    /* greedy fill in random order */
    int pairs[1024][2],np=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(!((adj[i]>>j)&1)){pairs[np][0]=i;pairs[np][1]=j;np++;}
    for(int k=np-1;k>0;k--){int r=rnd()%(k+1);int t0=pairs[k][0],t1=pairs[k][1];pairs[k][0]=pairs[r][0];pairs[k][1]=pairs[r][1];pairs[r][0]=t0;pairs[r][1]=t1;}
    for(int k=0;k<np;k++){int i=pairs[k][0],j=pairs[k][1]; adj[i]|=1u<<j; adj[j]|=1u<<i; if(!good_check(n,adj,i,j,0)){adj[i]&=~(1u<<j);adj[j]&=~(1u<<i);} }
    int E=ecount(adj);
    if(E>bestE || (E==bestE && rnd()%4==0)){ if(E>bestE){bestE=E; fprintf(stderr,"it %ld n=%d E=%d (3n-7=%d) mindeg=%d\n",it,n,E,3*n-7,mindeg(adj));
        printf("n=%d E=%d :",n,E); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if((adj[i]>>j)&1) printf(" %d-%d",i,j); printf("\n"); fflush(stdout);} memcpy(best,adj,sizeof adj); }
    else memcpy(adj,best,sizeof adj);
    if(target && bestE>=target) break;
    /* perturb: remove some random edges */
    int rem = 1 + rnd()%4;
    for(int r=0;r<rem;r++){ int i=rnd()%n; if(!adj[i]) continue; uint32_t a=adj[i]; int d=__builtin_popcount(a); int t=rnd()%d; int j; while(1){ j=__builtin_ctz(a); if(!t)break; a&=a-1; t--; } adj[i]&=~(1u<<j); adj[j]&=~(1u<<i); }
  }
  return 0; }
