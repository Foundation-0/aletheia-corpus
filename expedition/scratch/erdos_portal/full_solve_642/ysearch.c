/* structured search: core Y (t vertices, random sparse graph) + independent I-vertices with |N|>=dmin into Y.
   score = e - 3(n-1); positive score on 2-connected good graph => c* > 3. */
#include <stdio.h>
#include "good.h"
static uint64_t rs=88172645463325252ULL; static uint64_t rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int main(int argc,char**argv){ int t=atoi(argv[1]); int nmax=atoi(argv[2]); long restarts=atol(argv[3]); rs^=atol(argv[4])*0x9E3779B97F4A7C15ULL; int pY=atoi(argv[5]); int dmin=atoi(argv[6]);
  uint32_t adj[32]={0}; int bestscore=-1000; good_check(nmax,adj,-1,-1,0);
  for(long r=0;r<restarts;r++){
    memset(adj,0,sizeof adj); int n=t;
    for(int i=0;i<t;i++)for(int j=i+1;j<t;j++) if((int)(rnd()%100)<pY){adj[i]|=1u<<j;adj[j]|=1u<<i;}
    if(!good_check(t,adj,-1,-1,0)) continue;
    int fails=0;
    while(n<nmax && fails<400){
      /* random neighborhood of size dmin..dmin+1 */
      int d=dmin+(rnd()%3==0); uint32_t N=0; while(__builtin_popcount(N)<d) N|=1u<<(rnd()%t);
      adj[n]=N; for(int y=0;y<t;y++) if((N>>y)&1) adj[y]|=1u<<n;
      if(good_check(n+1,adj,-1,-1,0)){ n++; fails=0; }
      else { for(int y=0;y<t;y++) adj[y]&=~(1u<<n); adj[n]=0; fails++; }
    }
    int e=0; for(int i=0;i<n;i++) e+=__builtin_popcount(adj[i]); e/=2; int sc=e-3*(n-1);
    if(sc>bestscore){ bestscore=sc; printf("t=%d n=%d e=%d score=%d :",t,n,e,sc); for(int a=0;a<n;a++)for(int b=a+1;b<n;b++) if((adj[a]>>b)&1) printf(" %d-%d",a,b); printf("\n"); fflush(stdout);} }
  return 0; }
