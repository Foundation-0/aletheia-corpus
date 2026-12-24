/* simulated annealing: find good graph (no Hamiltonian induced S with e(S)>=2|S|) with min degree >= D */
#include <stdio.h>
#include <math.h>
#include "good.h"
static uint64_t rs=88172645463325252ULL; static uint64_t rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static double urand(){return (rnd()>>11)*(1.0/9007199254740992.0);}
int n,D; uint32_t adj[32];
long countbad(){ uint32_t full=(1u<<n)-1; memset(DP,0,sizeof(uint32_t)<<n); EC[0]=0; long bad=0;
  for(uint32_t m=1;m<=full;m++){int b=__builtin_ctz(m);uint32_t r=m&(m-1);EC[m]=EC[r]+__builtin_popcount(adj[b]&r);}
  for(int s=0;s<n;s++)DP[1u<<s]=1u<<s;
  for(uint32_t m=1;m<=full;m++){uint32_t e=DP[m]; if(!e)continue; int s=__builtin_ctz(m); uint32_t hi=~((2u<<s)-1); int k=__builtin_popcount(m);
    if(k>=3&&(e&adj[s])&&EC[m]>=2*k) bad+= 1 + (EC[m]-2*k);
    while(e){int x=__builtin_ctz(e);e&=e-1;uint32_t nb=adj[x]&~m&hi;while(nb){int w=__builtin_ctz(nb);nb&=nb-1;DP[m|(1u<<w)]|=1u<<w;}}}
  return bad;}
long cost(){ long c=0; for(int i=1;i<n;i++){int d=__builtin_popcount(adj[i]); if(d<D)c+=4*(D-d);} return c + countbad(); }
int main(int argc,char**argv){ n=atoi(argv[1]); D=atoi(argv[2]); long steps=atol(argv[3]); rs^=atol(argv[4])*0x9E3779B97F4A7C15ULL; double T0=argc>5?atof(argv[5]):2.0;
  good_check(n,adj,-1,-1,0); /* alloc */
  memset(adj,0,sizeof adj); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(urand()<(double)D/n){adj[i]|=1u<<j;adj[j]|=1u<<i;}
  long c=cost(), bestc=c;
  for(long t=0;t<steps;t++){ double T=T0*(1.0-(double)t/steps)+0.05;
    int i=rnd()%n,j=rnd()%n; if(i==j)continue; adj[i]^=1u<<j; adj[j]^=1u<<i; long c2=cost();
    if(c2<=c || urand()<exp((c-c2)/T)){ c=c2; if(c<bestc){bestc=c; fprintf(stderr,"t=%ld cost=%ld\n",t,c);} if(c==0){ printf("FOUND n=%d D=%d :",n,D); for(int a=0;a<n;a++)for(int b=a+1;b<n;b++) if((adj[a]>>b)&1) printf(" %d-%d",a,b); printf("\n"); return 0;} }
    else { adj[i]^=1u<<j; adj[j]^=1u<<i; } }
  printf("none n=%d D=%d best=%ld last:",n,D,bestc); for(int a=0;a<n;a++)for(int b=a+1;b<n;b++) if((adj[a]>>b)&1) printf(" %d-%d",a,b); printf("\n"); return 0; }
