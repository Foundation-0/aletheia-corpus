/* explore: max of U(n)-S(n) over windows, fixed point K=1e12 (U up, S down); prints integers */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  long N=atol(argv[1]); const int64_t K=1000000000000LL;
  int *spf=calloc(N+1,sizeof(int)); for(long i=2;i<=N;i++) if(!spf[i]) for(long j=i;j<=N;j+=i) if(!spf[j]) spf[j]=i;
  int *pidx=calloc(N+1,sizeof(int)); long np=0; long *last=malloc(sizeof(long)*(N/2+10));
  long bounds[]={2,1001,1323,1501,2001,5001,10001,20001,50001,100001,200001,500001,1000001,2000001};
  int nb=sizeof(bounds)/sizeof(long); int w=0; int64_t wmax=-(1LL<<62); long warg=0;
  int64_t S=0;
  for(long n=2;n<=N;n++){
    long a=n-1;
    if(a>=2){ int p=spf[a]; if(p==a){ pidx[p]=np; last[np++]=a; S+=K/p; } else last[pidx[p]]=a; }
    int64_t U=(K+(n-1)-1)/(n-1);
    for(long i=0;i<np;i++){ long d=n-last[i]; U+=(K+d-1)/d; }
    int64_t D=U-S; if(D>wmax){wmax=D;warg=n;}
    if(w+1<nb && n+1==bounds[w+1]){ printf("window [%ld,%ld]: max(U-S)*1e12 <= %lld at n=%ld\n",bounds[w],n,(long long)wmax,warg); fflush(stdout); w++; wmax=-(1LL<<62); }
  }
  if(wmax>-(1LL<<62)) printf("window [%ld,%ld]: max(U-S)*1e12 <= %lld at n=%ld\n",bounds[w],N,(long long)wmax,warg);
}
