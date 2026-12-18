/* explore: U(n)-S(n) with integer fixed point K=1e12 (upper for U, lower for S) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  long N=atol(argv[1]); const int64_t K=1000000000000LL;
  int *spf=calloc(N+1,sizeof(int)); for(long i=2;i<=N;i++) if(!spf[i]) for(long j=i;j<=N;j+=i) if(!spf[j]) spf[j]=i;
  int *pidx=calloc(N+1,sizeof(int)); long np=0; long *last=malloc(sizeof(long)*(N/2+10));
  int64_t S=0; int64_t best=-(1LL<<62); long bestn=0; long checkpoint=10; long cnt1=0,lastover=0,tail0=atol(argv[2]),tbn=0; int64_t tb=-(1LL<<62);
  for(long n=2;n<=N;n++){
    long a=n-1;
    if(a>=2){ int p=spf[a]; if(p==a){ pidx[p]=np; last[np++]=a; S+=K/p; } else last[pidx[p]]=a; }
    int64_t U=(K+(n-1)-1)/(n-1);
    for(long i=0;i<np;i++){ long d=n-last[i]; U+=(K+d-1)/d; }
    int64_t D=U-S; if(D>best){best=D;bestn=n;} if(D>K) cnt1++, lastover=n; if(n>tail0 && D>tb){tb=D;tbn=n;}
    if(n==checkpoint){ printf("n=%ld  U-S=%.6f  runmax=%.6f at %ld\n",n,(double)D/K,(double)best/K,bestn); checkpoint*=10; }
  }
  printf("FINAL max=%.6f at n=%ld; #n with U-S>1: %ld, last %ld; max over n>%ld: %.6f at %ld\n",(double)best/K,bestn,cnt1,lastover,tail0,(double)tb/K,tbn);
}
