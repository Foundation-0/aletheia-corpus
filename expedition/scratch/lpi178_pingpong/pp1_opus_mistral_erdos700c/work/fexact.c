// Exact f(n) = min_{1<k<=n/2} gcd(n, C(n,k)) via incremental Kummer digit sums.
// Also reports R = n/f(n), an argmin k, and M(k)-decomposition.
// usage: fexact n1 n2 ...   (n < 2^63)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned long long u64;
static int factor(u64 n, u64 *p, int *a){int w=0; for(u64 q=2;q*q<=n;q++) if(n%q==0){p[w]=q;a[w]=0;while(n%q==0){n/=q;a[w]++;}w++;} if(n>1){p[w]=n;a[w]=1;w++;} return w;}
static u64 ds(u64 x,u64 p){u64 s=0;while(x){s+=x%p;x/=p;}return s;}
static int vp(u64 x,u64 p){int v=0;while(x%p==0){x/=p;v++;}return v;}
int main(int argc,char**argv){
  for(int ai=1;ai<argc;ai++){
    u64 n=strtoull(argv[ai],0,10);
    u64 p[64];int a[64];int w=factor(n,p,a);
    if(w==1&&a[0]==1){printf("%llu prime\n",n);continue;}
    long long sk[64],snk[64],sn[64];
    u64 k=1; for(int i=0;i<w;i++){sk[i]=1;snk[i]=ds(n-1,p[i]);sn[i]=ds(n,p[i]);}
    u64 best=n+1,bestk=0;
    for(k=2;k<=n/2;k++){
      // update k-1 -> k
      u64 g=1;
      for(int i=0;i<w;i++){
        sk[i]+= 1-(long long)(p[i]-1)*vp(k,p[i]);
        snk[i]+= -1+(long long)(p[i]-1)*vp(n-k+1,p[i]);
        long long c=(sk[i]+snk[i]-sn[i])/(long long)(p[i]-1);
        int e=c<a[i]?(int)c:a[i];
        for(int j=0;j<e;j++) g*=p[i];
      }
      if(g<best){best=g;bestk=k;}
    }
    u64 P=0,Q=0; for(int i=0;i<w;i++){if(p[i]>P)P=p[i]; u64 pp=1;for(int j=0;j<a[i];j++)pp*=p[i]; if(pp>Q)Q=pp;}
    printf("n=%llu f=%llu R=n/f=%llu k*=%llu P=%llu Q=%llu n/P=%llu n/Q=%llu fact=",n,best,n/best,bestk,P,Q,n/P,n/Q);
    for(int i=0;i<w;i++)printf("%llu^%d ",p[i],a[i]); printf("\n"); fflush(stdout);
  }
}
