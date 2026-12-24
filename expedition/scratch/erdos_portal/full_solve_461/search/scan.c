/* Direct scan: compute s_t(m) (product of prime powers p^v || m with p<t) for m in (A, B],
   then f(n,t) = #distinct s_t over (n, n+t] for every n in [A, B-t], sliding window.
   Reports min f and argmin n. Exact integer arithmetic (uint64). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned long long u64;
int cmpu(const void*a,const void*b){u64 x=*(u64*)a,y=*(u64*)b;return x<y?-1:x>y;}
int main(int argc,char**argv){
  int t=atoi(argv[1]); u64 A=strtoull(argv[2],0,10), B=strtoull(argv[3],0,10);
  u64 L=B-A; u64 *rem=malloc(L*8), *s=malloc(L*8);
  for(u64 i=0;i<L;i++){rem[i]=A+1+i; s[i]=1;}
  for(int p=2;p<t;p++){int ok=1;for(int d=2;d*d<=p;d++)if(p%d==0){ok=0;break;} if(!ok)continue;
    u64 first=((A+1+p-1)/p)*p;
    for(u64 m=first;m<=B;m+=p){u64 i=m-A-1; while(rem[i]%p==0){rem[i]/=p;s[i]*=p;}}
  }
  /* coordinate-compress labels */
  u64 *srt=malloc(L*8); memcpy(srt,s,L*8); qsort(srt,L,8,cmpu);
  u64 nu=0; for(u64 i=0;i<L;i++) if(i==0||srt[i]!=srt[i-1]) srt[nu++]=srt[i];
  int *id=malloc(L*sizeof(int)); for(u64 i=0;i<L;i++){u64 lo=0,hi=nu;while(hi-lo>1){u64 m=(lo+hi)/2; if(srt[m]<=s[i])lo=m;else hi=m;} id[i]=lo;}
  int *cnt=calloc(nu,sizeof(int)); int F=0;
  for(int i=0;i<t;i++){ if(cnt[id[i]]++==0)F++; }
  int best=F; u64 bestn=A; double sum=F; u64 nw=1;
  for(u64 i=t;i<L;i++){ if(--cnt[id[i-t]]==0)F--; if(cnt[id[i]]++==0)F++; sum+=F; nw++; if(F<best){best=F;bestn=A+(i-t+1);} }
  printf("t=%d range=(%llu,%llu] minf=%d at n=%llu ratio=%.4f mean=%.4f\n",t,A,B,best,bestn,(double)best/t,sum/nw/t);
  return 0;
}
