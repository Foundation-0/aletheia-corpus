/* Uniform-in-k exhaustive search for F_k(m) = N F_k(n), n>=0, m>=n+k, k>=2, over ALL k, for m in [M_A, M_B).
   Valid for N whose prime factors are all <= 7 and M_A >= 7 (smaller m handled separately):
   Lemma P: a prime p in [m+1,m+k] does not divide F_k(n) (p > m >= n+k), so p | N, so p <= 7, impossible for m>=7.
   Hence the block [m+1,m+k] is prime-free: k <= nextprime(m) - m - 1.
   Lemma Q: if P* = largest prime factor of F_k(m) and P* does not divide N, then P* | n+j for some 1<=j<=k,
   i.e. P* < k or (n+k) mod P* < k.
   n is bracketed by (m+1)/(n+1) >= lam >= (m+k)/(n+k), lam = N^(1/k) in [L_k/2^S, U_k/2^S].
   Survivors of Lemma Q are tested mod two 61/62-bit primes and printed for exact re-check. Integers only. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 W; typedef uint64_t U;
#define KMAX 1999
static U Lk[KMAX+1], Uk[KMAX+1]; static int S;
static U NN; static int Nprimes[8], nNp=0;
static U *bp; static int nbp;
static inline U mm(U a,U b,U q){return (U)((W)a*b%q);}
static const U Q1=2305843009213693951ULL, Q2=4611686018427387847ULL;
static U Fq(U a,int k,U q){U r=1;for(int i=1;i<=k;i++)r=mm(r,(a+i)%q,q);return r;}
static int divN(U p){ return p<=7 && NN%p==0; }
int main(int argc,char**argv){
  NN=strtoull(argv[1],0,10); U MA=strtoull(argv[2],0,10), MB=strtoull(argv[3],0,10);
  FILE*f=fopen(argv[4],"r"); if(fscanf(f,"%d",&S)!=1) return 3;
  for(int k=2;k<=KMAX;k++){int kk; if(fscanf(f,"%d %llu %llu",&kk,(unsigned long long*)&Lk[k],(unsigned long long*)&Uk[k])!=3||kk!=k) return 4;}
  fclose(f);
  U SEG=1ULL<<22, PAD=4096;
  U lim=1; while(lim*lim<=MB+PAD) lim++;
  char*c=calloc(lim+1,1); bp=malloc(sizeof(U)*(lim+1)); nbp=0;
  for(U i=2;i<=lim;i++){ if(!c[i]){bp[nbp++]=i; for(U j=i*i;j<=lim;j+=i)c[j]=1;} }
  U nseg=(MB-MA+SEG-1)/SEG; U pairs=0,qpass=0,surv=0,maxgapk=0; int err=0;
  #pragma omp parallel for schedule(dynamic,1) reduction(+:pairs,qpass,surv) reduction(max:maxgapk) reduction(|:err)
  for(U s=0;s<nseg;s++){
    U A=MA+s*SEG, B=A+SEG; if(B>MB)B=MB;
    U lo=A+1, len=(B-A)+PAD; /* covers integers lo..lo+len-1 */
    U*rem=malloc(sizeof(U)*len); U*lp=malloc(sizeof(U)*len);
    for(U i=0;i<len;i++){rem[i]=lo+i; lp[i]=1;}
    for(int t=0;t<nbp;t++){U p=bp[t]; U st=((lo+p-1)/p)*p; for(U x=st;x<lo+len;x+=p){U i=x-lo; while(rem[i]%p==0) rem[i]/=p; lp[i]=p;}}
    for(U i=0;i<len;i++) if(rem[i]>1) lp[i]=rem[i];   /* lp[i] = largest prime factor of lo+i */
    /* next-prime pointer: walk backwards */
    U nxt=0; U *np=malloc(sizeof(U)*len);
    for(U ii=len; ii-- > 0;){ U x=lo+ii; if(lp[ii]==x) nxt=x; np[ii]=nxt; }
    for(U m=A;m<B;m++){
      U i0=m+1-lo; U npm=np[i0]; if(npm==0){err=1;continue;}
      U K=npm-m-1; if(K>(U)KMAX){err=1;continue;}
      if(K>maxgapk) maxgapk=K;
      U Pstar=0; U Fm1=1; 
      for(U k=1;k<=K;k++){
        U v=lp[i0+k-1]; if(v>Pstar) Pstar=v;
        Fm1=mm(Fm1,(m+k)%Q1,Q1);
        if(k<2) continue;
        pairs++;
        W a=(W)(m+1)<<S; long long nhi=(long long)(a/Lk[k])-1;
        W b=(W)(m+k)<<S; W cc=(b+Uk[k]-1)/Uk[k]; long long nlo=(long long)cc-(long long)k;
        if(nlo<0) nlo=0; if(nhi>(long long)(m-k)) nhi=(long long)(m-k);
        for(long long n=nlo;n<=nhi;n++){
          if(!divN(Pstar) && Pstar>=k && ((U)n+k)%Pstar>=k) continue;
          qpass++;
          if(Fm1!=mm(NN%Q1,Fq((U)n,(int)k,Q1),Q1)) continue;
          if(Fq(m,(int)k,Q2)!=mm(NN%Q2,Fq((U)n,(int)k,Q2),Q2)) continue;
          surv++;
          #pragma omp critical
          {printf("SURV N=%llu k=%llu m=%llu n=%lld\n",(unsigned long long)NN,(unsigned long long)k,(unsigned long long)m,n);fflush(stdout);}
        }
      }
    }
    free(rem);free(lp);free(np);
  }
  printf("UNIFORM_DONE N=%llu m=[%llu,%llu) pairs=%llu lemmaQ_pass=%llu survivors=%llu max_k=%llu err=%d\n",
    (unsigned long long)NN,(unsigned long long)MA,(unsigned long long)MB,(unsigned long long)pairs,(unsigned long long)qpass,(unsigned long long)surv,(unsigned long long)maxgapk,err);
  return err;
}
