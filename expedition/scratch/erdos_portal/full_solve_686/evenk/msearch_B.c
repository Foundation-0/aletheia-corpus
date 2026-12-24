/* Independent exhaustive search B (shares no code with msearch_A.c).
   Odd-variable form: X=2m+k+1, Y=2n+k+1, H(Z)=prod_{j odd<k}(Z^2-j^2); equation H(X)=N*H(Y).
   For each n in [n0,n1]:  X in [lam*(Y-k+1)+k-1, lam*(Y+k-1)-k+1]  (from (m+1)/(n+1)>=lam>=(m+k)/(n+k)),
   lam=N^(1/k) bracketed by rationals L/2^S <= lam <= U/2^S.  Only odd X >= Y+2k are tried.
   Filter: H(X) == N*H(Y) modulo q1 and q2 (primes near 2^62). Integer arithmetic only. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 W;
typedef unsigned long long U;
static U q1=4611686018427387847ULL, q2=4611686018427387817ULL;
static U mulq(U a,U b,U q){ return (U)(((W)a*b)%q); }
static U Hq(U Z,int k,U q){
  U z=Z%q, z2=mulq(z,z,q), acc=1;
  for(int j=1;j<k;j+=2){ U jj=((U)j*(U)j)%q; acc=mulq(acc,(z2+q-jj)%q,q); }
  return acc;
}
int main(int argc,char**argv){
  if(argc<8){fprintf(stderr,"usage: k N n0 n1 L U S\n");return 2;}
  int k=atoi(argv[1]); U N=strtoull(argv[2],0,10); U n0=strtoull(argv[3],0,10), n1=strtoull(argv[4],0,10);
  U Lc=strtoull(argv[5],0,10), Uc=strtoull(argv[6],0,10); int S=atoi(argv[7]);
  U tried=0, surv=0;
  #pragma omp parallel for schedule(dynamic,1<<16) reduction(+:tried,surv)
  for(U n=n0;n<=n1;n++){
    U Y=2*n+(U)k+1;
    W a=(W)Lc*(Y-(U)k+1); W lo=(a>>S)+(((a&(((W)1<<S)-1))!=0)?1:0); /* ceil */
    W Xlo=lo+(W)k-1;
    W b=(W)Uc*(Y+(U)k-1); W hi=b>>S; if(hi+1<(W)k) continue;
    W Xhi=hi-(W)k+1;
    if(Xlo<(W)(Y+2*(U)k)) Xlo=Y+2*(U)k;
    if(Xlo%2==0) Xlo++;
    if(Xlo>Xhi) continue;
    U r1=mulq(N%q1,Hq(Y,k,q1),q1), r2=0; int have2=0;
    for(W X=Xlo; X<=Xhi; X+=2){
      tried++;
      if(Hq((U)X,k,q1)!=r1) continue;
      if(!have2){ r2=mulq(N%q2,Hq(Y,k,q2),q2); have2=1; }
      if(Hq((U)X,k,q2)!=r2) continue;
      surv++;
      #pragma omp critical
      { printf("CAND n=%llu m=%llu\n",(U)n,(U)((X-(U)k-1)/2)); fflush(stdout); }
    }
  }
  printf("END k=%d N=%llu n0=%llu n1=%llu tried=%llu cand=%llu\n",k,N,n0,n1,tried,surv);
  return 0;
}
