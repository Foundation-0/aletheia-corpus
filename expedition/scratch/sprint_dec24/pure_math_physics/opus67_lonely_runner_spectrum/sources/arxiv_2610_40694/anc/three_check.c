/* three_check.c -- checks for the section "The three-runner spectrum".  Exact integer arithmetic.
 *
 *   three_check adm NMAX        direct search: for every pair (N,k), k < N <= NMAX, N = k (mod 2), decide whether some
 *                               Q in [0,N) satisfies (a) and (b) of the proposition on the contact, and compare with the
 *                               formula N = kH - 2ja (H >= 3 odd, 0 <= a < k, gcd(a,k) = 1, 0 <= j <= k/2, a + j < H).
 *   three_check tri B           prints every value ML(a,b,c) < 1/2 of a primitive triple 1 <= a < b < c <= B, once,
 *                               as "p q" in lowest terms (the values are collected in a bitmap over (p,q), q <= 2B).
 *
 * Build:  gcc -O2 -fopenmp -o three_check three_check.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
static ll gcdll(ll a,ll b){ while(b){ ll t=a%b; a=b; b=t; } return a<0?-a:a; }
static int cond(int N,int kp,int Q){            /* (a) and (b) with k' = kp */
    ll r=((ll)kp*Q)%N; if(r>N-r) r=N-r; if(r<kp) return 0;
    for(int j=kp+1;j<N-kp;j++){ r=((ll)j*Q)%N; if(r>N-r) r=N-r; if(r>=kp) return 0; }
    return 1; }
static int formula(int N,int k){
    for(int a=0;a<k;a++){ if(gcdll(a,k)!=1) continue;
        for(int j=0;2*j<=k;j++){ ll num=(ll)N+2LL*j*a; if(num%k) continue; ll H=num/k; if(H>=3 && (H&1) && a+j<H) return 1; } }
    return 0; }
/* exact ML(a,b,c) by the corner lemma */
static void ML3(int a,int b,int c,int*num,int*den){
    int V[3]={a,b,c}; ll bn=0,bd=1;
    for(int i=0;i<3;i++) for(int j=i;j<3;j++){
        int s=V[i]+V[j], r0=V[0]%s, r1=V[1]%s, r2=V[2]%s, x0=0,x1=0,x2=0;
        for(int m=1;2*m<=s;m++){
            x0+=r0; if(x0>=s)x0-=s;  x1+=r1; if(x1>=s)x1-=s;  x2+=r2; if(x2>=s)x2-=s;
            int d0=x0<s-x0?x0:s-x0, d1=x1<s-x1?x1:s-x1, d2=x2<s-x2?x2:s-x2, d=d0<d1?d0:d1; if(d2<d)d=d2;
            if((ll)d*bd>bn*s){ bn=d; bd=s; }
        }
    }
    ll g=gcdll(bn,bd); *num=(int)(bn/g); *den=(int)(bd/g);
}
int main(int argc,char**argv){
    if(argc<3){ fprintf(stderr,"usage: %s adm NMAX | tri B\n",argv[0]); return 1; }
    if(!strcmp(argv[1],"adm")){
        int NMAX=atoi(argv[2]); ll pairs=0,adm=0,bad=0;
        #pragma omp parallel for schedule(dynamic,1) reduction(+:pairs,adm,bad)
        for(int N=2;N<=NMAX;N++) for(int k=1;k<N;k++){ if((N-k)&1) continue; pairs++;
            int kp=(N-k)/2, ok=0; for(int Q=0;Q<N&&!ok;Q++) ok=cond(N,kp,Q);
            int f=formula(N,k); if(ok) adm++; if(ok!=f){ bad++; 
                #pragma omp critical
                printf("MISMATCH N=%d k=%d search=%d formula=%d\n",N,k,ok,f); } }
        printf("adm NMAX=%d: pairs %lld, admissible %lld, mismatches %lld\n",NMAX,pairs,adm,bad); return bad!=0; }
    if(!strcmp(argv[1],"tri")){
        int B=atoi(argv[2]); int QM=2*B; unsigned char*seen=calloc((size_t)(QM+1)*(QM+1),1); ll ntri=0;
        #pragma omp parallel for schedule(dynamic,1) reduction(+:ntri)
        for(int a=1;a<=B;a++) for(int b=a+1;b<=B;b++) for(int c=b+1;c<=B;c++){
            if(gcdll(gcdll(a,b),c)!=1) continue; ntri++; int p,q; ML3(a,b,c,&p,&q); if(2*p==q) continue;
            seen[(size_t)q*(QM+1)+p]=1; }
        ll nv=0; for(int q=1;q<=QM;q++) for(int p=1;2*p<q;p++) if(seen[(size_t)q*(QM+1)+p]){ nv++; printf("%d %d\n",p,q); }
        fprintf(stderr,"tri B=%d: primitive triples %lld, distinct values below 1/2: %lld\n",B,ntri,nv); return 0; }
    return 1; }
