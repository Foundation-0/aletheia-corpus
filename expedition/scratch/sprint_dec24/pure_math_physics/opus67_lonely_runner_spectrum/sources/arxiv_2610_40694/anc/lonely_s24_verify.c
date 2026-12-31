/* lonely_s24_verify.c
 *
 * Exact end-to-end check of the statement
 *
 *     every proper (coordinate-free) codimension-2 subtorus U of (R/Z)^n has
 *     ML(U) = ML(g, N-g, d)  for the explicit triple described below,
 *
 * so in particular S_2(4) = S(3)  (Giri-Kravitz Conjecture 1.5 for n = 4).
 *
 * Setup.  U = { x : M x in Z^2 },  M a 2 x n integer matrix with columns c_1..c_n generating Z^2,
 * such that for every i the columns c_j (j != i) span R^2 (properness).  With Z = sum [-c_j, c_j]
 * and sigma = sum c_j,
 *        1/2 - ML(U) = (1/2) min { ||t||_Z : t in sigma + 2 Z^2 }.
 * Take a minimiser t* and an edge of lambda* Z through it, direction u (primitive).  Put
 *        E  = total content of the columns parallel to u,
 *        A_j = |det(c_j,u)|, N = sum A_j,  k = |det(t*,u)|   (so lambda* = k/N, ML(U) = (N-k)/(2N)),
 *        Q  = second coordinate of sum of the non-parallel columns after a unimodular map u -> (0,1)
 *             and sign changes making all A_j > 0;  y* = second coordinate of t*.
 * Choose any integer Q' with  Q' = Q+E-1 (mod 2),  |Q'-Q| <= E-1,  |N y* - k Q'| <= k.
 * Recipe:  d = gcd(Q',N),  g a unit mod N with g Q' = -d (mod N).   Claim: ML(g, N-g, d) = ML(U).
 *
 * The program enumerates ALL such M with entries in [-K,K] (up to column signs and order), or a
 * pseudo-random sample, and for EVERY minimiser, EVERY edge through it and EVERY admissible Q'
 * compares the two sides exactly (integer arithmetic only).
 *
 * Build:   gcc -O2 -fopenmp -o lonely_s24_verify lonely_s24_verify.c
 * Usage:   ./lonely_s24_verify K [n=4] [sample=0]
 *          e.g.  ./lonely_s24_verify 8        exhaustive, entries <= 8, n = 4   (about 14 million subtori)
 *                ./lonely_s24_verify 60 4 300000   random sample with entries <= 60
 *                ./lonely_s24_verify 3 5      exhaustive, codimension-2 subtori of T^5
 */
#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
static ll gcdll(ll a,ll b){ if(a<0)a=-a; if(b<0)b=-b; while(b){ll t=a%b;a=b;b=t;} return a; }
static ll absll(ll x){ return x<0?-x:x; }
/* a*x + b*y = g = gcd(a,b) >= 0 */
static void egcd(ll a,ll b,ll*g,ll*x,ll*y){
    if(b==0){ if(a>=0){*g=a;*x=1;*y=0;} else {*g=-a;*x=-1;*y=0;} return; }
    ll r=((a%b)+absll(b))%absll(b), q=(a-r)/b, g1,x1,y1; egcd(b,r,&g1,&x1,&y1); *g=g1; *x=y1; *y=x1-q*y1;
}
/* exact ML(a,b,c) = max_t min ||v t||, by the corner lemma: the maximum is at t = m/(u+w) (or m/(2u)) */
static void ML3(ll a,ll b,ll c,ll*num,ll*den){
    ll V[3]={a,b,c}, bn=0, bd=1;
    for(int i=0;i<3;i++) for(int j=i;j<3;j++){
        ll s=(i==j)?2*V[i]:V[i]+V[j], r0=V[0]%s, r1=V[1]%s, r2=V[2]%s, x0=0,x1=0,x2=0;
        for(ll m=1;m<s;m++){
            x0+=r0; if(x0>=s)x0-=s;  x1+=r1; if(x1>=s)x1-=s;  x2+=r2; if(x2>=s)x2-=s;
            ll d0=x0<s-x0?x0:s-x0, d1=x1<s-x1?x1:s-x1, d2=x2<s-x2?x2:s-x2, d=d0<d1?d0:d1; if(d2<d)d=d2;
            if(d*bd>bn*s){ bn=d; bd=s; }
        }
    }
    *num=bn; *den=bd;
}
#define MAXN 8
int main(int argc,char**argv){
    if(argc<2){ fprintf(stderr,"usage: %s K [n=4] [sample=0]\n",argv[0]); return 1; }
    int K=atoi(argv[1]), n=argc>2?atoi(argv[2]):4; ll sample=argc>3?atoll(argv[3]):0;
    if(n<3||n>MAXN){ fprintf(stderr,"need 3 <= n <= %d\n",MAXN); return 1; }
    ll B=2*K+1, total=1; for(int i=0;i<2*n;i++) total*=B;
    ll n_sub=0, n_half=0, n_edges=0, n_E1=0, n_checks=0, n_bad=0, maxN=0;
    ll iters = sample>0 ? sample : total;
    #pragma omp parallel for schedule(dynamic,4096) reduction(+:n_sub,n_half,n_edges,n_E1,n_checks,n_bad) reduction(max:maxN)
    for(ll it=0; it<iters; it++){
        ll idx=it;
        if(sample>0){ unsigned long long z=(unsigned long long)it*0x9E3779B97F4A7C15ULL+0x1234567ULL;
            z^=z>>30; z*=0xBF58476D1CE4E5B9ULL; z^=z>>27; z*=0x94D049BB133111EBULL; z^=z>>31; idx=(ll)(z%(unsigned long long)total); }
        ll cx[MAXN],cy[MAXN], t=idx;
        for(int i=0;i<n;i++){ cx[i]=t%B-K; t/=B; cy[i]=t%B-K; t/=B; }
        if(sample==0){ int skip=0;                      /* canonical column signs and order */
            for(int i=0;i<n;i++) if(cx[i]<0||(cx[i]==0&&cy[i]<0)){ skip=1; break; }
            for(int i=0;i+1<n&&!skip;i++) if(cx[i]>cx[i+1]||(cx[i]==cx[i+1]&&cy[i]>cy[i+1])) skip=1;
            if(skip) continue; }
        ll g=0; for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) g=gcdll(g,cx[i]*cy[j]-cy[i]*cx[j]);
        if(g!=1) continue;                              /* columns generate Z^2  <=>  U connected */
        int proper=1;
        for(int i=0;i<n&&proper;i++){ int span=0;
            for(int a=0;a<n&&!span;a++){ if(a==i)continue; for(int b=a+1;b<n;b++){ if(b==i)continue; if(cx[a]*cy[b]-cy[a]*cx[b]!=0){span=1;break;} } }
            if(!span) proper=0; }
        if(!proper) continue;
        n_sub++;
        ll sx=0,sy=0,X=0,Y=0; for(int i=0;i<n;i++){ sx+=cx[i]; sy+=cy[i]; X+=absll(cx[i]); Y+=absll(cy[i]); }
        if(!(sx&1) && !(sy&1)){ n_half++; continue; }   /* ML(U) = 1/2 = ML(1,3,5) */
        ll Del[MAXN]; for(int j=0;j<n;j++){ Del[j]=0; for(int i=0;i<n;i++) Del[j]+=absll(cx[j]*cy[i]-cy[j]*cx[i]); }
        /* lambda* = bn/bd = min gauge over the coset; Z lies in the box |x|<=X, |y|<=Y and sigma has gauge <= 1 */
        ll bn=1,bd=1;
        for(ll x=-X;x<=X;x++){ if((x-sx)&1) continue;
            for(ll y=-Y;y<=Y;y++){ if((y-sy)&1) continue;
                ll mn=0,md=1; for(int j=0;j<n;j++){ if(!Del[j])continue; ll nu=absll(cx[j]*y-cy[j]*x); if(nu*md>mn*Del[j]){mn=nu;md=Del[j];} }
                if(mn*bd<bn*md){ bn=mn; bd=md; } } }
        ll mun=bd-bn, mud=2*bd;                         /* ML(U) = mun/mud */
        for(ll x=-X;x<=X;x++){ if((x-sx)&1) continue;
            for(ll y=-Y;y<=Y;y++){ if((y-sy)&1) continue;
                ll mn=0,md=1; for(int j=0;j<n;j++){ if(!Del[j])continue; ll nu=absll(cx[j]*y-cy[j]*x); if(nu*md>mn*Del[j]){mn=nu;md=Del[j];} }
                if(mn*bd!=bn*md) continue;              /* (x,y) is a minimiser t* */
                for(int j=0;j<n;j++){ if(!Del[j])continue;
                    if(absll(cx[j]*y-cy[j]*x)*bd!=bn*Del[j]) continue;      /* edge parallel to c_j passes through t* */
                    ll gj=gcdll(cx[j],cy[j]), ux=cx[j]/gj, uy=cy[j]/gj;
                    int dup=0; for(int j2=0;j2<j;j2++) if(Del[j2] && cx[j2]*uy-cy[j2]*ux==0){ dup=1; break; }
                    if(dup) continue;
                    ll gg,a,b; egcd(ux,uy,&gg,&a,&b);   /* unimodular map p -> (det(p,u), a p_x + b p_y), u -> (0,1) */
                    ll tx=uy*x-ux*y, ty=a*x+b*y;
                    if(tx<0) continue;                  /* the edge through -t* is treated when -t* comes up */
                    ll E=0,N=0,Q=0;
                    for(int i=0;i<n;i++){ if(cx[i]==0&&cy[i]==0) continue;
                        ll px=uy*cx[i]-ux*cy[i], py=a*cx[i]+b*cy[i];
                        if(px==0) E+=absll(py); else { if(px<0){px=-px;py=-py;} N+=px; Q+=py; } }
                    ll k=tx;
                    if(k*bd!=bn*N || k<=0 || k>=N || ((N-k)&1)){ n_bad++; printf("normal form inconsistent\n"); continue; }
                    n_edges++; if(E==1) n_E1++; if(N>maxN) maxN=N;
                    int found=0;
                    for(ll Qp=Q-E+1; Qp<=Q+E-1; Qp+=2){
                        if(absll(N*ty-k*Qp)>k) continue;
                        found=1; n_checks++;
                        ll d=gcdll(Qp,N);
                        if(k*d>N){ n_bad++; printf("k*d > N\n"); continue; }
                        ll N1=N/d, Q1=(((Qp/d)%N1)+N1)%N1, gsel=-1;
                        for(ll q=1;q<N;q++){ if(gcdll(q,N)!=1) continue; if(((q%N1)*Q1+1)%N1==0){ gsel=q; break; } }
                        if(gsel<0){ n_bad++; printf("no g\n"); continue; }
                        ll tn,td; ML3(gsel,N-gsel,d,&tn,&td);
                        if(tn*mud!=mun*td){
                            #pragma omp critical
                            { printf("MISMATCH  columns:"); for(int i=0;i<n;i++) printf(" (%lld,%lld)",cx[i],cy[i]);
                              printf("  ML(U)=%lld/%lld  triple=(%lld,%lld,%lld)  ML=%lld/%lld\n",mun,mud,gsel,N-gsel,d,tn,td); }
                            n_bad++; }
                    }
                    if(!found){ n_bad++; printf("no admissible Q'\n"); }
                }
            } }
    }
    printf("K=%d n=%d %s: %lld proper subtori, %lld with ML=1/2, %lld optimal edges (%lld with E=1), %lld triples compared, largest N=%lld, FAILURES=%lld\n",
           K,n,sample>0?"sample":"exhaustive",n_sub,n_half,n_edges,n_E1,n_checks,maxN,n_bad);
    return n_bad!=0;
}
