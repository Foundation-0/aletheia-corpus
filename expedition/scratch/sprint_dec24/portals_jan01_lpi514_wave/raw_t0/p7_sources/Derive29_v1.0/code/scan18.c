/* Best base for short mass formulas: real masses against many made-up sets.
   stdin: RNG floor?, 9 values ln(m/v), 9 errors ; args: sets, null type (0: factor 1/2..2, 1: factor 1/3..3, 2: log-uniform per family window), price type (0 Elias gamma, 1 unary |i|+|j|), shared (1) or own (0), seed
   price of exponents as Elias gamma of n+1 ; exponents n = 0..12 (m/v ~ r^(-n/2)) ; bases 3..40 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
static uint64_t S[2]; static uint64_t rot(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static double U(void){uint64_t a=S[0],b=S[1],r=a+b;b^=a;S[0]=rot(a,24)^b^(b<<16);S[1]=rot(b,37);return (r>>11)*0x1.0p-53;}
static int eg(int n){int k=0;while((n>>(k+1))>0)k++;return 2*k+1;}
#define NG 420000
#define NQ 18
static float *H[NQ]; static const double lo=-20,st=1e-4; static double G0[NQ]; static int cn[13];
#define NF 13
static const int FA[NF][4]={{1,0,0,0},{2,1,2,0},{3,3,4,5},{3,6,7,8},{1,9,0,0},{1,10,0,0},{1,11,0,0},{1,12,0,0},{1,13,0,0},{1,14,0,0},{1,15,0,0},{1,16,0,0},{1,17,0,0}};
static double bits(const double*x,double lr,int shared,int*nb){
  double tot=0;
  for(int f=0;f<NF;f++){ if(shared){double bst=-1e9;int bn=0;for(int n=0;n<13;n++){double g=-cn[n];for(int q=1;q<=FA[f][0];q++){int m=FA[f][q];long i=(long)((x[m]+n*lr/2-lo)/st);g+=G0[m]+H[m][i];}if(g>bst){bst=g;bn=n;}}if(nb)nb[f]=bn;if(bst>0)tot+=bst;}
    else for(int q=1;q<=FA[f][0];q++){int m=FA[f][q];double bst=-1e9;for(int n=0;n<13;n++){long i=(long)((x[m]+n*lr/2-lo)/st);double g=G0[m]+H[m][i]-cn[n];if(g>bst)bst=g;}if(bst>0)tot+=bst;}}
  return tot;}
int main(int c,char**v){
  int N=atoi(v[1]),nt=atoi(v[2]),pt=atoi(v[3]),sh=atoi(v[4]);S[0]=0x9E3779B97F4A7C15ULL*(atoi(v[5])+1);S[1]=0xBF58476D1CE4E5B9ULL;for(int i=0;i<50;i++)U();
  double x[NQ],s[NQ];for(int i=0;i<NQ;i++)if(scanf("%lf",x+i)!=1)return 1;for(int i=0;i<NQ;i++)if(scanf("%lf",s+i)!=1)return 1;
  double R=log(1e7),l2=log(2.);for(int n=0;n<13;n++)cn[n]=eg(n+1);
  double cc[400];int pb[400],nc=0;for(int i=-12;i<=8;i++)for(int j=-2;j<=2;j++){cc[nc]=.5*(i*log(2.)+j*log(3.));pb[nc]=pt?(1+2*abs(i)+ (j?1+2*abs(j):1)):(eg(1+abs(i))+(i?1:0)+eg(1+abs(j))+(j?1:0));nc++;}
  for(int q=0;q<NQ;q++){G0[q]=log2(R/(s[q]*sqrt(2*M_PI)));H[q]=malloc(NG*sizeof(float));for(long g=0;g<NG;g++){double u=lo+(g+.5)*st,b=-1e9;for(int k=0;k<nc;k++){double z=(u-cc[k])/s[q],w=-z*z/2/l2-pb[k];if(w>b)b=w;}H[q][g]=b;}}
  int nb=(int)(log(40./3)/.0012);double best=0,bl=0;for(int i=0;i<nb;i++){double lr=log(3.)+i*.0012,t=bits(x,lr,sh,0);if(t>best){best=t;bl=lr;}}
  int e[NF];bits(x,bl,1,e);printf("real: best base %.3f with %.1f bits, exponents/2:",exp(bl),best);for(int i=0;i<NF;i++)printf(" %d",e[i]);{double t1=bits(x,log(11.939),sh,0),t2=bits(x,log(9.789),sh,0);printf(" ; at 11.939 %.1f, at 9.789 %.1f ;",t1,t2);}
  long ge=0;double m1=0,m2=0,mx=0;
  for(int a=0;a<N;a++){double y[NQ];double w=nt==1?log(3.):log(2.);for(int q=0;q<NQ;q++)y[q]=x[q]+w*(2*U()-1);
    if(nt==2){ /* family window: each mass anywhere within a factor e^1.5 about the family's mean */ for(int f=0;f<NF;f++){double mm=0;for(int q=1;q<=FA[f][0];q++)mm+=x[FA[f][q]]/FA[f][0];for(int q=1;q<=FA[f][0];q++)y[FA[f][q]]=mm+1.5*(2*U()-1);}}
    double b=0;for(int i=0;i<nb;i++){double t=bits(y,log(3.)+i*.0012,sh,0);if(t>b)b=t;}m1+=b;m2+=b*b;if(b>mx)mx=b;if(b>=best)ge++;}
  m1/=N;printf(" made-up (%d): mean %.1f rms %.1f max %.1f ; as good: %ld = %.5f\n",N,m1,sqrt(m2/N-m1*m1),mx,ge,(double)ge/N);return 0;}
