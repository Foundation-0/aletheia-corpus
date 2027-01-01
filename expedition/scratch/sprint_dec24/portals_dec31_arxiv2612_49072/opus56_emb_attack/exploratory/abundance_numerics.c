/* EXPLORATORY floating-point numerics (NOT certified).
   usage: a.out a mult_wing Jpair Jmax vmax dv Mmax hfrac  -> table over K */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
static const double PI=3.14159265358979323846;
static long gcdl(long a,long b){a=labs(a);b=labs(b);while(b){long t=a%b;a=b;b=t;}return a;}
static long inv(long k,long m){long a=k,b=m,x=1,y=0;while(b){long q=a/b,t=a%b;a=b;b=t;t=x-q*y;x=y;y=t;}return ((x%m)+m)%m;}
static double kl(long J,long j,long m){double s=0;for(long k=0;k<m;k++)if(gcdl(k,m)==1||m==1){long r=((J*k+j*(m==1?0:inv(k,m)))%m+m)%m;s+=cos(2*PI*r/m);}return s;}
static double cc(double b,double x,double m){double t=2*PI*sqrt(fabs(b))*x/m;return b>=0?cos(t):cosh(t);}
static double I(double w){double x=fabs(w)/2;double n=x<1e-3?1-x*x/10:3*(sin(x)-x*cos(x))/(x*x*x);return cos(1.5*w)*n;}
static double wg(double r){return exp(-r*r)/sqrt(PI);}
static double g(long J,double v){
  if(J){double s=0,A=sqrt(2.0*J+v*v),d=asinh(v/sqrt(2.0*J));for(long m=1;m<=J;m++)if(J%m==0){double r0=0.5*log((double)(J/m)/m);s+=2*(wg(r0+d)+wg(r0-d))/A;}return s;}
  double s=2*sqrt(2.0);if(v<1e-9)return s;double t=0;for(long n=1;n<200000;n++){double l=log(sqrt(2.0)*v/n);double q=wg(l);t+=q;if(l<0&&q<1e-14)break;}return s+4*t/v;}
int main(int c,char**A){
  double a=atof(A[1]),N=atof(A[2]);long Jp=atol(A[3]),JM=atol(A[4]);double vm=atof(A[5]),dv=atof(A[6]);long MM=atol(A[7]);double hf=atof(A[8]);
  double h=hf*a; long nv=(long)(vm/dv+.5); if(nv&1)nv++;
  double C=8*pow(PI,4)/(3*1.2020569031595942);
  double *s=malloc((JM+1)*(nv+1)*sizeof(double)),*G=malloc((JM+1)*(nv+1)*sizeof(double));
  double wz=2*h+Jp-a;
  #pragma omp parallel for schedule(dynamic)
  for(long J=0;J<=JM;J++){
    double *S0=malloc((MM+1)*8),*S1=malloc((MM+1)*8),*Sm=malloc((MM+1)*8),*P=malloc((MM+1)*8),*Q=malloc((MM+1)*8);
    for(long m=1;m<=MM;m++){S0[m]=kl(J,0,m);S1[m]=kl(J,1,m);Sm[m]=kl(J,-1,m);P[m]=kl(J,Jp,m);Q[m]=kl(J,-Jp,m);}
    for(long i=0;i<=nv;i++){double v=i*dv;if(i==0)v=1e-6;double X=sqrt(2.0*J+v*v),r=0;
      for(long m=1;m<=MM;m++){double q=m;
        /* direct auxiliary subtractions: spin 0 mass 2, spin +-1 mass -1, spin +-Jp mass N; z=|j|+u^2 */
        double t=S0[m]*(cc(-a,X,q)*cc(-a,v,q)+cc(2-a,X,q)*cc(2-a,v,q)-(I(2*PI*(X+v)/q)+I(2*PI*(X-v)/q)));
        double bal1=0,balm=0,balP=0,balQ=0;
        if(!(Jp==1&&N==1)){int n=64;for(int k=0;k<=n;k++){double u=1+(double)k/n,wq=(k==0||k==n?1:(k&1?4:2))/(3.0*n)*6*(u-1)*(2-u);
            double R1=sqrt(u*u+2),RP=sqrt(u*u+2*Jp);
            bal1+=wq*cos(2*PI*R1*X/q)*cos(2*PI*u*v/q);balm+=wq*cos(2*PI*u*X/q)*cos(2*PI*R1*v/q);
            balP+=wq*cos(2*PI*RP*X/q)*cos(2*PI*u*v/q);balQ+=wq*cos(2*PI*u*X/q)*cos(2*PI*RP*v/q);}}
        t-=S1[m]*(cc(2-a,X,q)*cc(-a,v,q)-bal1)+Sm[m]*(cc(-a,X,q)*cc(2-a,v,q)-balm);
        t+=N*(P[m]*(cc(wz+Jp,X,q)*cc(wz-Jp,v,q)-balP)+Q[m]*(cc(wz-Jp,X,q)*cc(wz+Jp,v,q)-balQ));
        r+=2/q*t;}
      double Mj=(J==0)?2:0; if(J==1)Mj-=1; if(J==Jp)Mj+=N;
      double sub=(v>1&&v<2)?6*(v-1)*(2-v):0;
      s[J*(nv+1)+i]=-Mj*sub+2*r/X; G[J*(nv+1)+i]=g(J,v);}
    free(S0);free(S1);free(Sm);free(P);free(Q);}
  /* kappa matrix */
  long R=JM<60?JM:60; double *kap=calloc((R+1)*(2*JM+1),8); int M2=120;
  #pragma omp parallel for schedule(dynamic)
  for(long Jo=0;Jo<=R;Jo++)for(long j=-JM;j<=JM;j++){double t=0,ph=0;for(long m=1;m<=M2;m++){t+=fabs(kl(Jo,j,m))/((double)m*m*m);}
    /* trivial tail */ (void)ph; kap[Jo*(2*JM+1)+j+JM]=t+0.6079/M2;}
  double K0=1.3684327776202058; double Ks[24];{const char*e=getenv("KS");char b[4096];snprintf(b,4096,"%s",e?e:"0,1,2,3,5,7,10,15,20,30,50,70,100,150,200,300,500,1000,2000,5000,10000,30000,100000,1000000");int n=0;for(char*p=strtok(b,",");p&&n<24;p=strtok(NULL,","))Ks[n++]=atof(p);while(n<24)Ks[n]=Ks[n-1],n++;};
  printf("a=%g wing h=%g N=%g Jp=%ld\n%8s %9s %9s %9s %9s %9s %s\n",a,h,N,Jp,"K","eps_HX","eps(4/p2)","eps_matrix","q_HXconst","q_matrix","minL(J,v)");
  for(int k=0;k<24;k++){double K=Ks[k],tot=0;double *q=calloc(JM+1,8),*w=calloc(JM+1,8);double mn=1e300;long mj=0;double mv=0;
    for(long J=0;J<=JM;J++){for(long i=0;i<=nv;i++){double v=i?i*dv:1e-6,L=s[J*(nv+1)+i]+K*G[J*(nv+1)+i]-(2*J+2*v*v)/sqrt(2.0*J+v*v);
        if(L<mn){mn=L;mj=J;mv=v;} double ww=(i==0||i==nv)?1:(i&1?4:2);q[J]+=ww*dv/3/L;} tot+=(J?2:1)*q[J];}
    if(mn<=1e-4){printf("%8g  L not positive: min %.3g at J=%ld v=%.3f\n",K,mn,mj,mv);free(q);free(w);continue;}
    double Cr=sqrt(tot),qt=0;
    for(long J=0;J<=JM;J++){for(long i=0;i<=nv;i++){double v=i?i*dv:1e-6,L=s[J*(nv+1)+i]+K*G[J*(nv+1)+i]-(2*J+2*v*v)/sqrt(2.0*J+v*v),u=v+Cr;
        double ww=(i==0||i==nv)?1:(i&1?4:2);w[J]+=ww*dv/3*u*sqrt(u*u+2*J)/L;} qt+=(J?2:1)*w[J];}
    double em=0,qm=0;for(long Jo=0;Jo<=R;Jo++){double e=0,z=0;for(long j=-JM;j<=JM;j++){double kk=kap[Jo*(2*JM+1)+j+JM];if(Jo==0&&j==0)kk=K0;if(kk>K0)kk=K0;e+=kk*q[labs(j)];z+=kk*w[labs(j)];}if(e>em)em=e;if(z>qm)qm=z;}
    printf("%8g %9.4f %9.4f %9.4f %9.4f %9.4f  %.3g (%ld,%.2f)\n",K,C/8*tot,C/(2*PI*PI)*tot,8*em,C/2*qt,8*PI*PI*qm,mn,mj,mv);free(q);free(w);}
}
