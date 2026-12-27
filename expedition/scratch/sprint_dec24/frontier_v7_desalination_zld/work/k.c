#include <math.h>
#define EX(x) exp(x)
static const double AP=0.3915,BPp=1.2,B0=0.0765,B1=0.2664,CP=0.00127;
static const double R=8.314462618,T0=298.15,MW=0.01801528,VW=18.07e-6,VS=20.0e-6;
#define VKG (VW/MW)
#define RT2 (2*R*T0)
#define PIK (RT2*MW/VW)
static double phi(double m){double s=sqrt(m);return 1-AP*s/(1+BPp*s)+m*(B0+B1*exp(-2*s))+CP*m*m;}
static double lng(double m){double s=sqrt(m),e=exp(-2*s);return -AP*(s/(1+BPp*s)+2/BPp*log(1+BPp*s))+2*B0*m+0.5*B1*(1-e*(1+2*s-2*m))+1.5*CP*m*m;}
static double pim(double m){return m<=0?0:PIK*m*phi(m);}
static double gs(double m){return m>0?RT2*m*(log(m)+lng(m)-phi(m)):0;}
static double mus(double m){return RT2*(log(m)+lng(m));}
static double com(double m){return m/(VKG+VS*m);}
static double moc(double c){return c*VKG/(1-VS*c);}
typedef struct{double A,B,K,k,wf;}P;
static double res(const P*p,double J,double cf,double cs,int ro,double dP,double*o){
 double E=exp(J/p->k),q,cfm,ci,cx;
 if(ro){q=cf*E/(J/p->B+E);cfm=q+(cf-q)*E;ci=cx=q;}
 else{double g1=exp(-J/p->k),G=g1*exp(-J*p->K);q=(cf*E-cs*G)/(J/p->B+E-G);cfm=q+(cf-q)*E;cx=q+(cs-q)*g1;ci=q+(cs-q)*G;}
 o[0]=cfm;o[1]=ci;o[2]=cx;o[3]=q;
 return J-p->A*(dP-pim(moc(cfm))+pim(moc(ci)));}
static int flux(const P*p,double mf,double ms,int ro,double dP,double J0,double*o){
 double cf=com(mf),cs=ro?0:com(ms),dr=dP-pim(mf)+(ro?0:pim(ms));
 if(!(dr>5e4))return 1;
 double hi=p->A*(ro?dP:dr*1.05)+1e-12,lo=1e-13,x0=(J0>lo&&J0<hi)?J0:fmin(0.2*hi,p->A*dr),x1,x2,f0,f1=0,t[4];
 f0=res(p,x0,cf,cs,ro,dP,t);if(f0>0)hi=x0;else lo=x0;
 x1=x0*(f0<0?1.02:0.98);
 for(int i=0;i<80;i++){f1=res(p,x1,cf,cs,ro,dP,t);if(f1>0){if(x1<hi)hi=x1;}else if(x1>lo)lo=x1;
  if(fabs(f1)<1e-17||fabs(x1-x0)<1e-14*x1)break;
  x2=f1!=f0?x1-f1*(x1-x0)/(f1-f0):0.5*(lo+hi);if(!(lo<x2&&x2<hi))x2=0.5*(lo+hi);
  x0=x1;f0=f1;x1=x2;}
 o[0]=x1;o[1]=t[3]*x1;o[2]=t[0];o[3]=t[1];o[4]=t[2];return 0;}
static void loc(const P*p,const double*o,double mf,double ms,int ro,double dP,double*l){
 double J=o[0],Js=o[1],mfm=moc(o[2]),mi=moc(o[3]);
 double pf=pim(mf),pfm=pim(mfm),pi=pim(mi),uf=mus(mf),ufm=mus(mfm),ui=mus(mi);
 l[0]=J*J/p->A;l[1]=Js*(VS*dP+ufm-ui);l[2]=J*(pfm-pf)-Js*(ufm-uf);l[3]=l[4]=0;
 if(!ro){double mx=moc(o[4]),px=pim(mx),ux=mus(mx),ps=pim(ms),us=mus(ms);l[3]=J*(px-pi)-Js*(ux-ui);l[4]=J*(ps-px)-Js*(us-ux);}}
static double vol(double w,double s){return w*VKG+s*VS;}
static int rhsm(const P*p,double m,const double*y,double Dw,double Ds,int ro,double*J0,double*d){
 double L=y[0],Vw=0,Vs=0,ms=0;if(!ro){Vw=L-Dw;Vs=m*L-Ds;if(!(Vw>0&&Vs>0))return 2;ms=Vs/Vw;if(ms>6.2)return 3;}
 double dP=y[2]-y[3],o[5],l[5];if(flux(p,m,ms,ro,dP,*J0,o))return 1;*J0=o[0];
 double Jk=o[0]/VKG,den=m*Jk-o[1];if(!(den>0))return 4;double a=L/den;
 d[0]=Jk*a;d[1]=a;d[2]=p->wf/vol(L,m*L)*a;d[3]=ro?0:-p->wf/vol(Vw,Vs)*a;
 loc(p,o,m,ms,ro,dP,l);for(int i=0;i<5;i++)d[4+i]=l[i]*a;d[9]=p->wf*a*(ro?1:2);d[10]=o[0]*a;d[11]=ro?Jk*gs(o[1]/Jk)*a:0;return 0;}
int march(const P*p,double mh,double ml,double L,double Dw,double Ds,double Ph,double Ps,int n,int ro,double*y){
 double sp=mh-ml,h=1.0/n,J0=-1,k[4][12],t[12];for(int i=0;i<12;i++)y[i]=0;y[0]=L;y[2]=Ph;y[3]=Ps;
#define F(T,Y,D) {double T_=(T);if((e=rhsm(p,mh-sp*T_*T_,Y,Dw,Ds,ro,&J0,D)))return e;for(int j=0;j<12;j++)(D)[j]*=2*sp*T_;}
 for(int i=0;i<n;i++){int e;double x=i*h;
  F(x,y,k[0]); for(int j=0;j<12;j++)t[j]=y[j]+h/2*k[0][j];
  F(x+h/2,t,k[1]); for(int j=0;j<12;j++)t[j]=y[j]+h/2*k[1][j];
  F(x+h/2,t,k[2]); for(int j=0;j<12;j++)t[j]=y[j]+h*k[2][j];
  F((i+1)*h,t,k[3]); for(int j=0;j<12;j++)y[j]+=h/6*(k[0][j]+2*k[1][j]+2*k[2][j]+k[3][j]);}
 return 0;}
static int rhsa(const P*p,const double*y,double*J0,double*d){double m=y[1]/y[0],o[5],l[5];
 if(!(m>0)||flux(p,m,0,1,y[2],*J0,o))return 1;*J0=o[0];double Jk=o[0]/VKG;loc(p,o,m,0,1,y[2],l);
 d[0]=-Jk;d[1]=-o[1];d[2]=-p->wf/vol(y[0],y[1]);d[3]=l[0];d[4]=l[1];d[5]=l[2];d[6]=p->wf;d[7]=o[0];d[8]=Jk*gs(o[1]/Jk);d[9]=o[0]*o[0];return 0;}
int axial(const P*p,double mT,double Pin,double jref,double yp,int n,double*w0,double*y){
 double da=1.0/n,J0=-1,k[4][10],t[10];*w0=(jref/yp)/(VKG+VS*mT);for(int i=0;i<10;i++)y[i]=0;y[0]=*w0;y[1]=mT**w0;y[2]=Pin;
 for(int i=0;i<n;i++){
  if(rhsa(p,y,&J0,k[0]))return 1;
  for(int j=0;j<10;j++)t[j]=y[j]+da/2*k[0][j]; if(rhsa(p,t,&J0,k[1]))return 1;
  for(int j=0;j<10;j++)t[j]=y[j]+da/2*k[1][j]; if(rhsa(p,t,&J0,k[2]))return 1;
  for(int j=0;j<10;j++)t[j]=y[j]+da*k[2][j]; if(rhsa(p,t,&J0,k[3]))return 1;
  for(int j=0;j<10;j++)y[j]+=da/6*(k[0][j]+2*k[1][j]+2*k[2][j]+k[3][j]);}
 return 0;}
