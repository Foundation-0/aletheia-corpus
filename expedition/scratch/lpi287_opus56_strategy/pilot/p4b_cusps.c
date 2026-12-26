/* For each triangle: M={9 det S>2}. Trace boundary by rays from argmax; test star-shape, connectivity,
   cusp type (A3+ would be a local counterexample to Maxwell n=3), simplicity of the caustic. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define N 720
static double A[3][2];
static double rnd(){return rand()/(RAND_MAX+1.0);}
static int bary(double x,double y,double*m,double*r){double D=(A[1][0]-A[0][0])*(A[2][1]-A[0][1])-(A[1][1]-A[0][1])*(A[2][0]-A[0][0]);int ok=1;
 for(int k=0;k<3;k++){double*a=A[(k+1)%3],*b=A[(k+2)%3];m[k]=((a[0]-x)*(b[1]-y)-(a[1]-y)*(b[0]-x))/D;r[k]=hypot(x-A[k][0],y-A[k][1]);if(m[k]<=0)ok=0;}return ok;}
static double g(double x,double y){double m[3],r[3];if(!bary(x,y,m,r))return -2;double s=0,a=0,b=0;
 for(int k=0;k<3;k++){double c=(x-A[k][0])/r[k],d=(y-A[k][1])/r[k];s+=m[k]*c*c;a+=m[k]*d*d;b+=m[k]*c*d;}return 9*(s*a-b*b)-2;}
static double vvv(double x,double y,double*pv,double*quart){double m[3],r[3];bary(x,y,m,r);double a=0,b=0,c=0;
 for(int k=0;k<3;k++){double p=(x-A[k][0])/r[k],q=(y-A[k][1])/r[k];a+=m[k]*(3*p*p-1);c+=m[k]*(3*q*q-1);b+=3*m[k]*p*q;}
 double th=.5*atan2(2*b,a-c)+M_PI/2;double v0=cos(th),v1=sin(th);if(v0*pv[0]+v1*pv[1]<0){v0=-v0;v1=-v1;}pv[0]=v0;pv[1]=v1;
 double t3=0,t21=0,t4=0,ww=0;for(int k=0;k<3;k++){double p=(x-A[k][0])/r[k],q=(y-A[k][1])/r[k],Q=m[k];double ca=p*v0+q*v1,cb=-p*v1+q*v0,R=r[k];
  t3+=Q*(9*ca-15*ca*ca*ca)/R;t21+=Q*(3*cb-15*ca*ca*cb)/R;t4+=Q*(105*ca*ca*ca*ca-90*ca*ca+9)/(R*R);ww+=Q*(3*cb*cb-1);}
 *quart=t4-3*t21*t21/ww;return t3;}
static double cx,cy;
static int ray(double t,double*X,double*Y){double c=cos(t),s=sin(t),prev=0;int cr=0;double st=0.004,hit=0;int in=1;
 for(double R=st;R<2.2;R+=st){double v=g(cx+R*c,cy+R*s);if(in&&v<=0){if(!cr){hit=R;}cr++;in=0;}else if(!in&&v>0){in=1;cr++;}if(v<-1.99)break;}
 double lo=hit-st,hi=hit;for(int i=0;i<60;i++){double md=(lo+hi)/2;if(g(cx+md*c,cy+md*s)>0)lo=md;else hi=md;}*X=cx+lo*c;*Y=cy+lo*s;return cr;}
static double o(double*a,double*b,double*c){return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);}
int main(int ac,char**av){int seed=atoi(av[1]),T=atoi(av[2]);srand(seed);int tri=0,empty=0,nonstar=0,disc=0,cusps=0,wrong=0,inter=0,hist[12]={0};double maxq=-1e9;double wA[2]={0,0};
 while(tri<T){double u=rnd(),h=pow(10,-1.3*rnd());A[0][0]=A[0][1]=A[1][1]=0;A[1][0]=1;A[2][0]=.5*u;A[2][1]=h;if(hypot(A[2][0]-1,h)>1)continue;tri++;
  double best=-9;enum{G=90};static signed char in[G+1][G+1];int ni=0;for(int i=1;i<G;i++)for(int j=1;j<G-i;j++){double a=i/(double)G,b=j/(double)G,c=1-a-b;double x=b*A[1][0]+c*A[2][0],y=c*A[2][1];double v=g(x,y);in[i][j]=v>0;ni+=v>0;if(v>best){best=v;cx=x;cy=y;}}
  double st=.01;for(int it=0;it<4000&&st>1e-10;it++){double t=rnd()*2*M_PI,x=cx+st*cos(t),y=cy+st*sin(t),v=g(x,y);if(v>best){best=v;cx=x;cy=y;}else st*=.97;}
  if(best<=1e-6){empty++;continue;}
  if(ni>0){int si=0,sj=0;for(int i=1;i<G&&!si;i++)for(int j=1;j<G-i;j++)if(in[i][j]){si=i;sj=j;break;}static int q[G*G][2];int a=0,b=0;q[b][0]=si;q[b++][1]=sj;in[si][sj]=0;
   while(a<b){int i=q[a][0],j=q[a++][1];int d[6][2]={{1,0},{-1,0},{0,1},{0,-1},{1,-1},{-1,1}};for(int e=0;e<6;e++){int p=i+d[e][0],r=j+d[e][1];if(p>0&&r>0&&p+r<G&&in[p][r]){in[p][r]=0;q[b][0]=p;q[b++][1]=r;}}}if(b!=ni)disc++;}
  static double P[N+1][2],Z[N+1][2];double v[2]={1,0},pt=0;int ns=0,nc=0;
  for(int i=0;i<=N;i++){double t=2*M_PI*i/N,X,Y,qu;if(ray(t,&X,&Y)>1)ns=1;double ov[2]={v[0],v[1]};double w=vvv(X,Y,v,&qu);P[i][0]=X;P[i][1]=Y;double m[3],r[3];bary(X,Y,m,r);
   Z[i][0]=log(m[0]/m[2])+3*log(r[0]/r[2]);Z[i][1]=log(m[1]/m[2])+3*log(r[1]/r[2]);
   if(i&&w*pt<0){double lo=t-2*M_PI/N,hi=t;double vv[2]={ov[0],ov[1]};for(int b=0;b<40;b++){double md=(lo+hi)/2;ray(md,&X,&Y);double w2=vvv(X,Y,vv,&qu);if(w2*pt>0)lo=md;else hi=md;}
     nc++;cusps++;if(qu>maxq){maxq=qu;wA[0]=A[2][0];wA[1]=A[2][1];}if(qu>0)wrong++;}pt=w;}
  nonstar+=ns;hist[nc<11?nc:11]++;int I=0;for(int i=0;i<N&&!I;i++)for(int j=i+2;j<N;j++){if(i==0&&j==N-1)continue;if(o(Z[i],Z[i+1],Z[j])*o(Z[i],Z[i+1],Z[j+1])<0&&o(Z[j],Z[j+1],Z[i])*o(Z[j],Z[j+1],Z[i+1])<0){I=1;break;}}
  if(I){inter++;if(inter<3)printf("caustic crossing A3=(%.5f,%.5f) cusps %d nonstar %d\n",A[2][0],A[2][1],nc,ns);}
 }
 printf("seed %d tri %d Mempty %d disconnected %d nonstar %d cusps %d wrongtype %d selfint %d maxquartic %.4f at (%.4f,%.4f) hist",seed,tri,empty,disc,nonstar,cusps,wrong,inter,maxq,wA[0],wA[1]);for(int i=0;i<12;i++)printf(" %d",hist[i]);puts("");}
