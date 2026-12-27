#include <math.h>
#include <string.h>
#include <stdlib.h>
#include <omp.h>
#define N 9
#define S 14
#define Q 8
/* step: reactants a0,a1(-1), products b0,b1(-1) */
typedef struct{int n,s;int ra[S][2],pr[S][2];double z[S],b[S],lk[S],g0[S];double w[N][N];int hs[2];int ps[2];int nsite;int s0[2];}Net;
static double ex(double x){return exp(x>300?300:(x<-300?-300:x));}
static void rates(const Net*o,double U,const double*y,double*r,double dr[S][N],double*rg){
  for(int j=0;j<o->s;j++){double g=o->g0[j]+o->z[j]*U,dg[N]={0};
    for(int i=0;i<o->n;i++){double d=0;for(int e=0;e<2;e++){if(o->pr[j][e]>=0)d+=o->w[o->pr[j][e]][i];if(o->ra[j][e]>=0)d-=o->w[o->ra[j][e]][i];}dg[i]=d;g+=d*y[i];}
    double kf=ex(o->lk[j]-o->b[j]*g),kb=ex(o->lk[j]+(1-o->b[j])*g);int a=o->ra[j][0],a2=o->ra[j][1],p=o->pr[j][0],p2=o->pr[j][1];
    double f=kf*y[a]*(a2>=0?y[a2]:1),b=kb*y[p]*(p2>=0?y[p2]:1);r[j]=f-b;
    if(dr){double c=-o->b[j]*f-(1-o->b[j])*b;for(int i=0;i<o->n;i++)dr[j][i]=c*dg[i];
      dr[j][a]+=kf*(a2>=0?y[a2]:1);if(a2>=0)dr[j][a2]+=kf*y[a];dr[j][p]-=kb*(p2>=0?y[p2]:1);if(p2>=0)dr[j][p2]-=kb*y[p];}}
}
static void rhs(const Net*o,const double*r,double*f){for(int i=0;i<o->n;i++)f[i]=0;for(int j=0;j<o->s;j++){for(int e=0;e<2;e++){if(o->ra[j][e]>=0)f[o->ra[j][e]]-=r[j];if(o->pr[j][e]>=0)f[o->pr[j][e]]+=r[j];}}}
static int lu(int n,double A[N][N],int*pv){for(int k=0;k<n;k++){int m=k;for(int i=k+1;i<n;i++)if(fabs(A[i][k])>fabs(A[m][k]))m=i;pv[k]=m;if(A[m][k]==0)return 1;if(m!=k)for(int j=0;j<n;j++){double t=A[k][j];A[k][j]=A[m][j];A[m][j]=t;}
  for(int i=k+1;i<n;i++){A[i][k]/=A[k][k];for(int j=k+1;j<n;j++)A[i][j]-=A[i][k]*A[k][j];}}return 0;}
static void sol(int n,double A[N][N],int*pv,double*b){for(int k=0;k<n;k++){double t=b[pv[k]];b[pv[k]]=b[k];b[k]=t;}for(int i=1;i<n;i++)for(int j=0;j<i;j++)b[i]-=A[i][j]*b[j];for(int i=n-1;i>=0;i--){for(int j=i+1;j<n;j++)b[i]-=A[i][j]*b[j];b[i]/=A[i][i];}}
/* integrate autonomous phase of length T; q accumulates step extents */
static int phase(const Net*o,double U,double*y,double T,double*q,double tol){
  double t=0,h=1e-9<T?1e-9:T;int n=o->n;int it=0;
  while(t<T){if(++it>4000)return 1;if(h>T-t)h=T-t;double r0[S],dr[S][N],f0[N],J[N][N],A[N][N];int pv[N];rates(o,U,y,r0,dr,0);rhs(o,r0,f0);
    for(int k=0;k<n;k++){double c[S],g[N];for(int j=0;j<o->s;j++)c[j]=dr[j][k];rhs(o,c,g);for(int i=0;i<n;i++)J[i][k]=g[i];}
    for(int i=0;i<n;i++)for(int k=0;k<n;k++)A[i][k]=-J[i][k]+(i==k?2.0/h:0);if(lu(n,A,pv))return 1;
    double K[4][N],R[4][S],QK[4][S];
    static const double a[4][3]={{0,0,0},{0,0,0},{2,0,0},{2,0,1}},c[4][3]={{0,0,0},{4,0,0},{1,-1,0},{1,-1,-8.0/3}},m[4]={2,0,1,1};
    for(int s=0;s<4;s++){double ys[N];for(int i=0;i<n;i++){ys[i]=y[i];for(int l=0;l<s;l++)ys[i]+=a[s][l]*K[l][i];}
      if(s<2)memcpy(R[s],r0,sizeof r0);else rates(o,U,ys,R[s],0,0);double f[N];rhs(o,R[s],f);
      for(int i=0;i<n;i++){K[s][i]=f[i];for(int l=0;l<s;l++)K[s][i]+=c[s][l]*K[l][i]/h;}sol(n,A,pv,K[s]);
      for(int j=0;j<o->s;j++){double v=R[s][j];for(int i=0;i<n;i++)v+=dr[j][i]*K[s][i];for(int l=0;l<s;l++)v+=c[s][l]*QK[l][j]/h;QK[s][j]=v*h/2;}}
    double e=0;for(int i=0;i<n;i++){double v=fabs(K[3][i])/(tol*(1e-6+fabs(y[i])*1.0)+1e-12);if(v>e)e=v;}
    double fac=0.9*pow(e+1e-12,-1.0/3);if(fac>8)fac=8;if(fac<0.1)fac=0.1;
    if(e<=1){t+=h;for(int i=0;i<n;i++)for(int s=0;s<4;s++)y[i]+=m[s]*K[s][i];for(int j=0;j<o->s;j++)for(int s=0;s<4;s++)q[j]+=m[s]*QK[s][j];
      for(int i=0;i<n;i++)if(y[i]<0&&y[i]>-1e-9)y[i]=0;h*=fac;if(T-t<1e-13*T)break;}else h*=fac<0.9?fac:0.9;}
  return 0;}
/* par: per design: g0[s] , U[K], ts[K], site totals ; out: mean flux per phase */
int solve(int B,int n,int s,const int*ra,const int*pr,const double*z,const double*b,const double*lk,const double*w,const double*g0,int K,const double*U,const double*ts,int nsite,const int*sfirst,const double*tot,double tol,double*fl,double*yout){
  int bad=0;
#pragma omp parallel for schedule(dynamic,1) reduction(+:bad)
  for(int a=0;a<B;a++){Net o;memset(&o,0,sizeof o);o.n=n;o.s=s;for(int j=0;j<s;j++){for(int e=0;e<2;e++){o.ra[j][e]=ra[2*j+e];o.pr[j][e]=pr[2*j+e];}o.z[j]=z[j];o.b[j]=b[j];o.lk[j]=lk[j];o.g0[j]=g0[a*s+j];}
    for(int i=0;i<n;i++)for(int k=0;k<n;k++)o.w[i][k]=w[i*n+k];
    double y[N]={0},q[S];int fail=0;for(int k=0;k<nsite;k++)y[sfirst[k]]=tot[a*nsite+k];
    double P=0;for(int k=0;k<K;k++)P+=ts[a*K+k];
    if(K==1){fail|=phase(&o,U[a],y,1e8,(memset(q,0,sizeof q),q),tol);double r[S];rates(&o,U[a],y,r,0,0);for(int j=0;j<s;j++)fl[a*s+j]=r[j];}
    else{ int dep[N],nd=0;for(int i=0;i<n;i++){int f=0;for(int k=0;k<nsite;k++)if(sfirst[k]==i)f=1;if(!f)dep[nd++]=i;}
      int conv=0;for(int it=0;it<14&&!fail;it++){double y1[N];memcpy(y1,y,sizeof y);memset(q,0,sizeof q);for(int k=0;k<K;k++)fail|=phase(&o,U[a*K+k],y1,ts[a*K+k],q,tol);
        double d=0;for(int i=0;i<n;i++)d=fmax(d,fabs(y1[i]-y[i]));if(d<1e-7){conv=1;break;}if(it<2){memcpy(y,y1,sizeof y);continue;}
        double A[N][N],rh[N];int pv[N];for(int k=0;k<nd;k++){double yp[N];memcpy(yp,y,sizeof y);int fs=0;for(int u=0;u<nsite;u++)if(sfirst[u]<=dep[k])fs=sfirst[u];double e=(y[fs]>1e-5?1:-1)*1e-6;yp[dep[k]]+=e;yp[fs]-=e;double qq[S]={0};for(int u=0;u<K;u++)fail|=phase(&o,U[a*K+u],yp,ts[a*K+u],qq,tol);
          for(int i=0;i<nd;i++)A[i][k]=(i==k?1:0)-(yp[dep[i]]-y1[dep[i]])/e;}
        for(int i=0;i<nd;i++)rh[i]=y1[dep[i]]-y[dep[i]];if(lu(nd,A,pv)){fail=1;break;}sol(nd,A,pv,rh);double yn[N];memcpy(yn,y,sizeof y);for(int i=0;i<nd;i++)yn[dep[i]]+=rh[i];
        for(int k=0;k<nsite;k++){int f=sfirst[k],l=k+1<nsite?sfirst[k+1]:n;double t=0;for(int i=f+1;i<l;i++){if(yn[i]<0)yn[i]=0;t+=yn[i];}double T=tot[a*nsite+k];if(t>T){for(int i=f+1;i<l;i++)yn[i]*=T/t;t=T;}yn[f]=T-t;}memcpy(y,yn,sizeof y);}
      if(!conv)fail=1;memset(q,0,sizeof q);double y1[N];memcpy(y1,y,sizeof y);for(int k=0;k<K;k++){double qq[S]={0};phase(&o,U[a*K+k],y1,ts[a*K+k],qq,tol);for(int j=0;j<s;j++)fl[(a*K+k)*s+j]=qq[j]/P;}}
    for(int i=0;i<n;i++)yout[a*n+i]=y[i];if(fail){bad++;for(int j=0;j<K*s;j++)fl[a*K*s+j]=NAN;}}
  return bad;}
