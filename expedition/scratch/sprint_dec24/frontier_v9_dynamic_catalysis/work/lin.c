#include <math.h>
#include <string.h>
#include <omp.h>
#define MX 8
typedef double M[MX][MX];
static void mm(int n,M a,M b,M c){M r;for(int i=0;i<n;i++)for(int j=0;j<n;j++){double s=0;for(int k=0;k<n;k++)s+=a[i][k]*b[k][j];r[i][j]=s;}memcpy(c,r,sizeof(M));}
/* E=exp(W t), S=int_0^t exp(W u)du, scaling+squaring */
static void ex(int n,M W,double t,M E,M S){
  double q=0;for(int i=0;i<n;i++)if(-W[i][i]>q)q=-W[i][i];
  int s=0;double qt=q*t;while(qt>0.25){qt*=0.5;s++;}double h=ldexp(t,-s);
  M Wh,T;for(int i=0;i<n;i++)for(int j=0;j<n;j++){Wh[i][j]=W[i][j]*h;T[i][j]=E[i][j]=S[i][j]=(i==j);}
  for(int k=1;k<14;k++){mm(n,T,Wh,T);for(int i=0;i<n;i++)for(int j=0;j<n;j++){T[i][j]/=k;E[i][j]+=T[i][j];S[i][j]+=T[i][j]/(k+1);}}
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){S[i][j]*=h;if(E[i][j]<0)E[i][j]=0;}
  for(int r=0;r<s;r++){M X;mm(n,E,S,X);for(int i=0;i<n;i++)for(int j=0;j<n;j++)S[i][j]+=X[i][j];mm(n,E,E,E);
    for(int j=0;j<n;j++){double c=0;for(int i=0;i<n;i++)c+=E[i][j];for(int i=0;i<n;i++)E[i][j]/=c;}}
}
static void gth(int n,M P,double*p){M A;for(int i=0;i<n;i++)for(int j=0;j<n;j++)A[i][j]=P[j][i];
  for(int k=n-1;k>0;k--){double s=0;for(int j=0;j<k;j++)s+=A[k][j];if(s<=0)s=1e-300;for(int i=0;i<k;i++)A[i][k]/=s;for(int i=0;i<k;i++)for(int j=0;j<k;j++)A[i][j]+=A[i][k]*A[k][j];}
  p[0]=1;double t=1;for(int k=1;k<n;k++){p[k]=0;for(int i=0;i<k;i++)p[k]+=p[i]*A[i][k];t+=p[k];}for(int k=0;k<n;k++)p[k]/=t;}
void evalb(int N,int n,int K,int S,const int*I,const int*J,const double*kp,const double*km,const double*ts,double*fl,double*occ){
#pragma omp parallel for schedule(dynamic,16)
  for(int a=0;a<N;a++){M E[40],Q[40],P;double p[MX],r[MX];
    for(int k=0;k<K;k++){M W;memset(W,0,sizeof W);const double*f=kp+(a*K+k)*S,*b=km+(a*K+k)*S;
      for(int s=0;s<S;s++){int i=I[s],j=J[s];W[j][i]+=f[s];W[i][i]-=f[s];W[i][j]+=b[s];W[j][j]-=b[s];}
      if(K==1){ /* steady state via GTH on generator */ M PP;double q=0;for(int i=0;i<n;i++)if(-W[i][i]>q)q=-W[i][i];for(int i=0;i<n;i++)for(int j=0;j<n;j++)PP[i][j]=W[i][j]/q+(i==j);gth(n,PP,p);
        for(int s=0;s<S;s++)fl[a*S+s]=f[s]*p[I[s]]-b[s]*p[J[s]];for(int i=0;i<n;i++)occ[a*n+i]=p[i];goto done;}
      ex(n,W,ts[a*K+k],E[k],Q[k]);if(k==0)memcpy(P,E[0],sizeof(M));else mm(n,E[k],P,P);}
    gth(n,P,p);double T=0;for(int k=0;k<K;k++)T+=ts[a*K+k];
    for(int k=0;k<K;k++){double*o=occ+(a*K+k)*n;for(int i=0;i<n;i++){o[i]=0;r[i]=0;for(int j=0;j<n;j++){o[i]+=Q[k][i][j]*p[j];r[i]+=E[k][i][j]*p[j];}o[i]/=T;}
      memcpy(p,r,sizeof p);const double*f=kp+(a*K+k)*S,*b=km+(a*K+k)*S;for(int s=0;s<S;s++)fl[(a*K+k)*S+s]=f[s]*o[I[s]]-b[s]*o[J[s]];}
    done:;}
}
