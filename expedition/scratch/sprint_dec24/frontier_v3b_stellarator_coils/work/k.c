#include <stddef.h>
#include <math.h>
/* P (n,3) X,T (q,3); B(n,3), M (n,3,nd): dB/dp with J0,J1 (q,3,nd) handled for Fourier: basis Pb,Db (q,m), dof order (j,b) */
void bsj(int n,int q,int m,const double*P,const double*X,const double*T,double f,const double*Pb,const double*Db,double*restrict B,double*restrict G,double*restrict M){
  for(int p=0;p<n;p++){
    double A[9][256],C[3][256]; double b0=0,b1=0,b2=0;
    #pragma omp simd reduction(+:b0,b1,b2)
    for(int k=0;k<q;k++){
      double r0=P[3*p]-X[3*k],r1=P[3*p+1]-X[3*k+1],r2=P[3*p+2]-X[3*k+2],t0=T[3*k],t1=T[3*k+1],t2=T[3*k+2];
      double i2=1/(r0*r0+r1*r1+r2*r2),i3=f*i2*sqrt(i2),i5=3*i3*i2;
      double c0=t1*r2-t2*r1,c1=t2*r0-t0*r2,c2=t0*r1-t1*r0;
      b0+=c0*i3;b1+=c1*i3;b2+=c2*i3;
      double d0=c0*i5,d1=c1*i5,d2=c2*i5;
      A[0][k]=d0*r0;A[1][k]=d0*r1+t2*i3;A[2][k]=d0*r2-t1*i3;
      A[3][k]=d1*r0-t2*i3;A[4][k]=d1*r1;A[5][k]=d1*r2+t0*i3;
      A[6][k]=d2*r0+t1*i3;A[7][k]=d2*r1-t0*i3;A[8][k]=d2*r2;
      C[0][k]=r0*i3;C[1][k]=r1*i3;C[2][k]=r2*i3;
    }
    B[3*p]=b0;B[3*p+1]=b1;B[3*p+2]=b2;
    static const int ci[9]={-1,2,1,2,-1,0,1,0,-1}; static const double cs[9]={0,1,-1,-1,0,1,1,-1,0};
    for(int e=0;e<9;e++){
      double s=0; for(int k=0;k<q;k++) s+=A[e][k]; G[9*p+e]=-s;
      if(m){ double*o=M+(size_t)p*9*m+(size_t)e*m; for(int b=0;b<m;b++)o[b]=0;
        for(int k=0;k<q;k++){ double a=A[e][k],c=ci[e]<0?0:cs[e]*C[ci[e]][k]; const double*pb=Pb+(size_t)k*m,*db=Db+(size_t)k*m; for(int b=0;b<m;b++)o[b]+=a*pb[b]+c*db[b]; } }
    }
  }
}
