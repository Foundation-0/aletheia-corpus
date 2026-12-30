// CPU-only, approximate resolvent in the spin and spatial multiplicity spaces
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <algorithm>
#include <numeric>
#include <vector>
#include <omp.h>
#include <cstdint>
#include <immintrin.h>
using namespace std;
struct Mat {int l,k; vector<int> a,b; vector<double> c;};
struct Block {int n,d,s; size_t off; vector<Mat> ops;};
vector<Block> B;
vector<int> order;
size_t N=0;
double f[5], shift;
using Vec=vector<double>;
void setup(double g){
 f[0]=1;f[1]=1+2*g;f[2]=1-2*g;f[3]=1-g;f[4]=1+g;
 FILE*fp=fopen("work/op","rb");
 auto read=[&](auto*p,int n=1){if(fread(p,sizeof(*p),n,fp)!=size_t(n))abort();};
 int m; read(&m);B.resize(m);
 for(auto&u:B){read(&u.n);read(&u.d);u.s=(u.n+15)&~15;u.off=N;N+=u.s*u.n;}
 int i,l,k,M;
 while(fread(&i,4,1,fp)){
   read(&l);read(&k);read(&M);Mat o;o.l=l;o.k=k;
   o.a.resize(B[i].n+1);o.b.resize(M);o.c.resize(M);
   read(o.a.data(),B[i].n+1);read(o.b.data(),M);read(o.c.data(),M);
   if(M&&f[k<=4?k:k-4])B[i].ops.push_back(move(o));
 }
 fclose(fp);
 for(i=0;i<m;i++)order.push_back(i);
 sort(order.begin(),order.end(),[](int i,int j){return B[i].n>B[j].n;});
}
inline void product(const Mat&o,int n,int m,const double* __restrict__ w,int ws,double* __restrict__ y,int ys,double fac,int tri){
 for(int i=0;i<n;i++){
   int end=(tri?i+1:m);
   int a=o.a[i],b=o.a[i+1];
   if(a==b)continue;
   double* z=y+i*ys;
   int c=0;
   for(;c+64<=end;c+=64){
     __m512d s[8];
     for(auto&v:s)v=_mm512_setzero_pd();
     for(int r=a;r<b;r++){
       auto v=_mm512_set1_pd(o.c[r]);
       const double*p=w+o.b[r]*ws+c;
       for(int t=0;t<8;t++) s[t]=_mm512_fmadd_pd(v,_mm512_loadu_pd(p+8*t),s[t]);
     }
     for(int t=0;t<8;t++)_mm512_storeu_pd(z+c+t*8,_mm512_fmadd_pd(_mm512_set1_pd(fac),s[t],_mm512_loadu_pd(z+c+t*8)));
   }
   for(;c<end;c+=8){
     auto s=_mm512_setzero_pd();
     for(int r=a;r<b;r++)s=_mm512_fmadd_pd(_mm512_set1_pd(o.c[r]),_mm512_loadu_pd(w+o.b[r]*ws+c),s);
     _mm512_storeu_pd(z+c,_mm512_fmadd_pd(_mm512_set1_pd(fac),s,_mm512_loadu_pd(z+c)));
   }
 }
}
void op(const Vec&W,Vec&Y){
 #pragma omp parallel
 {
 Vec tmp(1152*1152),tr(1152*1152);
 #pragma omp for schedule(dynamic)
 for(int idx=0;idx<(int)order.size();idx++){
   int i=order[idx];
   auto&v=B[i];int n=v.n,s=v.s;
   double*y=Y.data()+v.off;const double*x=W.data()+v.off;
   fill(y,y+n*s,0.);
   for(auto&o:v.ops)if(o.k<=4)product(o,n,n,x,s,y,s,f[o.k],0);
   for(int r=0;r<n;r++)for(int t=0;t<=r;t++)y[r*s+t]+=y[t*s+r]-shift*x[r*s+t];
   for(auto&o:v.ops)if(o.k>4){
     auto&u=B[o.l]; int m=u.n;
     fill(tmp.begin(),tmp.begin()+n*u.s,0.);
     product(o,n,m,W.data()+u.off,u.s,tmp.data(),u.s,1.,0);
     for(int h=0;h<m;h+=32)for(int r=0;r<n;r++)for(int t=h;t<min(h+32,m);t++)tr[t*s+r]=tmp[r*u.s+t];
     product(o,n,n,tr.data(),s,y,s,-.5*f[o.k-4],1);
   }
   for(int r=0;r<n;r++){
     for(int t=0;t<r;t++)y[t*s+r]=y[r*s+t];
     for(int t=n;t<s;t++)y[r*s+t]=0;
   }
 }
 }
}
double dot(const Vec&x,const Vec&y){
 double z=0;
 #pragma omp parallel for reduction(+:z) schedule(dynamic)
 for(int i=0;i<(int)B.size();i++){
  auto&v=B[i];double s=0;
  for(size_t j=v.off;j<v.off+v.n*v.s;j++)s+=x[j]*y[j];
  z+=s*v.d;
 }
 return z;
}
void addI(Vec&x,double f=1){for(auto&v:B)for(int r=0;r<v.n;r++)x[v.off+r*(v.s+1)]+=f;}
void save(Vec&x,const char*fn){
 FILE*fp=fopen(fn,"wb");if(!fp)abort();
 for(auto&v:B)for(int i=0;i<v.n;i++)fwrite(x.data()+v.off+i*v.s,8,i+1,fp);
 fclose(fp);
}
int main(int argc,char**argv){
 setbuf(stdout,nullptr);
 double g=atof(argv[1]);shift=atof(argv[2])*36;int it=atoi(argv[3]);
 setup(g);Vec x(N),p(N),q(N),r(N);addI(r);p=r;
 double rr=dot(r,r),t0=omp_get_wtime();
 printf("g=%.10f target=%.12f N=%zu I^2=%.0f\n",g,shift/36,N,rr);
 for(int k=1;k<=it;k++){
   op(p,q);double pq=dot(p,q);
   if(!(pq>0)){printf("bad curvature at %d %.10f\n",k,(pq/dot(p,p)+shift)/36);return 2;}
   double al=rr/pq;
   #pragma omp parallel for
   for(size_t i=0;i<N;i++){x[i]+=al*p[i];r[i]-=al*q[i];}
   double nr=dot(r,r),beta=nr/rr;
   rr=nr;
   #pragma omp parallel for
   for(size_t i=0;i<N;i++)p[i]=r[i]+beta*p[i];
   if(k<=5||k%5==0||rr<1e-3||k==it)printf("%d rms=%.5g alpha=%.7g elapsed=%.3f\n",k,sqrt(rr),al,omp_get_wtime()-t0);
   if(k%20==0&&k>=40)save(x,argv[4]);
   if(rr<1.e-7)break;
 }
 save(x,argv[4]);op(x,q);addI(q,-1);
 printf("true residual %.6g\n",sqrt(dot(q,q)));
}
