// Offline helper, not part of verification. Generate reverse integer Cholesky
// columns or serialize the exact lower triangle of a scaled Gram matrix.
#include <vector>
#include <cstring>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
using namespace std;
using I=__int128;
using Z=int64_t;
int main(int argc,char** argv){
 int n=atoi(argv[1]),ch=atoi(argv[2]);
 size_t m=n*(n+1)/2;
 vector<Z> t(m);
 if(fread(t.data(),8,m,stdin)!=m)return 1;
 vector<I> a(m);
 if(ch)for(size_t i=0;i<m;i++)a[i]=-(I(t[i])*(I(1)<<64));
 for(int j=n-1;j>=0;j--){
    Z*x=t.data()+j*(j+1)/2;
    if(ch){
      I* r=a.data()+j*(j+1)/2;
      I v=-r[j]-(I(1)<<66);if(v<1)return 2;
      Z w=sqrt((long double)v);
      while(I(w)*w>v)--w;
      while(I(w+1)*(w+1)<=v)++w;
      x[j]=w;
      for(int i=0;i<j;i++)x[i]=-r[i]/w;
    }
    for(int i=0;i<=j;i++){
       I*u=a.data()+i*(i+1)/2;
       Z v=x[i];
       if(v)for(int k=0;k<=i;k++)u[k]+=I(v)*x[k];
    }
 }
 if(ch)fwrite(t.data(),8,m,stdout);
 else {
   vector<char> out(14*m);
   for(size_t i=0;i<m;i++){
      I v=a[i]+(I(1)<<111);
      if(v<0 || (v>>112))return 3;
      memcpy(out.data()+14*i,&v,14);
   }
   fwrite(out.data(),14,m,stdout);
 }
}
