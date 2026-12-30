// Reverse integer square-root factorization. The verifier trusts no part of this helper.
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
using namespace std;
using I=__int128;
using Z=int64_t;
int main(int argc,char** argv){
 if(argc!=2)return 1;
 int n=atoi(argv[1]);
 size_t m=n*(n+1)/2;
 vector<Z> t(m);
 if(fread(t.data(),8,m,stdin)!=m)return 1;
 vector<I> a(m);
 for(size_t i=0;i<m;i++)a[i]=-(I(t[i])*(I(1)<<40));
 for(int j=n-1;j>=0;j--){
    Z*x=t.data()+j*(j+1)/2;
    I* r=a.data()+j*(j+1)/2;
    I v=-r[j]-(I(1)<<52);
    if(v<1){fprintf(stderr,"nonpositive pivot %d\n",j);return 2;}
    Z w=0;
    for(int b=40;b>=0;--b){
        Z y=w+(Z(1)<<b);
        if(I(y)*y<=v)w=y;
    }
    x[j]=w;
    for(int i=0;i<j;i++)x[i]=-r[i]/w;
    for(int i=0;i<=j;i++){
       I*u=a.data()+i*(i+1)/2;
       Z t0=x[i];
       if(t0)for(int k=0;k<=i;k++)u[k]+=I(t0)*x[k];
    }
 }
 return fwrite(t.data(),8,m,stdout)!=m;
}
