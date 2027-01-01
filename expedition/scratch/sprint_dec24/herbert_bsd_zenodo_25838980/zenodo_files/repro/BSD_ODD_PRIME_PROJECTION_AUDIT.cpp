// ISO C++20 exact formal-series audit; no floating-point or external libraries.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
using I=std::int64_t;
constexpr int K=12;
bool prime(int n){if(n<2)return false; for(int j=2;j*j<=n;++j)if(n%j==0)return false; return true;}
int aE5(int p){int count=1;for(int x=0;x<p;++x)for(int y=0;y<p;++y)if((y*y-x*x*x+25*x)%p==0)++count;return p+1-count;}
void audit(int p,int a){
 std::array<I,K+1> tr{}, coeff{};
 tr[0]=2;tr[1]=a;
 for(int k=2;k<=K;++k)tr[k]=I(a)*tr[k-1]-I(p)*tr[k-2];
 assert(tr[2]==I(a)*a-2*p);
 // Product of (1-az+pz²) and (1+az+pz²).
 std::array<I,5> product{};
 std::array<I,3> minus{1,-a,p},plus{1,a,p};
 for(int i=0;i<=2;++i)for(int j=0;j<=2;++j)product[i+j]+=minus[i]*plus[j];
 assert(product[0]==1&&product[1]==0&&product[2]==-tr[2]&&product[3]==0&&product[4]==I(p)*p);
 // z*(d/dz)log[(1+az+pz²)/(1-az+pz²)]
 // = 2az(1-pz²)/(1+(2p-a²)z²+p²z⁴).
 for(int k=1;k<=K;++k)coeff[k]=(k%2)?2*tr[k]:0;
 for(int k=0;k<=K;++k){
  I residual=0;
  for(int j=0;j<=4&&j<=k;++j)residual+=product[j]*coeff[k-j];
  assert(residual==(k==1?2*a:k==3?-2*I(a)*p:0));
 }
}
int main(){
 int cases=0,ecases=0;
 for(int p=2;p<=97;++p)if(prime(p)){
  for(int a=-2*p;a<=2*p;++a)if(a*a<=4*p){audit(p,a);++cases;}
  if(p!=2&&p!=5){int a=aE5(p);assert(a*a<=4*p);audit(p,a);if(p%4==3)assert(a==0);++ecases;}
 }
 std::cout<<"All "<<cases<<" Hasse-admissible local pairs through p=97: exact odd-mode logarithmic-derivative identity through degree "<<K<<" PASS\n";
 std::cout<<"E5: "<<ecases<<" good-prime point-count checks, inert primes trace zero: PASS\n";
 std::cout<<"No numerical central limit or BSD equality inferred.\n";
}
