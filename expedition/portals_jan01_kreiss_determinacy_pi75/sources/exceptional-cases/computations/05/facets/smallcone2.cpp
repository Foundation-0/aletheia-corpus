#include <algorithm>
#include <vector>
#include <array>
#include <cstdint>
#include <cassert>
#include <unordered_set>
using namespace std;
using I=int64_t;using U=uint64_t;
constexpr int N=21,L=48;
constexpr I LIMIT=10000000;
struct Solver{
 const I* y;int n;I* out;int capacity,used,work;
 unordered_set<U> seen;vector<array<int16_t,L>> minima;
 int position[L];I S[L][N];
 I h[L][N],a[L];
 bool tri(U mask){
  if(!seen.insert(mask).second)return true;
  int m=0;
  for(U t=mask;t;t&=t-1){
    int k=__builtin_ctzll(t);
    for(int j=0;j<N;j++)h[m][j]=S[k][j];
    position[m++]=k;
  }
  assert(m>0 && position[m-1]==n-1);
  int k=0;I det=1;
  for(;k<m;k++){
    if(k>=N)break;
    // integer column elimination by Euclidean division
    int w=k;
    for(int j=k;j<N;j++)if(h[k][j] && (!h[k][w]||abs(h[k][j])<abs(h[k][w])))w=j;
    if(h[k][w]==0)break;
    if(w!=k)for(int i=k;i<m;i++)swap(h[i][k],h[i][w]);
    for(int j=k+1;j<N;j++)while(h[k][j]){
       I q=h[k][j]/h[k][k];
       for(int i=k;i<m;i++){
         I t=h[i][j]-q*h[i][k];if(abs(t)>LIMIT)return false;
         h[i][j]=t;
       }
       if(h[k][j])for(int i=k;i<m;i++)swap(h[i][k],h[i][j]);
    }
    if(h[k][k]<0)for(int i=k;i<m;i++)h[i][k]=-h[i][k];
    for(int j=0;j<k;j++)if(abs(h[k][j])>=h[k][k]){
      I q=h[k][j]/h[k][k];
      for(int i=k;i<m;i++){
         I t=h[i][j]-q*h[i][k];if(abs(t)>LIMIT)return false;
         h[i][j]=t;
      }
    }
    det*=h[k][k];if(det>4000)return false;
  }
  if(k==m){
   if(h[m-1][m-1]==1)return true;
   work+=det;if(work>20000)return false;
   // enumerate D*t in the half-open fundamental parallelepiped
   minima.clear(); return emit(m-1,m,det);
  }
  if(k==m-1)return false;
  // the first dependent row gives a signed circuit
  a[k]=det;
  U plus=U(1)<<position[k],minus=0;
  for(int j=k-1;j>=0;j--){
    I v=0;
    for(int i=j+1;i<=k;i++)v+=a[i]*h[i][j];
    assert(v%h[j][j]==0);v=-v/h[j][j];
    if(abs(v)>10000000000LL)return false;
    a[j]=v;
    if(v>0)plus|=U(1)<<position[j];
    if(v<0)minus|=U(1)<<position[j];
  }
  assert(plus&&minus);
  U side=__builtin_popcountll(plus)<__builtin_popcountll(minus)?plus:minus;
  for(U t=side;t;t&=t-1){
    if((work+=4)>20000)return false;
    if(!tri(mask^(t&-t)))return false;
  }
  return true;
 }
 bool emit(int j,int m,I d){
  if(j<0){
    bool zero=true;for(int i=0;i<m;i++)if(a[i]){zero=false;break;}
   if(zero)return true;
   for(auto &v:minima){
     int i=0;while(i<m&&v[i]<=a[i])i++;
     if(i==m)return true;
   }
   minima.emplace_back();auto &t=minima.back();for(int i=0;i<m;i++)t[i]=a[i];
   if(a[m-1]==0)return true;
   if(used>=capacity)return false;
    I* w=out+used*N;
    for(int t=0;t<N;t++){
      I v=0;for(int i=0;i<m;i++)v+=a[i]*y[N*position[i]+t];
      assert(v%d==0);w[t]=v/d;
    }
    ++used;
    return true;
  }
  I v=0;for(int i=j+1;i<m;i++)v+=a[i]*h[i][j];
  I r=(((-v)%d)+d)%d;
  assert(r%h[j][j]==0);
  for(I w=r/h[j][j];w<d;w+=d/h[j][j]){

    a[j]=w;
    if(!emit(j-1,m,d))return false;
  }
  return true;
 }
 int run(){
  if(n>L||n<2)return -1;
  for(int i=0;i<n;i++){
    for(int j=0;j<N;j++){S[i][j]=y[N*i+j];if(S[i][j]<0||S[i][j]>10000)return -1;}
    I v=0;for(int k:{0,7,14})v+=S[i][k+1]+S[i][k+4]+S[i][k+6];
    assert(v%2==0);S[i][1]=v/2;
  }
  return tri((U(1)<<n)-1)?used:-1;
 }
};
extern "C" int candidates(const I*y,int n,I*out,int capacity){
 Solver s;s.y=y;s.n=n;s.out=out;s.capacity=capacity;s.used=s.work=0;
 return s.run();
}
