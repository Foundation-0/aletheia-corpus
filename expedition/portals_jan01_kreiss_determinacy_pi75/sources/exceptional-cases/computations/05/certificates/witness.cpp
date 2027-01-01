#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
constexpr int n=21,batch=8;
using row=array<int,n>;
using pt=array<uint16_t,n>;
using small=array<uint8_t,n>;
template<typename T> int mask(const T&x){int s=0;for(int j=0;j<n;j++)s|=int(x[j]>0)<<j;return s;}
template<typename T> int dp(const T&x,const row&y){return inner_product(x.begin(),x.end(),y.begin(),0);}
struct alignas(64) Block{__m512i w[6];};
using Q=array<uint32_t,6>;
template<typename T> Q pack(const T&x){
 Q q{};
 for(int i=0;i<n;i++){assert(x[i]<256);q[i/4]|=uint32_t(x[i])<<(8*(i%4));}
 return q;
}
bool feasible(const pt&v,const vector<Block>&W){
 Q q=pack(v);
 for(const Block&b:W){
   __m512i d=_mm512_setzero_si512();
   #pragma GCC unroll 6
   for(int j=0;j<6;j++)d=_mm512_dpbusd_epi32(d,_mm512_set1_epi32(q[j]),b.w[j]);
   if(_mm512_cmplt_epi32_mask(d,_mm512_setzero_si512()))return false;
 }
 return true;
}
int main(int argc,char**argv){
 ifstream f("E7");
 vector<row> H;
 vector<vector<small>> I(1<<21);
 row a;
 while(f>>a[0]){for(int i=1;i<n;i++)f>>a[i];assert(f);H.push_back(a);}
 assert(H.size()==396120);
 int N=(H.size()+15)/16;vector<Block>W(N);
 for(int k=0;k<int(H.size());k++)for(int i=0;i<n;i++){
    assert(abs(H[k][i])<=24);
    reinterpret_cast<signed char*>(&W[k/16].w[i/4])[4*(k%16)+i%4]=H[k][i];
 }
 f.close();f.open(argv[1]);int nr=0;
 while(f>>a[0]){
   for(int i=1;i<n;i++)f>>a[i];assert(f);
   int c=0;for(int i:{0,7,14})c+=a[i+1]+a[i+4]+a[i+6];
   assert(c%2==0);for(int x:a)assert(x>=0&&x<256);
   assert(accumulate(a.begin(),a.end(),0)>0);
   array<int,3>p{0,1,2};do{
     small sm;for(int i=0;i<n;i++)sm[i]=a[7*p[i/7]+i%7];
     I[mask(sm)].push_back(sm);nr++;
   }while(next_permutation(p.begin(),p.end()));
 }
 assert(nr>0);cerr<<"candidates "<<nr<<endl;
 vector<pt> A;pt x{};while(cin.read((char*)&x,sizeof x))A.push_back(x);
 auto sum=[](const pt&x){return accumulate(x.begin(),x.end(),0);};
 sort(A.begin(),A.end(),[&](const pt&a,const pt&b){return sum(a)>sum(b);});
 long long tests=0,feas=0,full=0;int lose=0,keep=0,bdr=0;
 array<vector<pair<int,int>>,batch> neigh;
 for(int st=0;st<int(A.size());st+=batch){
  if(st%10000==0)cerr<<"at "<<st<<" bdr "<<bdr<<" lose "<<lose<<" keep "<<keep<<" full "<<full<<endl;
  int nb=min(batch,int(A.size())-st);
  Q q[batch]{};bool boundary[batch]{};
  for(int i=0;i<nb;i++){q[i]=pack(A[st+i]);neigh[i].clear();}
  for(int k=0;k<N;k++){
    __m512i d[batch]{};
    #pragma GCC unroll 6
    for(int j=0;j<6;j++){
     auto b=W[k].w[j];
     #pragma GCC unroll 8
     for(int i=0;i<batch;i++)d[i]=_mm512_dpbusd_epi32(d[i],_mm512_set1_epi32(q[i][j]),b);
    }
    #pragma GCC unroll 8
    for(int i=0;i<batch;i++){
     auto flag=_mm512_cmplt_epi32_mask(d[i],_mm512_set1_epi32(9));
     if(flag&&!boundary[i]&&i<nb){
      alignas(64) int v[16];_mm512_store_si512(v,d[i]);
      for(unsigned t=flag;t;t&=t-1){
       int j=__builtin_ctz(t);if(16*k+j>=int(H.size()))break;
       assert(v[j]>=0&&v[j]%2==0);
       if(v[j]==0){boundary[i]=true;break;}
       neigh[i].push_back({v[j],16*k+j});
      }
     }
    }
  }
  for(int k=0;k<nb;k++){
   const auto emit=[&](const small& y) {
    small v{};for(int i=0;i<n;i++)v[i]=A[st+k][i];
    cout.write((const char*)v.data(),n);
    cout.write((const char*)y.data(),n);
    assert(cout);
   };
   if(boundary[k]){bdr++;emit(small{});continue;}
   const auto&x=A[st+k];int S=mask(x);auto&near=neigh[k];
   sort(near.begin(),near.end());bool done=false;
   for(int j=S;j&&!done;j=(j-1)&S){
    for(auto &y:I[j]){
       tests++;
       bool ok=true;for(int i=0;i<n;i++)if(y[i]>x[i]){ok=false;break;}
       if(!ok)continue;
       feas++;
       for(auto [h,i]:near)if(dp(y,H[i])>h){ok=false;break;}
       if(!ok)continue;
       full++;pt z{};
       for(int i=0;i<n;i++)z[i]=x[i]-y[i];
       if(sum(z)&&feasible(z,W)){emit(y);done=true;break;}
    }
   }
   if(done)lose++;else{
     keep++;small y{};
     if(x[4]==3 && x[6]==1){y[4]=y[11]=y[14]=1;}
     else if(x[1]==15){y[1]=3;y[4]=1;y[7]=y[14]=2;y[11]=y[18]=1;}
     else if(x[1]==3 && x[4]==3){y[1]=y[4]=y[10]=1;y[14]=2;}
     else {assert(x[1]==3 && x[6]==3 && x[7]==2 && x[10]==1 && x[14]==2 && x[17]==1 && sum(x)==12);y.fill(255);emit(y);continue;}
     pt yy{},zz{};for(int i=0;i<n;i++){assert(x[i]>=y[i]);yy[i]=y[i];zz[i]=x[i]-y[i];}
     assert(sum(yy)&&sum(zz)&&feasible(yy,W)&&feasible(zz,W));emit(y);
   }
  }
 }
 cerr<<"final total "<<A.size()<<" bdr "<<bdr<<" lose "<<lose<<" keep "<<keep<<" tests "<<tests<<" reduced "<<feas<<" full "<<full<<endl;
}
