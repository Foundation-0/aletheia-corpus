#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
using I=uint32_t;using U=uint64_t;
constexpr int n=21,N=396120,W=(N+63)/64;
using row=array<int,n>;
using pt=array<uint16_t,n>;
using reduced=array<int8_t,32>;
struct Filter{
 U by[3][128][W]{};
 U h[n][W]{};
 I pairs[n]{};
 I cnt[1<<n]{};
 reduced H[N]{};
 int dot(int k,__m256i b)const{
  auto a=_mm256_loadu_si256((const __m256i*)H[k].data());
  auto w=_mm256_dpbusd_epi32(_mm256_setzero_si256(),b,a);
  auto v=_mm_add_epi32(_mm256_castsi256_si128(w),_mm256_extracti128_si256(w,1));
  v=_mm_add_epi32(v,_mm_srli_si128(v,8));
  return _mm_cvtsi128_si32(_mm_add_epi32(v,_mm_srli_si128(v,4)));
 }
 void init(){
  ifstream f("E7");
  for(int j=0;j<n;j++)pairs[j]=(1<<((j+7)%21))|(1<<((j+14)%21));
  for(int k=0;k<N;k++){
   row a{},b{};for(int i=0;i<n;i++){f>>a[i];assert(f&&abs(a[i])<=24);H[k][i]=a[i];b[i]=2*a[i];}
   for(int j:{0,7,14})for(auto [p,q]:array<pair<int,int>,6>{{{0,2},{1,3},{2,3},{3,4},{4,5},{5,6}}}){
    b[j+p]-=a[j+q];b[j+q]-=a[j+p];
   }
   I m=0;
   for(int i=0;i<n;i++){
    if(b[i]>0)m|=1<<i;
    int c=a[(i+7)%21]+a[(i+14)%21];assert(c>=0&&c%2==0);
    if(c>2)h[i][k/64]|=U(1)<<(k%64);
   }
   ++cnt[m];
   for(int j=0;j<3;j++)for(int i=0;i<128;i++)if(!(m&(i<<(7*j))))by[j][i][k/64]|=U(1)<<(k%64);
  }
  for(int i=0;i<n;i++)for(I k=0;k<(1<<n);k++)if((k>>i)&1)cnt[k]+=cnt[k^(1<<i)];
 }
 bool candidate(const pt&x)const{
  I S=0,hi=0;
  alignas(32) uint8_t b[32]{};
  for(int i=0;i<n;i++){assert(x[i]<256);S|=(x[i]!=0)<<i;hi|=(x[i]>1)<<i;b[i]=x[i];}
  auto X=_mm256_load_si256((const __m256i*)b);
  I keys[n];int len=0;
  I top=(1<<n)-1;
  for(int j=0;j<n;j++)if((S&pairs[j])==pairs[j]){
   I U0=top^((S&~pairs[j])|hi);I q=cnt[U0];
   if(!q)return false;keys[len++]=q*32+j;
  }
  assert(len>0);sort(keys,keys+len);
  for(int t=0;t<len;t++){
   int j=keys[t]&31;I mask=(S&~pairs[j])|hi;
   auto v0=by[0][mask&127];auto v1=by[1][(mask>>7)&127];auto v2=by[2][(mask>>14)&127];auto w=h[j];
   bool yes=false;
   for(int l=0;l<W;l++){
    U q=v0[l]&v1[l]&v2[l]&w[l];
    for(;q;q&=q-1){
      int k=l*64+__builtin_ctzll(q);int a=dot(k,X);
      assert(a>=0&&a%2==0);
      if(!a)return false;
      if(a<H[k][(j+7)%21]+H[k][(j+14)%21]){yes=true;break;}
    }
    if(yes)break;
   }
   if(!yes)return false;
  }
  return true;
 }
};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 auto f=make_unique<Filter>();f->init();
 pt x;long long total=0,remain=0;
 while(cin.read((char*)&x,sizeof x)){
  total++;
  if(f->candidate(x)){remain++;cout.write((char*)x.data(),sizeof(x));}
  if(total%500000==0)cerr<<total<<" kept "<<remain<<endl;
 }
 cerr<<"in "<<total<<" remain "<<remain<<endl;
}
