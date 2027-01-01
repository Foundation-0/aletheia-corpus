// C3 orbit walker following Moosbauer & Poole, arXiv:2502.04514.
// 25-bit matrices are row major, third factor in the trace-pairing convention.
#include <bits/stdc++.h>
#include <cassert>
#include <immintrin.h>
using namespace std;
using U=uint64_t;
static U state;
static inline U rand64(){U z=(state+=0x9e3779b97f4a7c15ULL);z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
static inline int randn(int n){return ((U)(uint32_t)rand64()*n)>>32;}
constexpr int N=256;
using T=array<unsigned,3>;
unsigned tr(unsigned z){unsigned y=0;for(int i=0;i<25;i++)if((z>>i)&1)y|=1u<<(5*(i%5)+i/5);return y;}
inline int inc(int x){return x%3==2?x-2:x+1;}
inline int dec(int x){return x%3==0?x+2:x-1;}
inline unsigned e(int i,int j){return 1u<<(5*i+j);}
struct Pair{uint8_t i,j;};
struct Cyc{
 alignas(64) unsigned x[N];
 int r,n;vector<unsigned> diag;
 uint8_t cnt[N],nei[N][N],idx[N][N];
 uint16_t id[N][N];
 Pair p[N*N];
 inline void join(int i,int j){
   if(i/3==j/3)return;
   id[i][j]=id[j][i]=n;p[n++]={uint8_t(i),uint8_t(j)};
   idx[i][j]=cnt[i];nei[i][cnt[i]++]=j;
   idx[j][i]=cnt[j];nei[j][cnt[j]++]=i;
 }
 inline void change(int i,unsigned v){
   while(cnt[i]){
     int j=nei[i][--cnt[i]];
     int z=idx[j][i],k=nei[j][--cnt[j]];
     nei[j][z]=k;idx[j][k]=z;
     Pair t=p[--n];p[id[i][j]]=t;id[t.i][t.j]=id[t.j][t.i]=id[i][j];
   }
#if defined(__AVX512F__)
   __m512i u=_mm512_set1_epi32(v);
   for(int a=0;a<r;a+=64){
      U m=0;
      for(int k=0;k<4;k++)m|=U(_mm512_cmpeq_epi32_mask(u,_mm512_load_si512((const void*)(x+a+k*16))))<<(16*k);
      while(m){join(i,a+__builtin_ctzll(m));m&=m-1;}
   }
#else
   for(int j=0;j<r;j++)if(x[j]==v)join(i,j);
#endif
   x[i]=v;
 }
 void init(){
    n=0;memset(cnt,0,sizeof cnt);
    fill(x+r,x+N,0);
    for(int i=0;i<r;i++){assert(x[i]);for(int j=0;j<i;j++)if(x[i]==x[j])join(i,j);}
 }
 void start(const string& partition){
    diag.clear();
    for(int k=0;k<5;k++){
       int t=partition[k]-'0';
       if((int)diag.size()<=t)diag.resize(t+1,0);
       diag[t]|=e(k,k);
    }
    set<T> S;
    auto add=[&](T a){
       if(a< T{a[1],a[2],a[0]} &&a< T{a[2],a[0],a[1]})S.insert(a);
    };
    for(int i=0;i<5;i++)for(int j=0;j<5;j++)for(int k=0;k<5;k++){
      add({e(i,j),e(j,k),e(k,i)});
      if(partition[i]==partition[j]&&partition[j]==partition[k])add({e(i,i),e(j,j),e(k,k)});
    }
    r=0;
    for(T a:S)for(auto d:a){assert(r<N);x[r++]=d;}
    init();
 }
 bool flip(U seed,long step){
    auto [i,j]=p[randn(n)];if(rand64()&1)swap(i,j);
    int u=inc(i),v=dec(j);
    unsigned a=x[u]^x[inc(j)],b=x[v]^x[dec(i)];
    if(a&&b){change(u,a);change(v,b);return false;}
    if(rank()<=96){
      check();
      string out="chains/"+to_string(seed)+"_s"+to_string(step)+"_before";
      auto a=terms();
      ofstream g(out+".in");assert(g);g<<a.size()<<" 25 25 25\n";for(auto t:a)g<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";
      ofstream h(out+".pair");h<<int(i)<<" "<<int(j)<<"\n";
    }
    x[u]=a;x[v]=b;
    int R=0;
    for(int t=0;t<r;t+=3)if(x[t]&&x[t+1]&&x[t+2]){
      for(int k=0;k<3;k++)x[R++]=x[t+k];
    }
    r=R;init();return true;
 }
 void plus(){
   assert(r+3<=N);
   int i,j;
   do{i=randn(r);j=randn(r);}
   while(i/3==j/3||x[i]==x[j]||x[inc(i)]==x[inc(j)]||x[dec(i)]==x[dec(j)]);
   x[r++]=x[j];
   x[r++]=x[inc(i)]^x[inc(j)];
   x[r++]=x[dec(i)];
   x[i]^=x[j];
   x[dec(j)]^=x[dec(i)];
   init();
 }
 int rank(){return r+diag.size();}
 vector<T> terms()const{
   vector<T> a;
   for(auto d:diag)a.push_back({d,d,d});
   for(int i=0;i<r;i++)a.push_back({x[i],x[inc(i)],tr(x[dec(i)])});
   return a;
 }
 void check()const{
   vector<T> a=terms();
   int err=0;
   for(int i=0;i<25;i++)for(int j=0;j<25;j++)for(int k=0;k<25;k++){
     int z=0;for(auto t:a)z+=((t[0]>>i)&(t[1]>>j)&(t[2]>>k)&1);
     err+=z%2!=(i%5==j/5&&k==i/5*5+j%5);
   }
   assert(err==0);
 }
 void dump(const string& out,const string& partition,U seed,long step,int M,long plus,long red)const{
   check();
   auto a=terms();
   ofstream f(out+".json");assert(f);
   f<<"{\"shape\":[5,5,5],\"rank\":"<<a.size()<<",\"field\":\"F2\",\"partition\":\""<<partition<<"\",\"seed\":"<<seed<<",\"step\":"<<step<<",\"M\":"<<M<<",\"plus\":"<<plus<<",\"reductions\":"<<red<<",\"errors\":0,\"equations\":15625,\"terms_bitmasks\":[";
   for(int i=0;i<(int)a.size();i++)f<<(i?",[":"[")<<a[i][0]<<","<<a[i][1]<<","<<a[i][2]<<"]";
   f<<"]}\n";assert(f);
   ofstream g(out+".in");g<<a.size()<<" 25 25 25\n";for(auto t:a)g<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";
 }
} g;
int main(int argc,char**argv){
 assert(argc==7);
 string partition=argv[1];U seed=state=stoull(argv[2]);long L=stol(argv[3]);int M=stoi(argv[4]),target=stoi(argv[5]);string prefix=argv[6];
 assert(partition.size()==5);
 g.start(partition);g.check();
 int best=g.rank(); long step=0,plus=0,red=0,last=0,next=M;
 cout<<"seed="<<seed<<" partition="<<partition<<" M="<<M<<" initial="<<best<<endl;
 while(step-last<L&&best>target){
   step++;
   if(g.n&&g.flip(seed,step)){
      ++red;next=step+M;
      if(g.rank()<best){
        best=g.rank();last=step;
        cout<<"seed="<<seed<<" step="<<step<<" best="<<best<<" plus="<<plus<<" red="<<red<<endl;
        if(best<=96)g.dump(prefix+"_r"+to_string(best),partition,seed,step,M,plus,red);
      }
   }
   if(step>=next||!g.n){if(g.r>=186)break;g.plus();plus++;next=step+M;}
 }
 g.check();
 cout<<"seed="<<seed<<" partition="<<partition<<" M="<<M<<" total="<<step<<" best="<<best<<" plus="<<plus<<" red="<<red<<endl;
}
