// All masks are unsigned row-major, with (i,k) on the output mode.
#include <bits/stdc++.h>
#include <cassert>
#include <immintrin.h>
using namespace std;
constexpr int N=112;  // accommodates up to 112 terms
using Mask=uint32_t;
using U=uint64_t;
using Set=__uint128_t;
inline Set bit(int i){return Set(1)<<i;}
inline int first(Set x){return U(x)?__builtin_ctzll(U(x)):64+__builtin_ctzll(U(x>>64));}
#define EACH(i,x) for(Set h##i=(x),i;h##i&&((i=first(h##i)),true);h##i&=h##i-1)
static U state;
static inline U rand64(){U z=(state+=0x9e3779b97f4a7c15ULL);z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
static inline int randn(int n){return ((U)(uint32_t)rand64()*n)>>32;}
struct alignas(64) Scheme{
 int r;
 alignas(64) Mask x[3][N];
 void read(string file){
   ifstream f(file);int m,n,p;f>>r>>m>>n>>p;
   assert(r<N&&m==25&&n==25&&p==25);
   for(int i=0;i<r;i++)for(int t=0;t<3;t++){
     f>>x[t][i]; assert(f&&x[t][i]&&!(x[t][i]>>25));
   }
 }
 void check() const{
    int err=0;
    for(int i=0;i<25;i++)for(int j=0;j<25;j++)for(int k=0;k<25;k++){
       int z=0;
       for(int a=0;a<r;a++)z+=((x[0][a]>>i)&(x[1][a]>>j)&(x[2][a]>>k)&1);
       err+=(z%2!=(i%5==j/5&&k==i/5*5+j%5));
    }
    assert(err==0);
 }
 void dump(string file,string source,U seed,long step,int split,int maxplus,int lifetime,long restart,int mode)const{
    check();
    ofstream f(file);assert(f);
    f<<"{\"shape\":[5,5,5],\"rank\":"<<r<<",\"field\":\"F2\",\"source\":\""<<source<<"\",\"seed\":"<<seed<<",\"step\":"<<step<<",\"split\":"<<split<<",\"maxplus\":"<<maxplus<<",\"lifetime\":"<<lifetime<<",\"restart\":"<<restart<<",\"mode\":"<<mode<<",\"errors\":0,\"equations\":15625,\"terms_bitmasks\":[";
    for(int i=0;i<r;i++)f<<(i?",[":"[")<<x[0][i]<<","<<x[1][i]<<","<<x[2][i]<<"]";
    f<<"]}\n";assert(f);
 }
};
struct Pair{uint8_t i,j,t,pad;};
struct Graph{
 Scheme s;
 Set near[3][N]; // neighbors equal in this mode
 Pair edges[3*N*N/2];
 uint16_t pos[3][N][N];
 int count;
 int a,b; // reducible pair
 inline void add(int t,int i,int j){
    near[t][i]|=bit(j);near[t][j]|=bit(i);
    pos[t][i][j]=pos[t][j][i]=count;
    edges[count++]={(uint8_t)i,(uint8_t)j,(uint8_t)t,0};
 }
 inline void remove(int t,int i,int j){
    near[t][j]^=bit(i);
    int z=pos[t][i][j];Pair e=edges[--count];
    edges[z]=e;pos[e.t][e.i][e.j]=pos[e.t][e.j][e.i]=z;
 }
 inline Set match(int t,Mask val) const {
    const Mask *p=s.x[t];
#if defined(__AVX512F__)
    __m512i v=_mm512_set1_epi32(val);
    auto chunk=[&](int k){return U(_mm512_cmpeq_epi32_mask(v,_mm512_load_si512((const void*)(p+16*k))));};
    U low=chunk(0)|(chunk(1)<<16)|(chunk(2)<<32)|(chunk(3)<<48);
    U high=chunk(4)|(chunk(5)<<16)|(chunk(6)<<32);
    return low|(Set(high)<<64);
#else
    Set m=0;for(int i=0;i<s.r;i++)if(p[i]==val)m|=bit(i);return m;
#endif
 }
 inline void change(int t,int i,Mask v){
    Set m=match(t,v);
    s.x[t][i]=v;
    EACH(j,near[t][i])remove(t,i,j);
    near[t][i]=0;
    if(m){
      EACH(j,m)add(t,i,j);
      Set d=m&(near[(t+1)%3][i]|near[(t+2)%3][i]);
      if(d){a=i;b=first(d);}
    }
 }
 void init(){
    count=0;a=-1;
    for(int t=0;t<3;t++){
      fill(s.x[t]+s.r,s.x[t]+N,0);
      memset(near[t],0,sizeof near[t]);
      for(int i=0;i<s.r;i++){
        Set m=match(t,s.x[t][i])&(bit(i)-1);
        EACH(j,m)add(t,i,j);
      }
    }
    for(int i=0;i<s.r;i++){
      auto x=near[0][i],y=near[1][i],z=near[2][i];
      Set m=(x&y)|(z&(x|y));if(m){a=i;b=first(m);break;}
    }
 }
 void reduce(){
   if(a<b)swap(a,b);
   int t=0;while(t<3&&s.x[t][a]==s.x[t][b])t++;
   if(t<3)s.x[t][b]^=s.x[t][a];
   --s.r;for(int u=0;u<3;u++)s.x[u][a]=s.x[u][s.r];
   if(t==3){--s.r;for(int u=0;u<3;u++)s.x[u][b]=s.x[u][s.r];}
   init();
 }
 inline void flip(int i,int j,int t){
    int u=(t+1)%3,v=(t+2)%3;
    change(u,i,s.x[u][i]^s.x[u][j]);
    change(v,j,s.x[v][j]^s.x[v][i]);
 }
 void plus(int mode){
   int i,j,t;
   for(int k=0;;k++){
     i=randn(s.r);j=randn(s.r);t=randn(3);
     if(i==j||s.x[0][i]==s.x[0][j]||s.x[1][i]==s.x[1][j]||s.x[2][i]==s.x[2][j])continue;
     if((mode&1)&&k<80&&!match(t,s.x[t][i]^s.x[t][j]))continue;
     break;
   }
   int h=s.r++;
   for(int u=0;u<3;u++)s.x[u][h]=s.x[u][i];
   s.x[t][h]=s.x[t][j];s.x[t][i]^=s.x[t][j];
   if(rand64()&1)swap(h,j);
   int u=(t+1)%3,v=(t+2)%3;
   s.x[u][h]^=s.x[u][j];
   s.x[v][j]^=s.x[v][h];
   init();
 }
} g;
int main(int argc,char**argv){
 assert(argc==10);
 string source=argv[1]; U seed=state=stoull(argv[2]);long steps=stol(argv[3]);
 int split=stoi(argv[4]),maxplus=stoi(argv[5]),lifetime=stoi(argv[6]);
 long restart=stol(argv[7]);int mode=stoi(argv[8]);string prefix=argv[9];
 Scheme start{};start.read(source);start.check();
 Scheme &s=g.s;s=start;g.init();
 int best=s.r,base=s.r;long plus=0,flips=0,restores=0,restarts=0,red=0,age=0;
 long visits[N]={},reductions[N]={};
 Scheme save{};
 for(long step=1;step<=steps;step++){
    if(restart&&step%restart==0&&best>=93){s=start;g.init();base=s.r;restarts++;}
    visits[s.r]++;
    if(maxplus&&s.r<base+maxplus&&(randn(split)==0||g.count==0)){
       if(s.r==base){save=s;age=0;}g.plus(mode);plus++;
    }else if(s.r>base&&(++age>=lifetime||g.count==0)){s=save;g.init();restores++;continue;}
    else if(g.count==0){s=start;g.init();base=s.r;restarts++;continue;}
    else{
       Pair e=g.edges[randn(g.count)];
       if(rand64()&1)swap(e.i,e.j);
       g.flip(e.i,e.j,e.t);flips++;
    }
    while(g.a>=0){
      reductions[s.r]++;red++;
      g.reduce();base=min(s.r,base);
      if(s.r<best){
        best=s.r;
        cout<<"drop "<<source<<" "<<seed<<" "<<step<<" R="<<best<<endl;
        s.dump(prefix+"_r"+to_string(best)+".json",source,seed,step,split,maxplus,lifetime,restart,mode);
        if(best<=92)steps=step;
      }
    }
 }
 s.check();
 cout<<source<<" seed="<<seed<<" steps="<<steps<<" initial="<<start.r<<" best="<<best<<" flips="<<flips<<" plus="<<plus<<" restorations="<<restores<<" restarts="<<restarts<<" reductions="<<red;
 for(int i=0;i<N;i++)if(visits[i]||reductions[i])cout<<" visits"<<i<<"="<<visits[i]<<" reductionsFrom"<<i<<"="<<reductions[i];cout<<endl;
}
