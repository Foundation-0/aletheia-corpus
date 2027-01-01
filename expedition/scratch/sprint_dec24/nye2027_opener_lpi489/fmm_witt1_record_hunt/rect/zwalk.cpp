#include <bits/stdc++.h>
#include <cassert>
#include <immintrin.h>
using namespace std;
using V=__m256i;
using U=unsigned;
using B=unsigned char;
static U rng;
inline U rd(){rng^=rng<<13;rng^=rng>>17;rng^=rng<<5;return rng;}
inline int pick(int n){return (uint64_t(rd())*n)>>32;}
static int D[3],m,n,p,K;
inline V add(V a,V b,int sign){return sign==1?_mm256_add_epi8(a,b):_mm256_sub_epi8(a,b);}
inline int eq(V a,V b){
 if(_mm256_movemask_epi8(_mm256_cmpeq_epi8(a,b))==-1)return 1;
 if(_mm256_movemask_epi8(_mm256_cmpeq_epi8(a,_mm256_sub_epi8(_mm256_setzero_si256(),b)))==-1)return -1;
 return 0;
}
inline U parity(V a){return _mm256_movemask_epi8(_mm256_slli_epi16(a,7));}
inline bool valid(V a){return _mm256_movemask_epi8(_mm256_cmpgt_epi8(_mm256_abs_epi8(a),_mm256_set1_epi8(K)))==0 && parity(a);}
inline int cost(V a){V sq=_mm256_maddubs_epi16(_mm256_abs_epi8(a),_mm256_abs_epi8(a));V z=_mm256_sad_epu8(sq,_mm256_setzero_si256());auto zz=_mm_add_epi32(_mm256_extracti128_si256(z,1),_mm256_castsi256_si128(z));return _mm_extract_epi32(zz,0)+_mm_extract_epi32(zz,2);}
struct Edge{B i,j,t;signed char sign;};
struct State{
 V x[3][80];int r,h;Edge e[1024];int di,dj,dt,ds;
 void addterm(int t,int i,int j,int s){
  assert(h<1024);e[h++]={B(i),B(j),B(t),(signed char)s};
  int b=(t+1)%3,c=(t+2)%3;
  if(int q=eq(x[b][i],x[b][j]))di=i,dj=j,dt=c,ds=s*q;
  if(int q=eq(x[c][i],x[c][j]))di=i,dj=j,dt=b,ds=s*q;
 }
 void build(){
  di=-1;h=0;
  for(int t=0;t<3;t++)for(int i=0;i<r;i++)for(int j=0;j<i;j++)if(int s=eq(x[t][i],x[t][j]))addterm(t,i,j,s);
 }
 void replace(int i,int t,V v){
  for(int u=h-1;u>=0;u--)if(e[u].t==t&&(e[u].i==i||e[u].j==i))e[u]=e[--h];
  x[t][i]=v;
  for(int j=0;j<r;j++)if(j!=i)if(int s=eq(v,x[t][j]))addterm(t,i,j,s);
 }
 bool flip(int i,int j,int t,int s,int bias){
  int b=(t+1)%3,c=(t+2)%3;
  int q=rd()&1?1:-1;
  V a=add(x[b][i],x[b][j],q),d=add(x[c][j],x[c][i],-s*q);
  bool ok=valid(a)&&valid(d);
  if(!ok||pick(100)<bias){
   V f=add(x[b][i],x[b][j],-q),g=add(x[c][j],x[c][i],s*q);
   if(valid(f)&&valid(g)&&(!ok||cost(f)+cost(g)<cost(a)+cost(d)))a=f,d=g;
   else if(!ok)return false;
  }
  replace(i,b,a);replace(j,c,d);return true;
 }
 bool plus(){
  for(int k=0;k<120;k++){
   int i=pick(r),j=pick(r),t=pick(3),b=(t+1)%3,c=(t+2)%3;
   if(i==j||parity(x[t][i])==parity(x[t][j])||parity(x[b][i])==parity(x[b][j])||parity(x[c][i])==parity(x[c][j]))continue;
   int q=rd()&1?1:-1,s=rd()&1?1:-1;
   V a=add(x[t][i],x[t][j],-s),d=add(x[b][i],x[b][j],q),f=add(x[c][j],x[c][i],-q*s);
   if(!valid(a)||!valid(d)||!valid(f))continue;
   replace(i,t,a);replace(j,c,f);
   x[t][r]=s==1?x[t][j]:_mm256_sub_epi8(_mm256_setzero_si256(),x[t][j]);x[b][r]=d;x[c][r]=x[c][i];
   for(int w=0;w<3;w++)for(int u=0;u<r;u++)if(int sh=eq(x[w][r],x[w][u]))addterm(w,r,u,sh);
   r++;return true;
  }return false;
 }
 void reduce(){
  x[dt][di]=add(x[dt][di],x[dt][dj],ds);
  bool zero=eq(x[dt][di],_mm256_setzero_si256());
  if(zero){
   int i=max(di,dj),j=min(di,dj);r-=2;
   for(int t=0;t<3;t++)x[t][i]=x[t][r+1],x[t][j]=x[t][r];
  }else{--r;for(int t=0;t<3;t++)x[t][dj]=x[t][r];}
  build();
 }
 void dump(const char* path){
  ofstream out(path);out<<r<<' '<<m<<' '<<n<<' '<<p<<'\n';
  for(int i=0;i<r;i++){
   for(int t=0;t<3;t++){for(int k=0;k<D[t];k++)out<<int(((signed char*)&x[t][i])[k])<<' ';}out<<'\n';
  }
 }
};
int main(int argc,char**argv){
 assert(argc==9);
 rng=stoul(argv[1]);int steps=stoi(argv[2]),extra=stoi(argv[3]),period=stoi(argv[4]),cap=stoi(argv[5]),bias=stoi(argv[6]);K=stoi(argv[7]);
 State s={},start={},base={};cin>>s.r>>m>>n>>p;D[0]=m*n;D[1]=n*p;D[2]=m*p;
 for(int i=0;i<s.r;i++)for(int t=0;t<3;t++)for(int k=0;k<D[t];k++){int v;cin>>v;((signed char*)&s.x[t][i])[k]=v;}
 assert(cin);s.build();start=s;
 cout<<argv[8]<<" seed "<<rng<<" steps "<<steps<<" extra "<<extra<<" period "<<period<<" cap "<<cap<<" bias "<<bias<<" K "<<K<<" edges "<<s.h<<endl;
 int plus=0,red=0,low=INT_MAX,hi=0,age=0,flips=0,rest=0,vis=0;
 for(int step=0;step<steps;step++){
  hi=max(hi,s.h);low=min(low,s.h);vis+=s.r==start.r;
  if(extra&&s.r<start.r+extra&&(step%period==period-1||!s.h)){
   if(s.r==start.r){base=s;age=0;}
   if(s.plus())plus++;
  }else if(s.h){
   auto e=s.e[pick(s.h)];if(rd()&1)swap(e.i,e.j);
   flips+=s.flip(e.i,e.j,e.t,e.sign,bias);
  }
  while(s.di>=0){
   s.reduce();red++;
   if(s.r<start.r){s.dump(argv[8]);cout<<"DROP "<<step<<" "<<s.r<<endl;return 0;}
  }
  if(s.r>start.r&&++age>cap){s=base;rest++;}
  if(step%100000==99999)s=start;
 }
 cout<<"min "<<low<<" max "<<hi<<" flips "<<flips<<" plus "<<plus<<" red "<<red<<" rollback "<<rest<<" visits "<<vis<<endl;
}
