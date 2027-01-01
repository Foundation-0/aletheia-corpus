#include <cstdint>
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cassert>
#include <cstdio>
#include <iostream>
#include <cstring>
#include <immintrin.h>
using namespace std;
using U=unsigned;
using B=unsigned char;
U rng;
static inline U next_u32(){rng^=rng<<13;rng^=rng>>17;rng^=rng<<5;return rng;}
static inline int pick(int n){return (uint64_t(next_u32())*n)>>32;}
constexpr int K=80;
constexpr int NN=512;
struct Edge{B i,j,t;};
struct State {
 alignas(64) U x[3][K];
 Edge e[NN];
 short pos[3][K][K];
 int r,n,di,dj,dt;
 inline void add(int i,int j,int t){
  if(n>=NN)abort();
  pos[t][i][j]=pos[t][j][i]=n;
  e[n++]={B(i),B(j),B(t)};
  if(x[(t+1)%3][i]==x[(t+1)%3][j]) di=i,dj=j,dt=(t+2)%3;
  else if(x[(t+2)%3][i]==x[(t+2)%3][j]) di=i,dj=j,dt=(t+1)%3;
 }
 inline void del(int i,int j,int t){
  int d=pos[t][i][j];
  Edge q=e[--n];
  e[d]=q;
  pos[q.t][q.i][q.j]=pos[q.t][q.j][q.i]=d;
 }
 inline int find(U a,int t) const{
  auto z=_mm512_set1_epi32(a);
  for(int q=0;q<K;q+=16){
   U M=_mm512_cmpeq_epi32_mask(z,_mm512_load_si512(x[t]+q));
   if(M)return q+__builtin_ctz(M);
  }
  return -1;
 }
 inline void set(int i,int t,U a){
  U old=x[t][i];
  auto z=_mm512_set1_epi32(old),y=_mm512_set1_epi32(a);
  for(int q=0;q<K;q+=16){
   auto v=_mm512_load_si512(x[t]+q);
   U M=_mm512_cmpeq_epi32_mask(z,v);
   while(M){
    int j=q+__builtin_ctz(M); M&=M-1;
    if(j!=i)del(i,j,t);
   }
   M=_mm512_cmpeq_epi32_mask(y,v);
   while(M){
    int j=q+__builtin_ctz(M); M&=M-1;
    add(i,j,t);
   }
  }
  x[t][i]=a;
 }
 inline void flip(int i,int j,int t){
  int b=(t+1)%3,c=(t+2)%3;
  set(i,b,x[b][i]^x[b][j]);
  set(j,c,x[c][i]^x[c][j]);
 }
 void plus(int i,int j,int t){
  int b=(t+1)%3,c=(t+2)%3;
  int h=r++;
  set(i,t,x[t][i]^x[t][j]);
  set(j,c,x[c][j]^x[c][i]);
  x[t][h]=x[t][j];
  x[b][h]=x[b][i]^x[b][j];
  x[c][h]=x[c][i];
  for(int tt=0;tt<3;tt++)for(int q=0;q<h;q++)if(x[tt][q]==x[tt][h])add(h,q,tt);
 }
 void build(){
  n=0;di=-1;
  for(int t=0;t<3;t++){
   for(int i=r;i<K;i++)x[t][i]=0;
   for(int i=0;i<r;i++)for(int j=0;j<i;j++)if(x[t][i]==x[t][j])add(i,j,t);
  }
 }
 void reduce(){
  x[dt][di]^=x[dt][dj];
  if(!x[dt][di]){int i=max(di,dj),j=min(di,dj);r-=2;for(int t=0;t<3;t++)x[t][i]=x[t][r+1],x[t][j]=x[t][r];}
  else{r--;for(int t=0;t<3;t++)x[t][dj]=x[t][r];}
  build();
 }
 void copy(const State&s){
  r=s.r;n=s.n;di=-1;
  memcpy(x,s.x,sizeof x);memcpy(e,s.e,n*sizeof(Edge));
  for(int h=0;h<n;h++){Edge p=e[h];pos[p.t][p.i][p.j]=pos[p.t][p.j][p.i]=h;}
 }
 bool same(const State&s)const{
  if(r!=s.r)return false;
  for(int i=0;i<r;i++){
   int j=0;while(j<r && (x[0][i]!=s.x[0][j]||x[1][i]!=s.x[1][j]||x[2][i]!=s.x[2][j]))j++;
   if(j==r)return false;
  }
  return true;
 }
};
int M,N,P;
void dump(const State&s,const char* name,int id){
 char path[200];snprintf(path,sizeof path,"%s_%04d.in",name,id);
 FILE*f=fopen(path,"w");if(!f)abort();fprintf(f,"%d %d %d %d\n",s.r,M,N,P);
 for(int i=0;i<s.r;i++)fprintf(f,"%u %u %u\n",s.x[0][i],s.x[1][i],s.x[2][i]);
 fclose(f);
}
int main(int argc,char**argv){
 
 if(argc<9){cerr<<"usage: walk SEED STEPS EXTRA PERIOD ROLLBACK TRIES RESTART PREFIX [STOP=10]\n";return 1;}
 State s={},start={},base={};
 cin>>s.r>>M>>N>>P;
 for(int i=0;i<s.r;i++)cin>>s.x[0][i]>>s.x[1][i]>>s.x[2][i];
 assert(cin);s.build();start.copy(s);
 rng=stoul(argv[1]);int steps=stoi(argv[2]),extra=stoi(argv[3]),period=stoi(argv[4]),cap=stoi(argv[5]),attempts=stoi(argv[6]),restart=stoi(argv[7]);
 const char*name=argv[8];int stop=argc>=10?stoi(argv[9]):10;
 int age=0,tries=0,drop=0,red=0,arcs=0,backs=0,restores=0,flips=0,restarts=0,seen[5]={},hi=0;
 int i=-1,j=-1,t=-1;
 assert(extra<=4&&s.r+extra<=K);
 setbuf(stdout,nullptr);
 cout<<name<<" R "<<s.r<<" edges "<<s.n<<" seed "<<rng<<" steps "<<steps<<" extra "<<extra<<" period "<<period<<" cap "<<cap<<" attempts "<<attempts<<" restart "<<restart<<" stop "<<stop<<endl;
 for(int step=0;step<steps;step++){
  seen[s.r-start.r]++;hi=max(hi,s.n);
  if(extra&&s.r<start.r+extra&&(s.n==0||step%period==period-1)){
   if(s.r==start.r){base.copy(s);age=0;}
   int h=0;
   do{
    i=pick(s.r);j=pick(s.r);t=pick(3);
    if(i==j||s.x[0][i]==s.x[0][j]||s.x[1][i]==s.x[1][j]||s.x[2][i]==s.x[2][j])continue;
    if(++h>=attempts||s.find(s.x[t][i]^s.x[t][j],t)>=0)break;
   }while(1);
   s.plus(i,j,t);i=s.r-1;tries++;
  }else if(s.n){
   for(int h=0;h<8;h++){
    Edge q=s.e[pick(s.n)];
    int a=q.i,b=q.j;if(next_u32()&1)swap(a,b);
    if(a==i&&b==j&&t==q.t&&s.n>1)continue;
    i=a;j=b;t=q.t;break;
   }
#ifdef TRACE445
   if(step>=70000000)printf("%d %d %d\n",i,j,t);
#endif
   s.flip(i,j,t);flips++;
  }else{
   s.copy(start);i=-1;restarts++;continue;
  }
  if(s.di>=0){
#ifdef TRACE445
   if(step>=70000000)printf("RED %d %d %d\n",s.di,s.dj,s.dt);
#endif
   do{s.reduce();red++;}while(s.di>=0);
   if(s.r<start.r){
    dump(s,name,++drop);cout<<"DROP "<<drop<<" R "<<s.r<<" step "<<step<<endl;
    if(drop>=stop)break;
    s.copy(start);restarts++;i=-1;
   }else if(s.r==start.r){
    arcs++;if(s.same(base))backs++;
   }
  }
  if(s.r>start.r&&++age>=cap){s.copy(base);restores++;i=-1;}
  if(restart&&(step+1)%restart==0){s.copy(start);restarts++;i=-1;}
 }
 cout<<"visits ";for(int k=0;k<=extra;k++)cout<<seen[k]<<' ';
 cout<<"flips "<<flips<<" plus "<<tries<<" reductions "<<red<<" returns "<<arcs<<" unchanged "<<backs<<" restores "<<restores<<" restarts "<<restarts<<" maxedges "<<hi<<" drops "<<drop<<endl;
 return 0;
}
