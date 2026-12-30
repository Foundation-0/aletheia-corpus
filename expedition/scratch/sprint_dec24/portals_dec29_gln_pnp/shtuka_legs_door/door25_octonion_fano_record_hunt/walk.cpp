// Exact short-vector flip walks. Build with g++ -std=c++20 -O3 -march=native.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <fstream>
#include <vector>
#include <bit>
#include <stdexcept>
using namespace std;
using u32=uint32_t;
using u64=uint64_t;
u64 state;
u32 pick(u32 n){
 state^=state<<13; state^=state>>7; state^=state<<17;
 return (u64(u32(state>>16))*n)>>32;
}
int dim;
struct Term {u32 x[3]; int s;};
struct List {Term t[80];int n;};
struct Pair {int a,b,k;};
long long flips,merges,plusmoves,attempts;
// Two masks packed in a word. Positive signs occupy the high byte.
u32 neg(u32 x){return ((x&255)<<8)|(x>>8);}
template<int p> u32 combine(u32 x,u32 y,int sign,int &s){
 if(p==2)return x^y;
 if(sign<0)y=neg(y);
 u32 both=x&y;
 if(!p && both)return 65536;
 u32 z=((x^y)&~neg(x^y))|neg(both);
 if(z<neg(z)){z=neg(z);s=-s;}
 return z;
}
template<int p> bool expand(List &L){
 for(int tr=0;tr<80;tr++){
  int a=pick(L.n),b=pick(L.n),i=pick(3);
  if(a==b)continue;
  Term x=L.t[a],y=L.t[b];
  if(x.x[i]==y.x[i])continue;
  int q=pick(2)?1:-1;
  Term z=x;
  x.x[i]=combine<p>(x.x[i],y.x[i],q,x.s);
  if(x.x[i]>=65536||!x.x[i])continue;
  z.x[i]=y.x[i];z.s*=-q;
  L.t[a]=x;L.t[L.n++]=z;plusmoves++;
  return true;
 }
 return false;
}
struct Pool {
 u64 bits[3][65536]={};
 Pair pairs[7000]; int count=0;
 int ind[3][80][80];
 void insert(int a,int k,u32 x){
  auto &mask=bits[k][x];
  for(u64 m=mask;m;m&=m-1){
   int b=countr_zero(m);
   ind[k][a][b]=ind[k][b][a]=count;
   pairs[count++]={a,b,k};
  }
  mask|=1ull<<a;
 }
 void del(int a,int k,u32 x){
  auto &mask=bits[k][x];mask^=1ull<<a;
  for(u64 m=mask;m;m&=m-1){
   int b=countr_zero(m),id=ind[k][a][b];
   Pair w=pairs[--count];pairs[id]=w;
   ind[w.k][w.a][w.b]=ind[w.k][w.b][w.a]=id;
  }
 }
 void clear(List &L){
  for(int a=0;a<L.n;a++)for(int k=0;k<3;k++)bits[k][L.t[a].x[k]]=0;
  count=0;
 }
} pool;
template<int p> bool walk(List &L,int limit,int bias){
 for(int a=0;a<L.n;a++)for(int k=0;k<3;k++) pool.insert(a,k,L.t[a].x[k]);
 for(int step=0;step<limit && pool.count;step++){
  attempts++;
  auto [a,b,i]=pool.pairs[pick(pool.count)]; if(pick(2))swap(a,b);
  int j=(i+1)%3,k=(i+2)%3;
  Term &u=L.t[a],&v=L.t[b];
  if(u.x[j]==v.x[j]||u.x[k]==v.x[k]){
   int l=u.x[k]==v.x[k]?j:k;
   int s=u.s;
   u32 t=combine<p>(u.x[l],v.x[l],s*v.s,s);
   if(t<65536){
    pool.clear(L); u.x[l]=t;u.s=s;
    if(!t){if(a<b)swap(a,b);L.t[a]=L.t[--L.n];}
    L.t[b]=L.t[--L.n];merges++;return true;
   }
  }
  int q=pick(2)?1:-1,s=u.s,t=v.s;
  u32 x=combine<p>(u.x[j],v.x[j],q,s);
  if(!x||x>=65536)continue;
  u32 y=combine<p>(v.x[k],u.x[k],-q*u.s*v.s,t);
  if(!y||y>=65536)continue;
  int gain=!!pool.bits[j][x]+!!pool.bits[k][y]-(popcount(pool.bits[j][u.x[j]])>1)-(popcount(pool.bits[k][v.x[k]])>1);
  if(gain<0 && pick(bias))continue;
  pool.del(a,j,u.x[j]);pool.del(b,k,v.x[k]);
  pool.insert(a,j,x);pool.insert(b,k,y);
  u.x[j]=x;v.x[k]=y;u.s=s;v.s=t;flips++;
 }
 pool.clear(L);return false;
}
void save(List &L,string path){
 ofstream out(path);out<<dim<<" "<<L.n<<"\n";
 for(int i=0;i<L.n;i++){
  for(int k=0;k<3;k++)for(int j=0;j<dim;j++){
   int x=L.t[i].x[k];int a=((x>>(8+j))&1)-((x>>j)&1);
   out<<a*(k==2?L.t[i].s:1)<<" ";
  }
  out<<"\n";
 }
}
template<int p> void run(string path,int nsteps,int radius,int want,int tries){
 List seed{};
 cin>>dim>>seed.n;
 if(!cin||seed.n>60||dim>8)throw runtime_error("header");
 for(int a=0;a<seed.n;a++){
  auto &u=seed.t[a];u.s=1;
  for(int k=0;k<3;k++){
   for(int j=0;j<dim;j++){
    int v;cin>>v;if(!cin||abs(v)>1)throw runtime_error("input");
    if(v)u.x[k]|=1u<<(j+(p==2||v>0?8:0));
   }
   if(u.x[k]<neg(u.x[k])){u.s*=-1;u.x[k]=neg(u.x[k]);}
   if(!u.x[k])throw runtime_error("zero");
  }
 }
 List best=seed;
 for(int it=0;it<tries;it++){
  List cur=(radius<0||pick(2))?seed:best;
  int bias=2+pick(12);
  for(int round=0;round<50;round++){
   List w=cur;
   int dist=round?1+pick(abs(radius)):0;
   for(int h=0;h<dist;h++)if(!expand<p>(w))break;
   for(int h=0;h<=(radius<0?50:dist+1);h++){
    bool ok=walk<p>(w,w.n>cur.n?nsteps:nsteps*2,bias);
    if(w.n<=cur.n)cur=w;
    if(w.n<best.n){
     best=w;save(w,path+"."+to_string(w.n));
     cout<<"drop "<<it<<" "<<round<<" "<<w.n<<" "<<flips<<endl;
     if(w.n<=want)goto done;
    }
    if(!ok)break;
   }
  }
 }
 done:cout<<"best "<<best.n<<" proposals "<<attempts<<" flips "<<flips<<" expansions "<<plusmoves<<" reductions "<<merges<<endl;
}
int main(int argc,char **argv){
 if(argc!=8)return 2;
 state=stoull(argv[2]);int p=stoi(argv[1]);
 (p==0?run<0>:p==2?run<2>:run<3>)(argv[3],stoi(argv[4]),stoi(argv[5]),stoi(argv[6]),stoi(argv[7]));
}
