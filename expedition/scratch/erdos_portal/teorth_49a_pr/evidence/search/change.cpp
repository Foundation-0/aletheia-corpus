#include <bits/stdc++.h>
using namespace std;
using S=uint16_t;
const int N=32768;
struct Ent { S e,w; };
vector<Ent> A;
vector<S> which[N];
vector<unsigned> pairs0[N];
double h[100];
int base;
inline int sort3(int x,int y,int z) { if(x>y)swap(x,y);if(y>z)swap(y,z);if(x>y)swap(x,y); return 100*x+10*y+z; }
using Tri=array<S,3>;
map<pair<int,int>,vector<Tri>> old;
int hold[1000], reachm[1000], rel[1000];
template<class Func>
void allpairs(Func fn) {
 for(int i=0;i<int(A.size());i++) for(int j=0;j<=i;j++){
  int x=A[i].w,y=A[j].w, c=(N-1)^(x|y),f=x&y;
  int u=c;
  do{
   fn(i,j,u|f);
   if(!u)break;
   u=(u-1)&c;
  }while(1);
 }
}
void load(){
 ifstream g("sens");
 int i,a,b,c,d,x;
 double val;
 while(g>>i>>a>>val)h[10*i+a]=val*1e12;
 ifstream f(getenv("AUT") ? getenv("AUT") : "../teorth_c49a/gupta.txt");
 f>>a>>b;
 while(b--) { f>>a>>c>>d; rel[sort3(a,c,d)]=1; }
 f>>a;
 while(a--) { f>>b>>c>>d; while(d--) { f>>x; A.push_back({S(10*b+c),S(x)}); }}
 base=A.size();
 for(int i=0;i<base;i++)which[A[i].w].push_back(i);
 allpairs([](S i,S j,int w){
  pairs0[w].push_back((unsigned(i)<<16)|j);
  for(auto k:which[w])if(k<=j && k<i) {
   int a=A[i].e,b=A[j].e,c=A[k].e;
   int src=sort3(a/10,b/10,c/10),dst=sort3(a%10,b%10,c%10);
   if(dst%111==0)dst=11;
   if(src!=dst)old[{src,dst}].push_back({i,j,k});
  }
 });
 cerr<<"loaded at "<<clock()/(double)CLOCKS_PER_SEC<<"\n";
}
int arc(int src,int dst) { return hold[src]!=-1 && (hold[dst]!=1 || dst%111==0) && (src!=dst || dst%111==0); }
int costlimit=0;
bool robust(const vector<Tri>&T, int k, int banned1=-1,int banned2=-1){
 for(auto t:T) {
  if(find(t.begin(),t.end(),banned1)!=t.end() || find(t.begin(),t.end(),banned2)!=t.end())continue;
  if(k==0)return true;
  for(int x:t) if(!robust(T,k-1,x,banned1))return false;
  return true;
 }
 return false;
}
void graph(int K,int cost=0){
 memset(hold,0,sizeof(hold));
 for(int i=0;i<10;i++)hold[111*i]=1;
 hold[1]=1;hold[11]=-1;
 vector<pair<int,int>> stable;
 for(auto& kv:old){
  auto& T=kv.second;
  bool keep=robust(T,K);
  if(cost>0){
   int covered=0;
   bool used[4096]={};
   for(auto t:T){
    if(used[t[0]]||used[t[1]]||used[t[2]])continue;
    for(int i:t)used[i]=true;
    covered+=min({h[A[t[0]].e],h[A[t[1]].e],h[A[t[2]].e]});
    if(covered>=cost)break;
   } 
   keep=covered>=cost;
  }
  if(keep)stable.push_back(kv.first);
 }
 for(int m=0;m<220;m++){
  bool changed=false;
  for(auto [a,b]:stable) {
   if(hold[a]==1&&!hold[b])hold[b]=1,changed=true;
   if(hold[b]==-1&&!hold[a])hold[a]=-1,changed=true;
  }
  if(!changed)break;
 }
 int cnt=0;
 cerr<<"K="<<K<<" cost="<<cost<<" flex=";
 for(int i=0;i<1000;i++) if(i/100<=i/10%10&&i/10%10<=i%10&&!hold[i])cnt++,cerr<<i<<" ";
 cerr<<" ("<<cnt<<")\n";
}
bool bad[100][100][100],uncond[100][100][100];
void setup(){
 for(int i=0;i<100;i++)for(int j=0;j<100;j++)for(int k=0;k<100;k++){
  int src=sort3(i/10,j/10,k/10),dst=sort3(i%10,j%10,k%10);
  if(dst%111==0)dst=11;
  bad[i][j][k]=arc(src,dst);
  uncond[i][j][k]=(hold[src]==1&&hold[dst]==-1);
 }
}
vector<S> superw[N];
struct cand {int e,w,cnt,dis,weight;};
vector<cand> C;
void scan(int K,int cap,int factor){
 setup();
 for(int i=0;i<base;i++) {
  int w=A[i].w;
  for(int z=w;;z=(z-1)&w){superw[z].push_back(i);if(!z)break;}
 }
 int hist[100]={};
 vector<int> blocks[100];
 int occ[4096]={}, id=0;
 for(int z=0;z<N;z++){
  bool seen[100]={};
  for(int i:which[z])seen[A[i].e]=true;
  for(int e=0;e<100;e++) if(!seen[e]&&(!getenv("SKIP9") || (e%10!=9&&e/10!=9))&&(!getenv("SKIP5") || (e%10!=5&&e/10!=5))){
   id++;
   int cnt=0,dis=0,weight=0;
   double bound=cap+factor*h[e];
   bool stop=false;
   auto add=[&](int i,int j){
    if(!uncond[e][A[i].e][A[j].e])return;
    cnt++;
    if(occ[i]!=id&&occ[j]!=id) {
     dis++;weight+=int(min(h[A[i].e],h[A[j].e]));
     occ[i]=occ[j]=id;
    }
    if(dis>K && weight>bound)stop=true;
   };
   for(int i:superw[z]){
    if(uncond[e][e][A[i].e]) {
     cnt++;
     if(occ[i]!=id)dis++,weight+=int(h[A[i].e]),occ[i]=id;
     if(dis>K && weight>bound){stop=true;break;}
    }
   }
   if(!stop)for(auto p:pairs0[z]){add(p>>16,p&65535);if(stop)break;}
   if(!stop) {
    C.push_back({e,z,cnt,dis,weight});
    hist[e]++;
   }
  }
 }
 ofstream f("candidates");
 for(auto [e,w,c,d,b]:C)f<<e<<" "<<w<<" "<<c<<" "<<d<<" "<<b<<" "<<h[e]<<"\n";
 cerr<<"total cand "<<C.size()<<" clock "<<clock()/(double)CLOCKS_PER_SEC<<"\n";
 for(int e=0;e<100;e++)cerr<<hist[e]<<((e%10==9)?"\n":" ");
}
#include "encode.h"
int main(int argc,char**argv){
 load();
 if(argc==1){
  for(int k=0;k<=2;k++)graph(k);
  for(int t:{100,1000,10000,100000,200000,500000,900000})graph(0,t);
  return 0;
 }
 graph(atoi(argv[1]),atoi(argv[2]));
 scan(atoi(argv[3]),atoi(argv[4]),atoi(argv[5]));
 if(argc>6)encode(atoi(argv[6]),atoi(argv[7]));
}
