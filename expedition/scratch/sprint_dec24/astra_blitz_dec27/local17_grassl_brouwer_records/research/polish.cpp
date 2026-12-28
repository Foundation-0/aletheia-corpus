#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using V=vector<int>;
int n,w,t,limit;
U bad[64][64][64];
int own[64][64][64][64],a[9];
vector<U> words;
int seedsize;
int conflict(int l,int p,int q,int r){
 for(int i=0;i<l;i++) for(int j=0;j<i;j++) {
   if(t==3){int h=own[0][a[j]][a[i]][a[l]];if(h&&h!=p&&h!=q&&h!=r)return h;}
   else for(int k=0;k<j;k++){int h=own[a[k]][a[j]][a[i]][a[l]];if(h&&h!=p&&h!=q&&h!=r)return h;}
 }
 return 0;
}
void dfs(int l,U pool,U mask,U f,int p,int q,int z){
 while(pool){
   if(__builtin_popcountll(pool)<w-l)return;
   int v=__builtin_ctzll(pool); U bit=U(1)<<v; pool^=bit;
   a[l]=v; int r=p,s=q,b=z;
   if((f&bit)!=0){
     while(int u=conflict(l,r,s,b)){
       if(b||(s&&limit<3)||(r&&limit<2)||limit==0) goto next;
       if(s)b=u;else if(r)s=u;else r=u;
     }
   }
   if(l+1==w) {
     if((mask|bit)!=words[r])words.push_back(mask|bit);
   }else{
    U nf=f;
    if(t==3){for(int i=0;i<l;i++)nf|=bad[0][a[i]][v];}
    else for(int i=0;i<l;i++)for(int j=0;j<i;j++)nf|=bad[a[j]][a[i]][v];
    dfs(l+1,(!limit || (limit==1&&r)||(limit==2&&s)||b)? pool & (~nf|words[b]|words[s]|words[r]) :pool,mask|bit,nf,r,s,b);
   }
   next:;
 }
}
mt19937 rnd;
struct Bag{
 V v,pos;
 void init(int m){pos.assign(m,-1);v.clear();}
 void add(int i){pos[i]=int(v.size());v.push_back(i);}
 void del(int i){int j=pos[i];pos[v.back()]=j;v[j]=v.back();v.pop_back();pos[i]=-1;}
 int pick(){return v[rnd()%v.size()];}
};
Bag in,nearby[3];
V cnt,seen;
vector<V> adj,posts;
int stamp;
int pc[65][5];
template <typename F> void subsets(int id, F fn){
 U b=words[id]; int m=0,d[8];while(b){d[m++]=__builtin_ctzll(b);b&=b-1;}
 for(int i=2;i<m;++i)for(int j=1;j<i;++j)for(int k=0;k<j;++k){
    int p=pc[d[i]][3]+pc[d[j]][2]+d[k];
    if(t==3)fn(p);else for(int l=i+1;l<m;++l)fn(p+pc[d[l]][4]);
 }
}
V &edges(int i){
 if(adj[i].empty()){
   stamp++;
   seen[i]=stamp;
   subsets(i,[&](int p){for(int j:posts[p])if(seen[j]!=stamp)seen[j]=stamp,adj[i].push_back(j);});
 }
 return adj[i];
}
void alter(int j,int v){
 if(cnt[j]<3)nearby[cnt[j]].del(j);
 cnt[j]+=v;
 if(cnt[j]<3)nearby[cnt[j]].add(j);
}
void put(int i){
 nearby[0].del(i);in.add(i);
 for(int j:edges(i))alter(j,1);
}
void drop(int i){
 in.del(i);nearby[0].add(i);
 for(int j:edges(i))alter(j,-1);
}
void fillAll(){while(!nearby[0].v.empty())put(nearby[0].pick());}
void moveTo(int j){
 for(int i:edges(j))if(in.pos[i]>=0)drop(i);
 put(j);fillAll();
}
void solve(int rounds, string out){
 int m=words.size();
 cerr<<n<<" "<<w<<" candidates "<<m-1<<" seed "<<seedsize<<endl;
 for(int i=0;i<=64;i++){pc[i][0]=1;if(i)for(int j=1;j<=4;++j)pc[i][j]=pc[i-1][j-1]+pc[i-1][j];}
 posts.resize(pc[n][t]);adj.resize(m);seen.resize(m);
 for(int i=1;i<m;i++)subsets(i,[&](int p){posts[p].push_back(i);});
 in.init(m);for(auto &b:nearby)b.init(m);cnt.resize(m);
 for(int i=1;i<m;i++)nearby[0].add(i);
 for(int i=1;i<=seedsize;i++)put(i);
 V best=in.v;fillAll();
 for(int k=0;k<=rounds;k++){
  if(in.v.size()>best.size()||k==0){
    best=in.v;cerr<<n<<" "<<w<<" best "<<best.size()<<" at "<<k<<" singles "<<nearby[1].v.size()<<" doubles "<<nearby[2].v.size()<<endl;
    ofstream f(out);f<<"$BASE=16\n";for(int i:best)f<<hex<<words[i]<<'\n';
  }
  if(in.v.size()+3<best.size()||k%10000==9999){
    while(!in.v.empty())drop(in.v.back());
    for(int i:best)put(i);
  }
  int b=rnd()%100<6?2:1;
  if(nearby[b].v.empty())b=3-b;
  if(nearby[b].v.empty())break;
  int j=nearby[b].pick();moveTo(j);
 }
}
int main(int argc,char**argv){
 if(argc!=7)return 2;
 n=stoi(argv[1]);w=stoi(argv[2]);t=w-4;limit=stoi(argv[3]);rnd.seed(stoul(argv[4]));string line;
 words.push_back(0);
 cin>>line;
 while(cin>>line){
  U b=stoull(line,nullptr,16);int id=words.size();words.push_back(b); vector<int> d;
  for(int i=0;i<n;i++)if(b>>i&1)d.push_back(i);
  if(int(d.size())!=w) return 1;
  for(int i:d) for(int j:d) if(i<j)for(int k:d) if(j<k) {
   if(t==3)bad[0][i][j]|=U(1)<<k,own[0][i][j][k]=id;
   else for(int h:d)if(k<h)bad[i][j][k]|=U(1)<<h,own[i][j][k][h]=id;
  }
 }
 seedsize=words.size()-1;dfs(0,~U(0)>>(64-n),0,0,0,0,0);
 solve(stoi(argv[5]),argv[6]);
}
