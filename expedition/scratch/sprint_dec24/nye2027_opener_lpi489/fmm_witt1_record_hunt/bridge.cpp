// Interpolate between two F2 schemes through one slice at a time.
// Moves refer to term values in a multiset, so ordering is immaterial.
#include "linear.hpp"
struct Edge{Scheme take,put;};
using Path=vector<Edge>;
struct Convert{
 int a,b,c;
 Convert(int t):a(t),b((t+1)%3),c((t+2)%3){}
 // Row-reduce a matrix factorization yz^T. After eliminating all dependencies
 // on both sides, the canonical partial permutation matrix has a unique
 // factorization with the y columns in reduced echelon form.
 void canon(Scheme&g,Path&path){
  for(int pass=0;pass<3;pass++){
   int u=pass==1?c:b,v=pass==1?b:c;
   restart:
   int p=0;
   for(int k=0;k<25;k++){
    int r=g.size(),i=p;
    while(i<r&&!(g[i][u]>>k&1))i++;
    if(i==r)continue;
    swap(g[p],g[i]);
    for(int j=0;j<r;j++)if(j!=p&&(g[j][u]>>k&1)){
     Term x=g[j],y=g[p],z=x,w=y;
     z[u]^=y[u];w[v]^=x[v];
     if(!z[u]&&!w[v]){
      int q=0;while(q<r&&g[q]==x)q++;
      assert(q<r);Term h=g[q],m=h;
      if(h[u]==x[u]||h[v]==x[v]){
       int t=h[u]==x[u]?v:u;m[t]^=x[t];
       path.push_back({{x,h},{m}});path.push_back({{x,m},{h}});
      }else{
       m[u]^=x[u];Term l=x;l[v]^=h[v];Term n=x;n[v]=h[v];
       path.push_back({{h,x},{m,l}});path.push_back({{l,x},{n}});path.push_back({{m,n},{h}});
      }
      g.erase(g.begin()+max(p,j));g.erase(g.begin()+min(p,j));goto restart;
     }else if(!z[u]||!w[v]){
      auto q=z[u]?z:w;path.push_back({{x,y},{q}});g[p]=q;g.erase(g.begin()+j);goto restart;
     }else{
      path.push_back({{x,y},{z,w}});g[j]=z;g[p]=w;
     }
    }
    p++;
   }
  }
  for(auto f:g)assert(popcount(f[b])==1&&popcount(f[c])==1);
  sort(g.begin(),g.end());
 }
 pair<Path,Scheme> peel(const Scheme&s,unsigned mask,unsigned e){
  Scheme g;Path path;
  for(auto f:s)if(f[a]&e){
    f[a]&=mask;Term single=f;single[a]=e;g.push_back(single);
    if(f[a]!=e){auto other=f;other[a]^=e;path.push_back({{f},{single,other}});}
  }
  canon(g,path);return {path,g};
 }
 Path connect(const Scheme&s,const Scheme&t,const vector<int>&order){
  Path p;unsigned done=0;
  for(auto i:order){
   unsigned e=1u<<i;
   auto [x,u]=peel(s,~done,e);done|=e;
   auto [y,v]=peel(t,done,e);assert(u==v);
   p.insert(p.end(),x.begin(),x.end());
   for(auto it=y.rbegin();it!=y.rend();it++)p.push_back({it->put,it->take});
  }
  return p;
 }
};
struct Opt {
 unsigned S[100],T[100];int r,q,peak[25]{};
 Opt(const Scheme&s,const Scheme&t,int a):r(s.size()),q(t.size()){
  for(int i=0;i<r;i++)S[i]=s[i][a];
  for(int i=0;i<q;i++)T[i]=t[i][a];
  for(int j=0;j<25;j++){
   int n=0,m=0;for(int i=0;i<r;i++)n+=S[i]>>j&1;for(int i=0;i<q;i++)m+=T[i]>>j&1;peak[j]=max(n,m);
  }
 }
 int score(const vector<int>&ord){
  int mx=0,sum=0;unsigned done=0;
  for(int j:ord){
   unsigned nxt=done|(1u<<j);int ns=0,nt=0;
   for(int i=0;i<r;i++)ns+=bool(S[i]&~nxt);
   for(int i=0;i<q;i++)nt+=bool(T[i]&done);
   int h=ns+nt+peak[j];mx=max(h,mx);sum+=h;done=nxt;
  }
  return 5000*mx+sum;
 }
};
int main(int argc,char**argv){
 assert(argc==7);auto s=read(argv[1]),t=read(argv[2]);Shape sh(stoi(argv[3]),stoi(argv[4]),stoi(argv[5]));
 sh.counts(s);sh.counts(t);int best=INT_MAX,axis=-1;vector<int>order;Dice dice{489};
 for(int a=0;a<3;a++){
  Opt o(s,t,a);int d=sh.d[a];
  vector<int>v(d);iota(v.begin(),v.end(),0);
  for(int k=0;k<20;k++){
   for(int i=d-1;i>0;i--)swap(v[i],v[dice.draw(i+1)]);
   int score=o.score(v);
   for(int l=0;l<6000;l++){
    int i=dice.draw(d),j=dice.draw(d);if(i==j)continue;
    swap(v[i],v[j]);int val=o.score(v);
    if(val<best)best=val,axis=a,order=v;
    if(val<=score||dice.draw(1000000)<(l<2000?30000:l<5000?1700:0))score=val;
    else swap(v[i],v[j]);
   }
  }
 }
 auto path=Convert(axis).connect(s,t,order);auto current=s;int peak=s.size(),adds=0,flips=0,drops=0;
 for(auto&e:path){
  if(e.take.size()==1)adds++;else if(e.put.size()==1)drops++;else flips++;
  for(auto f:e.take){auto it=find(current.begin(),current.end(),f);assert(it!=current.end());current.erase(it);}
  current.insert(current.end(),e.put.begin(),e.put.end());peak=max(peak,(int)current.size());
  sh.counts(current);
 }
 auto target=t;sort(target.begin(),target.end());sort(current.begin(),current.end());assert(target==current&&peak==best/5000);
 cout<<argv[1]<<" to "<<argv[2]<<" axis "<<axis<<" peak "<<peak<<" split "<<adds<<" flip "<<flips<<" merge "<<drops<<endl;
 ofstream o(argv[6]);assert(o);o<<"{\"shape\":["<<sh.m<<","<<sh.n<<","<<sh.p<<"],\"seed\":489,\"from\":\""<<argv[1]<<"\",\"to\":\""<<argv[2]<<"\",\"axis\":"<<axis<<",\"order\":";
 arrayout(o,order);o<<",\"peak\":"<<peak<<",\"start\":";dump(o,s);o<<",\"end\":";dump(o,t);o<<",\"moves\":[";
 int n=0;for(auto &e:path){o<<(n++?",[":"[");dump(o,e.take);o<<",";dump(o,e.put);o<<"]";}o<<"]}\n";
}
