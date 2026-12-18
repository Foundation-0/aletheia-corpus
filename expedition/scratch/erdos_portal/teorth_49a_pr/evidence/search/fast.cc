#include<bits/stdc++.h>
using namespace std;
const int T=32768,N=16;int n;
using mask=__uint128_t;
using ll=unsigned long long;
mask uv[N][T],bc[N][T],p[N][N],q[N];
bool ok[N][N][N],used[N][N][T];
struct Edge{int i,j; vector<int>w;};
int m;
vector<Edge>E;
void init(){
 cin>>n; int k=0;for(int i=0;i<n;i++) for(int j=0;j<=i;j++) p[i][j]=p[j][i]=mask(1)<<k++;
 for(int i=0;i<n;i++)q[i]=mask(1)<<k++;
 int dummy;
 cin>>m;
 for(int i=0;i<m;i++){int a,b,c;cin>>a>>b>>c;ok[a][b][c]=true;}
 cin>>m;
 for(int i=0;i<m;i++){
    int a,b,h;cin>>a>>b>>h;Edge e{a,b,{}};
    while(h--){int x;cin>>x; e.w.push_back(x);used[a][b][x]=true;}
    E.push_back(e);
 }
 for(int ei=0;ei<m;ei++){
    auto&e=E[ei];
    for(int fi=0;fi<=ei;fi++){
      auto&f=E[fi];
      bool hits[T]={};
      for(int x:e.w)for(int y:f.w){
        int t=(x&y),s=(T-1)^(x|y);
        for(int z=s;;z=(z-1)&s){hits[z|t]=true;if(z==0)break;}
      }
      int hit[T],cnt=0;
      for(int j=0;j<T;j++)if(hits[j])hit[cnt++]=j;
      for(int i=0;i<n;i++){
         if(ok[i][e.i][f.i])for(int j=0;j<cnt;j++)uv[i][hit[j]]|=p[e.j][f.j];
         if(!ok[i][e.j][f.j] || (e.j==f.j&&i==e.j))for(int j=0;j<cnt;j++)bc[i][hit[j]]|=p[e.i][f.i];
      }
    }
    for(int i=0;i<n;i++)for(int x:e.w)for(int z=x;;z=(z-1)&x){
       if(ok[i][i][e.i])uv[i][z]|=q[e.j];
       if(!ok[i][i][e.j] || i==e.j)bc[i][z]|=q[e.i];
       if(!z)break;
    }
 }
}
mask close(int i,int x,int a,int y,mask u){
 mask b=bc[a][y];
 mask src[N]={}; 
 for(auto&e:E)if(u&p[i][e.i] || e.i==a || i==a)for(int z:e.w)if(!((x&y&~z)|(z&(x^y)))){src[e.i]|=p[a][e.j];break;}
 for(;;){
    mask v=u;
    if((u&p[i][i]) && !(x&~y)) v|=q[a];
    if((u&q[i]) && !(y&~x)) v|=p[a][a];
    for(int j=0;j<n;j++)if(u&p[i][j])v|=src[j];
    if(v&b)return 0;
    if(v==u)return v;
    u=v;
 }
}

struct Node{
 mask common;
 int left=0,right=0;
 vector<pair<int,int>>* words=nullptr;
};
vector<Node> tree;
using entry=pair<mask,vector<pair<int,int>>*>;
int build(entry*start,entry*end){
 int index=tree.size();tree.emplace_back();
 mask common=~mask(0),sum=0;
 for(auto *a=start;a<end;a++){common&=a->first;sum|=a->first;}
 tree[index].common=common;
 if(end-start==1){tree[index].words=start->second;return index;}
 mask s=sum^common,b=s&(-s);
 auto mid=partition(start,end,[&](auto&e){return !(e.first&b);});
 tree[index].left=build(start,mid);
 tree[index].right=build(mid,end);
 return index;
}
void query(mask u,int i,vector<int>&result){
 auto &t=tree[i]; if(u&t.common)return;
 if(t.words)result.push_back(i);
 else{query(u,t.left,result);query(u,t.right,result);}
}
using W=array<int,3>;
using zz=__int128;
bool comp(int x,int y,int z){return !((x&y&~z)|(z&(x^y)));}
bool valid(W w,const vector<W>&chosen){
 auto[i,a,x]=w;
 for(auto [j,b,y]:chosen){
  for(auto&e:E)if(ok[i][j][e.i]&&(!ok[a][b][e.j]||(a==b&&a==e.j)))
    for(int z:e.w)if(comp(x,y,z))return false;
  for(auto [k,c,z]:chosen)
   if(ok[i][j][k]&&(!ok[a][b][c]||(a==b&&a==c))&&comp(x,y,z))return false;
  if(ok[i][i][j]&&(!ok[a][a][b]||a==b)&&comp(x,x,y))return false;
 }
 return true;
}
struct Group{
 vector<W> pool,seed;
 zz maxscore=0,upper=0,totalL=0,totalR=0;
 mask sig;
};
void setrel(mask v){
 for(int i=0;i<n;i++){
    ok[n][n][i]=ok[n][i][n]=ok[i][n][n]=bool(v&q[i]);
    for(int j=0;j<n;j++)ok[n][i][j]=ok[i][n][j]=ok[i][j][n]=bool(v&p[i][j]);
 }
 ok[n][n][n]=true;
}
int main(int argc,char**argv){
 init();
 map<mask,Group> groups;
 set<W> all;
 vector<zz>L(n,1),R(n,1);
 for(int t=0;t<5;t++){
  vector<zz>l(n),r(n);
  for(auto&e:E){l[e.j]+=L[e.i]*e.w.size();r[e.i]+=R[e.j]*e.w.size();}
  L.swap(l);R.swap(r);
 }
 map<mask,vector<pair<int,int>>>in,out;
 for(int i=0;i<n;i++)for(int x=0;x<T;x++){
   in[uv[i][x]].push_back({i,x});out[bc[i][x]].push_back({i,x});
 }
 cerr<<"classes "<<in.size()<<" "<<out.size()<<endl;
 ll n1=0,n2=0,n3=0;
 
 vector<entry> v;for(auto&[b,Y]:out)v.push_back({b,&Y});
 build(v.data(),v.data()+v.size());
 vector<int> classes;
 for(auto&[u,X]:in){classes.clear();query(u,0,classes);
 for(int t:classes){auto& Y=*tree[t].words;
   n1++;n2+=X.size()*Y.size();
   for(auto [i,x]:X)for(auto [a,y]:Y){
      auto v=close(i,x,a,y,u);
      if(v){
          Group& g=groups[v];
          g.sig=v;
          if(g.maxscore<L[i]*R[a]){
             g.maxscore=L[i]*R[a];
             g.seed={{i,n,x},{n,a,y}};
          }
          all.insert({i,n,x});all.insert({n,a,y});n3++;
      }
   }
 }
 }
 cerr<<"classes="<<groups.size()<<" pairs="<<n3<<" pool="<<all.size()<<endl;
 vector<Group*> G;
 vector<W> words(all.begin(),all.end());
 vector<Group*> H;
 for(auto&[v,g]:groups)H.push_back(&g);
 sort(H.begin(),H.end(),[](auto*a,auto*b){return a->maxscore>b->maxscore;});
 int lim=argc>3?atoi(argv[3]):80;
 for(auto gp:H){
   if(lim--<=0)break;
   auto&g=*gp;auto v=g.sig;
   for(auto w:words){
     auto[i,a,x]=w;
     if(a==n){if(uv[i][x]&~v)continue;g.totalL+=L[i];}
     if(i==n){if(bc[a][x]&v)continue;g.totalR+=R[a];}
     g.pool.push_back(w);
   }
   g.upper=g.totalL*g.totalR;
   G.push_back(&g);
 }
 sort(G.begin(),G.end(),[](auto*a,auto*b){return a->upper>b->upper;});
 zz best=0;
 mask opt=0;
 vector<W> solution;
 int count=0;
 mt19937 gen(argc>1?atoi(argv[1]):123);
 int iters=argc>2?atoi(argv[2]):4;
 int tries=0;for(auto gp:G){
   if(++tries>30)break;
   auto&g=*gp;
   if(g.upper<=best)break;
   count++;
   setrel(g.sig);
   for(int it=0;it<iters&&best<g.upper;it++){
     vector<W>chosen=g.seed;
     auto val=[&](W w){return w[1]==n?L[w[0]]*g.totalR:R[w[1]]*g.totalL;};
     if(it>0)shuffle(g.pool.begin(),g.pool.end(),gen);
     stable_sort(g.pool.begin(),g.pool.end(),[&](W u,W v){
        if((it%3)&&((u[1]==n)!=(v[1]==n)))return it%3==1?u[1]==n:v[1]==n;
        return val(u)>val(v);
     });
     zz ll=0,rr=0;
     for(auto w:g.pool)if(w!=g.seed[0]&&w!=g.seed[1]&&valid(w,chosen))chosen.push_back(w);
     for(auto[i,a,x]:chosen)if(i==n)rr+=R[a];else ll+=L[i];
     if(ll*rr>best){
       best=ll*rr;opt=g.sig;solution=chosen;
     }
   }
 }
 if(!best)return 2;
 cerr<<"tried "<<count<<" chosen "<<solution.size()<<" seed ";
 for(int i=0;i<2;i++)for(int z:solution[i])cerr<<z<<' ';
 cerr<<endl;
 setrel(opt);n++;
 vector<W>chosen=solution;
 map<pair<int,int>,vector<int>>e;
 for(auto&t:E)e[{t.i,t.j}]=t.w;
 for(auto[i,a,x]:chosen)e[{i,a}].push_back(x);
 int cnt=0;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)cnt+=ok[i][j][k];
 cout<<n<<'\n'<<cnt<<'\n';
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)if(ok[i][j][k])cout<<i<<' '<<j<<' '<<k<<'\n';
 cout<<e.size()<<'\n';
 for(auto&[d,v]:e){
  cout<<d.first<<' '<<d.second<<' '<<v.size();for(int x:v)cout<<' '<<x;cout<<'\n';
 }
}
