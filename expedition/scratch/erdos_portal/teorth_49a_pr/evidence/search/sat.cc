#include<bits/stdc++.h>
using namespace std;
const int T=32768,N=21;int n;
using mask=bitset<256>;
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
int main(int argc,char**argv){
 init();
 vector<zz>L(n,1),R(n,1);
 for(int t=0;t<6;t++){
  vector<zz>l(n),r(n);
  for(auto&e:E){l[e.j]+=L[e.i]*e.w.size();r[e.i]+=R[e.j]*e.w.size();}
  L.swap(l);R.swap(r);
 }
 mask bad[N];for(int a=0;a<n;a++)for(int b=0;b<n;b++){
  for(int c=0;c<=b;c++)if(!ok[a][b][c]||(a==b&&b==c))bad[a]|=p[b][c];
  if(!ok[a][a][b]||a==b)bad[a]|=q[b];
 }
 vector<W>cand,chosen;
 for(int i=0;i<n;i++)for(int a=0;a<n;a++)for(int x=0;x<T;x++)if(!used[i][a][x]&&(uv[i][x]&bad[a]).none())cand.push_back({i,a,x});
 cerr<<cand.size()<<" candidates\n";
 if(argc>1)shuffle(cand.begin(),cand.end(),mt19937(atoi(argv[1])));
 stable_sort(cand.begin(),cand.end(),[&](W u,W v){return L[u[0]]*R[u[1]]>L[v[0]]*R[v[1]];});
 map<pair<int,int>,vector<int>>e;
 for(auto&t:E)e[{t.i,t.j}]=t.w;
 for(W w:cand)if(valid(w,chosen)){
  chosen.push_back(w);auto[i,a,x]=w;e[{i,a}].push_back(x);
 }
 cerr<<chosen.size()<<" added\n";
 int cnt=0;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)cnt+=ok[i][j][k];
 cout<<n<<'\n'<<cnt<<'\n';
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)if(ok[i][j][k])cout<<i<<' '<<j<<' '<<k<<'\n';
 cout<<e.size()<<'\n';
 for(auto&[d,v]:e){
  cout<<d.first<<' '<<d.second<<' '<<v.size();for(int x:v)cout<<' '<<x;cout<<'\n';
 }
}
