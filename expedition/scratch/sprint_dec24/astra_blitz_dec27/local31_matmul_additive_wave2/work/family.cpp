#include <algorithm>
#include <array>
#include <vector>
#include <set>
#include <map>
#include <cstdio>
#include <cstdint>
using namespace std;
using U=uint64_t;
using Basis=array<U,36>;
U L[9]; Basis b{};
int id(int i,int j){return i>j?id(j,i):(i==0?j:i==1?j+2:5);}
U red(U r,const Basis& a){
 for(int j=35;j>=0;j--)if(r>>j&1)r^=a[j];return r;
}
void add(U r,Basis&a){r=red(r,a);if(r)a[63-__builtin_clzll(r)]=r;}
U mul(int x,int y){U r=0;for(int j=0;j<6;j++)if(x>>j&1)r|=U(y)<<(6*j);return r;}
struct P{int x,y;U v;};
vector<P> V;
int get(U r){uint32_t i=(r*11995408973635179863ULL)>>52;static int a[4096]={};if(r==0){for(int k=0;k<int(V.size());k++){i=(V[k].v*11995408973635179863ULL)>>52;while(a[i])i=(i+1)&4095;a[i]=k+1;}return -1;}
 while(a[i]){int k=a[i]-1;if(V[k].v==r)return k;i=(i+1)&4095;}return -1;}
struct Line{int a,b,c;};
vector<Line> t;
set<vector<int>> seen;
map<int,int> counts;
int num=0;
void solve(const vector<int>& s){
 Basis e{},d{};
 int w[15]={};
 for(int i=0;i<15;i++){
  auto p=V[s[i]];U v=mul(p.x,p.y),h=U(1)<<i;
  while(v){
   int j=63-__builtin_clzll(v);
   if(e[j]){v^=e[j];h^=d[j];}
   else{e[j]=v;d[j]=h;break;}
  }
  if(!v)return;
 }
 for(int k=0;k<9;k++){
 U v=L[k],h=0;
 while(v){int j=63-__builtin_clzll(v);if(!e[j])return;v^=e[j];h^=d[j];}
 for(int i=0;i<15;i++)if(h>>i&1)w[i]|=1<<k;
 }
 num++;
 for(int i=0;i<15;i++){auto p=V[s[i]];printf("%d %d %d ",p.x,p.y,w[i]);}puts("");
}
int main(){
 for(int i=0;i<3;i++)for(int j=0;j<3;j++){
  U &v=L[3*i+j];for(int k=0;k<3;k++)v|=mul(1<<id(i,k),1<<id(k,j));add(v,b);
 }
 vector<int> edges;
 for(int x=1;x<64;x++){
 int hits=0;
 for(int v=1;v<=7;v++){
 int m=0;for(int i=0;i<3;i++)for(int j=i;j<3;j++)if((v>>i&1)&&(v>>j&1))m|=1<<id(i,j);
 hits+=__builtin_parity(x&m);}
 if(hits==2)edges.push_back(x);
 }
 for(int x:edges)for(int y:edges)V.push_back({x,y,red(mul(x,y),b)});
 get(0);
 int n=V.size();
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
 int k=get(V[i].v^V[j].v);
 if(k>=0&&k<j&&V[i].x!=V[j].x&&V[i].y!=V[j].y)t.push_back({i,j,k});}
 fprintf(stderr,"points %d lines %zu\n",n,t.size());
 for(int i=0;i<int(t.size());i++)for(int j=0;j<i;j++){
 Line a=t[i],h=t[j];int p[4]={0,a.a,a.b,a.c},q[4]={0,h.a,h.b,h.c};
 uint64_t X=0,Y=0;
 auto put=[&](int l){
 U x=1ULL<<V[l].x,y=1ULL<<V[l].y;
 if((X&x)||(Y&y))return false;
 X|=x;Y|=y;return true;};
 if(!put(a.a)||!put(a.b)||!put(a.c)||!put(h.a)||!put(h.b)||!put(h.c))continue;
 U flat[16];int z=0;
 vector<int> base;
 for(int r=0;r<4;r++)for(int s=0;s<4;s++){
 U v=flat[z++]=(r?V[p[r]].v:0)^(s?V[q[s]].v:0);
 if(v){int f=get(v);if(f>=0)base.push_back(f);}
 }
 for(int k=0;k<j;k++){
 Line c=t[k];U xx=X,yy=Y;
 bool ok=put(c.a)&&put(c.b)&&put(c.c);X=xx;Y=yy;
 if(!ok)continue;
 if(find(flat,flat+16,V[c.a].v)!=flat+16||find(flat,flat+16,V[c.b].v)!=flat+16||find(flat,flat+16,V[c.c].v)!=flat+16)continue;
 auto s=base;
 for(int l:{c.a,c.b,c.c})for(U v:flat){int f=get(v^V[l].v);if(f>=0)s.push_back(f);}
 if(s.size()<15)continue;
 sort(s.begin(),s.end());
 if(!seen.insert(s).second)continue;
 counts[s.size()]++;
 if(s.size()==21){for(int l:s)fprintf(stderr,"%d,%d ",V[l].x,V[l].y);fprintf(stderr,"\n");}
 vector<int> mask(s.size(),1);fill(mask.begin(),mask.begin()+15,0);do{vector<int> st; for(int l=0;l<int(s.size());l++)if(!mask[l])st.push_back(s[l]);solve(st);}while(next_permutation(mask.begin(),mask.end()));
 }
 }
 fprintf(stderr,"solutions %d\n",num);
 for(auto [k,v]:counts)fprintf(stderr,"%d %d\n",k,v);
}
