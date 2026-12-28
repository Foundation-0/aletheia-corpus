#include <cstdio>
#include <cstdint>
#include <algorithm>
#include <vector>
#include <string>
#include <cmath>
#include <cstdlib>
#include <fstream>
using namespace std;
using U=uint64_t;
U state=88272645463325252ULL;
inline U rnd(){state^=state<<7;state^=state>>9;return state;}
inline int pick(int k){return (uint32_t)rnd()*U(k)>>32;}
inline int pop(U u){return __builtin_popcountll(u);}
#define FOR(i,set) for(U zz##i=(set),i;zz##i&&((i=__builtin_ctzll(zz##i)),true);zz##i&=zz##i-1)
struct Edge{int i,j;};
struct Board{
 U N[7][64]={};
 int a[64][64]={};
 void set(int i,int j,int c){
   int d=a[i][j];N[d][i]&=~(1ULL<<j);N[d][j]&=~(1ULL<<i);
   a[i][j]=a[j][i]=c;N[c][i]|=1ULL<<j;N[c][j]|=1ULL<<i;
 }
 int cost(int i,int j,int c,char t){
   auto g=N[c];U x=g[i]&~(1ULL<<j),y=g[j]&~(1ULL<<i),z=x&y;
   int s=0;
   if(t=='3')return pop(z);
   if(t=='s'){FOR(u,x)s+=pop(g[u]&y);return s;}
   if(t=='4'){FOR(u,z)s+=pop(g[u]&zzu);return s;}
   if(t=='d'){int m=pop(z);s=m*(m-1)/2;FOR(u,z)s+=pop(g[u]&x)+pop(g[u]&y);return s;}
   if(t=='5'){FOR(u,z){FOR(v,g[u]&zzu)s+=pop(g[v]&zzv);}return s;}
   abort();
 }
};
int main(int argc,char**argv){
 int n=atoi(argv[1]),b=atoi(argv[3]),runs=atoi(argv[4]),steps=atoi(argv[5]);
 if(n>64)abort();
 string t=argv[2];int k=t.size();state+=atoi(argv[6]);
 vector<vector<Edge>> orbits;int m=n/b*b;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   vector<Edge> r;int x=i,y=j;
   do{r.push_back({x,y});if(x<m)x=x/b*b+(x+1)%b;if(y<m)y=y/b*b+(y+1)%b;}while(!(x==i&&y==j)&&!(x==j&&y==i));
   bool ok=true;for(auto e:r)if(min(e.i,e.j)<i||(min(e.i,e.j)==i&&max(e.i,e.j)<j))ok=false;
   if(ok)orbits.push_back(r);
 }
 int all=99999999;string file="runs/"+t+"_"+to_string(n)+"_"+to_string(b);
 for(int run=0;run<runs&&all;run++){
   Board g;int s=0;int w[7]={};for(int c=0;c<k;c++)w[c]=t[c]=='3'?3:t[c]=='s'?2:t[c]=='d'?1:2;
   vector<string> init;
   if(argc>7){ifstream in(argv[7]);string row;while(in>>row)init.push_back(row);}
   for(auto &o:orbits){
    int c=pick(k);for(auto [i,j]:o){
     if(max(i,j)<int(init.size()))c=init[i][j]-'0';
     s+=w[c]*g.cost(i,j,c,t[c]);g.set(i,j,c);
    }
   }
   int stale=0;Board best=g;int lo=s;
   double T=2.6,decay=exp(log(0.24/2.6)/steps);
   for(int it=0;it<steps&&s;it++,T*=decay){
     auto &o=orbits[pick(orbits.size())];auto [x,y]=o[0];int d=g.a[x][y],c=(d+1+pick(k-1))%k;
     int delta=0;
     for(auto [i,j]:o){delta+=w[c]*g.cost(i,j,c,t[c])-w[d]*g.cost(i,j,d,t[d]);g.set(i,j,c);}
     if(delta>0&&((uint32_t)rnd()>=4294967296.*exp(-delta/(T*o.size())))){for(auto [i,j]:o)g.set(i,j,d);}
     else {s+=delta;
       if(s<lo){lo=s;best=g;stale=0;}
     }
     if(++stale>steps/6){g=best;s=lo;stale=0;T*=1.34;}
   }
   if(lo<all){all=lo;ofstream out(file);for(int i=0;i<n;i++){for(int j=0;j<n;j++)out<<char(i==j?'x':'0'+best.a[i][j]);out<<'\n';}}
 }
 printf("%s %d block %d min %d\n",t.c_str(),n,b,all);fflush(stdout);
}
