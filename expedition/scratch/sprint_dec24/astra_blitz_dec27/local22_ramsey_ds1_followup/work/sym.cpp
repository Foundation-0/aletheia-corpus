#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
const int N=36;
struct Edge{int a,b;array<int,4> p;};
struct Var{vector<Edge> e;vector<int> choices;int cur=-1;};
int idx[N][N],paint[N][N];U adj[4][N];
int cost(int a,int b,int k){
 U *m=adj[k],x=m[a],y=m[b];int s=0;
 if(k==3){x&=y;while(x){int j=__builtin_ctzll(x);x&=x-1;s+=__builtin_popcountll(m[j]&x);}}
 else while(x){s+=__builtin_popcountll(m[__builtin_ctzll(x)]&y);x&=x-1;}
 return s;
}
int edit(Var &v,int c,bool undo=false){
 int d=0;
 for(auto &[x,y,p]:v.e){
  int k=paint[x][y],l=p[c];
  if(k>=0){adj[k][x]^=1ULL<<y;adj[k][y]^=1ULL<<x;if(!undo)d-=cost(x,y,k);}
  if(!undo)d+=cost(x,y,l);
  adj[l][x]^=1ULL<<y;adj[l][y]^=1ULL<<x;paint[x][y]=paint[y][x]=l;
 }
 v.cur=c;
 return d;
}
int main(int argc,char **argv){
 int reps=atoi(argv[1]),limit=atoi(argv[2]),seed=atoi(argv[3]);
 mt19937 rng(seed); string tag;int count; int best=999;
 while(cin>>tag>>count){
  vector<array<int,N+4>> gen(count);
  for(auto &g:gen)for(auto &x:g)cin>>x;
  vector<Var> vars;memset(idx,-1,sizeof idx);memset(paint,-1,sizeof paint);memset(adj,0,sizeof adj);
  for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(idx[i][j]<0){
   Var v;v.e.push_back({i,j,{0,1,2,3}});idx[i][j]=idx[j][i]=0;int good=15;
   for(int h=0;h<int(v.e.size());h++){
    auto [a,b,p]=v.e[h];
    for(auto &g:gen){
     int x=g[a],y=g[b];array<int,4> q;
     for(int k=0;k<4;k++)q[k]=g[N+p[k]];
     int t=idx[x][y];
     if(t<0){idx[x][y]=idx[y][x]=v.e.size();v.e.push_back({x,y,q});}
     else for(int k=0;k<4;k++)if(q[k]!=v.e[t].p[k])good&=~(1<<k);
    }
   }
   for(int k=0;k<4;k++)if(good>>k&1)v.choices.push_back(k);
   vars.push_back(v);
  }
  int step_count=limit*vars.size()/210;
  double scale=630./vars.size();uint64_t cuts[256][128];
  for(int i=0;i<256;i++)for(int j=0;j<128;j++)cuts[i][j]=4294967296.*exp(-j*(1.4+i*(7./255))/scale);
  int local=INT_MAX;int score=0;
  for(int rep=0;rep<reps;rep++){
   for(auto &v:vars)score+=edit(v,v.choices[rng()%v.choices.size()]);
   for(int it=0;it<step_count;it++){
    auto &v=vars[rng()%vars.size()];int k=v.cur,c=v.choices[rng()%v.choices.size()];
    if(c==k)continue;
    int d=edit(v,c);
    if(d<=0||(d<128&&rng()<cuts[it*256/step_count][d])){
     score+=d;
     if(score<local){
      local=score;
      if(score<=best){
       best=score;cout<<tag<<" "<<rep<<" "<<it<<" "<<score<<" ";for(auto &u:vars)cout<<u.cur;cout<<endl;
       if(!score){for(auto &r:paint){for(int x:r)cout<<(x<0?'-':char(48+x));cout<<endl;}return 0;}
      }
     }
    }else edit(v,k,true);
   }
  }
  cerr<<tag<<" "<<vars.size()<<" "<<local<<endl;
 }
}
