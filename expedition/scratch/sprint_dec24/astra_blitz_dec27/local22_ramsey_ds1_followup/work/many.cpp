#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int n,r,w;
U adj[6][64];
int col[64][64];
mt19937 rng;
int pc(U u){return __builtin_popcountll(u);}
int bit(U u){return __builtin_ctzll(u);}
template<int T> int cl(U x){
 int s=0;
 while(x){
  int j=bit(x);x&=x-1;
  if constexpr(T==2)s+=pc(adj[r][j]&x);
  else s+=cl<T-1>(adj[r][j]&x);
 }
 return s;
}
int cost(int a,int b,int k){
 U *m=adj[k],x=m[a],y=m[b];int s=0;
 if(k==r){x&=y;if(w==3)return pc(x); if(w==4)return cl<2>(x);if(w==5)return cl<3>(x);return cl<4>(x);}
 while(x){s+=pc(m[bit(x)]&y);x&=x-1;}
 return s;
}
struct Var{vector<pair<int,int>>e;int cur=-1;};
int edit(Var &v,int c,bool undo=false){
 int d=0;v.cur=c;
 for(auto [x,y]:v.e){
  int k=col[x][y];
  if(k>=0){adj[k][x]^=1ULL<<y;adj[k][y]^=1ULL<<x;if(!undo)d-=cost(x,y,k);}
  if(!undo)d+=cost(x,y,c);
  adj[c][x]^=1ULL<<y;adj[c][y]^=1ULL<<x;col[x][y]=col[y][x]=c;
  if(c<r)c=(c+1)%r;
 }
 return d;
}
int main(int argc,char **argv){
 n=atoi(argv[1]);r=atoi(argv[2]);w=atoi(argv[3]);int a=atoi(argv[4]),b=atoi(argv[5]),H=atoi(argv[6]),fixed=atoi(argv[7]);
 int best=999;
 uint64_t cuts[256][2048];
 for(int i=0;i<256;i++)for(int j=0;j<2048;j++)cuts[i][j]=4294967296.*exp(-j*(1.2+i*(6./255))/r);
 for(int rep=a;rep<b;rep++){
  rng.seed(rep);
  memset(col,-1,sizeof col);memset(adj,0,sizeof adj);
  vector<Var> vars;
  int score=0;
  auto rot=[&](int i){return i<n-fixed?r*(i/r)+(i+1)%r:i;};
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(col[i][j]<0){
   Var v;int x=i,y=j;
   do{v.e.emplace_back(x,y);x=rot(x);y=rot(y);}while(!((x==i&&y==j)||(x==j&&y==i)));
   score+=edit(v,rng()%(r+1));vars.push_back(v);
  }
  for(int it=0;it<H;it++){
   auto &v=vars[rng()%vars.size()];int old=v.cur,c=(old+1+rng()%r)%(r+1);
   int d=edit(v,c);
   if(d<=0||(d<2048&&rng()<cuts[it*256/H][d])){
    score+=d;
    if(score<best){
     best=score;if(score<50)cerr<<rep<<" "<<it<<" "<<score<<endl;
     if(!score){for(int i=0;i<n;i++){for(int j=0;j<n;j++)cout<<(i==j?'-':char(48+col[i][j]));cout<<endl;}return 0;}
    }
   }else edit(v,old,true);
  }
 }
 return 1;
}
