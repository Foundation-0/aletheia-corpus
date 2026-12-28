#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
const int N=37;
U adj[3][N];
int col[N][N];
mt19937 rng;
int pc(U x){return __builtin_popcountll(x);}
int cost(int a,int b,int k){
 U *m=adj[k],x=m[a],y=m[b];int s=0;
 while(x){s+=pc(m[__builtin_ctzll(x)]&y);x&=x-1;}
 return s;
}
struct Var{int size=0;int a[3],b[3],cur=-1;};
template<bool undo=false> int edit(Var &v,int c){
 int d=0;v.cur=c;
 for(int i=0;i<v.size;i++){
  int x=v.a[i],y=v.b[i],k=col[x][y];
  if(k<3){adj[k][x]^=1ULL<<y;adj[k][y]^=1ULL<<x;if(!undo)d-=cost(x,y,k);}
  if(!undo)d+=cost(x,y,c);
  adj[c][x]^=1ULL<<y;adj[c][y]^=1ULL<<x;col[x][y]=col[y][x]=c;
  c=(c+1)%3;
 }
 return d;
}
int main(int argc,char **argv){
 int reps=atoi(argv[1]),H=atoi(argv[2]);rng.seed(atoi(argv[3]));
 int best=999;
 uint64_t cuts[256][128];
 for(int i=0;i<256;i++)for(int j=0;j<128;j++)cuts[i][j]=4294967296.*exp(-j*(1.3+i*(6./255))/3);
 string s;int t,pat=0;
 while(cin>>t>>s){
  pat++;int loc=999;
  memset(adj,0,sizeof adj);
  for(auto &row:col)fill(row,row+N,3);
  vector<Var> vars;
  int score=0;
  auto rot=[&](int i){return i<t?3*(i/3)+(i+1)%3:i;};
  for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(col[i][j]==3&&s[N*i+j]=='0'){
   Var v;int x=i,y=j;
   do{v.a[v.size]=x;v.b[v.size++]=y;x=rot(x);y=rot(y);}while(x!=i||y!=j);
   score+=edit(v,rng()%3);vars.push_back(v);
  }
  vector<Var> all;
  for (auto v:vars) for (int j=0;j<v.size;j++){
   Var u;u.size=1;u.a[0]=v.a[j];u.b[0]=v.b[j];all.push_back(u);
  }
  for(int rep=0;rep<reps;rep++){
   for(auto &v:vars)score+=edit<false>(v,rng()%3);
   int bests=1000;vector<int> save;
   auto snapshot=[&](){
    save.clear();
    for(auto &u:all)save.push_back(col[u.a[0]][u.b[0]]);
   };
   auto rewindBest=[&](){
    for(int j=0;j<int(all.size());j++)score+=edit(all[j],save[j]);
   };
   for(int phase=0; phase<=12;phase++){
    if(phase){
      if(bests>12)break;
      rewindBest();
    }
    bool single=phase&&phase%3;
    auto &vv=single?all:vars;
    int steps=phase?H/3:H;
    for(int it=0;it<steps;it++){
     auto &v=vv[rng()%vv.size()];int old=col[v.a[0]][v.b[0]],c=(old+1+(rng()&1))%3;
     if(!single&&phase){
      for(int j=1;j<v.size;j++)if(col[v.a[j]][v.b[j]]!=(old+j)%3)goto skip;
     }
     {
      int d=edit(v,c);
      int stage=phase?int(75+it*130/steps):it*256/steps;
      if(d<=0||(d<40&&rng()<cuts[stage][single?d*3:d])){
       score+=d;
       if(score<bests){
        bests=score;
        if(bests<=12)snapshot();
        if(score<loc){
         loc=score;cerr<<pat<<" "<<rep<<" "<<phase<<" "<<it<<" "<<score<<endl;
         if(!score){for(int i=0;i<N;i++){for(int j=0;j<N;j++)cout<<(i==j?'-':char(48+col[i][j]));cout<<endl;}return 0;}
        }
       }
      }else edit<true>(v,old);
     }
     skip:;
    }
   }
  }
 }
 return 1;
}
