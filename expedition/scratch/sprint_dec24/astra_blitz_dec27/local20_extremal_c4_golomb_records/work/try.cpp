#include "g.h"
B tmp;
bool clique(B cand,int need){
 if(!need)return true;
 each(i,cand){cand.reset(i);if(clique(cand&c[i],need-1)){tmp.set(i);return true;}}
 return false;
}
using E=pair<int,int>;
vector<E> one[N][N];
bool improve(int i,int j,int need){
 if(c[i][j])return false;
 if((a[i]&a[j]).any()||a[i][j])return false;
 tmp.reset();
 if(clique(c[i]&c[j],need-2)){
  tmp.set(i);tmp.set(j);return true;
 }
 return false;
}
void extend(){
 a[n].reset();each(x,tmp)add(x,n);n++;output();
}
void run(){
 calc();
 int goal=bnd[n+1]+1-m;
 if(goal<2)return;
 vector<E> alive;
 for(int i=0;i<n;i++){
  for(int j=0;j<i;j++)if(!a[i][j]){
   int h=0,x=-1,y=-1;B t=a[i]&a[j];
   if(t.any()){x=t._Find_first();y=x;h++;}
   each(u,a[i]){
    auto z=a[u]&a[j];
    if(z.any()){
     if(h++)break;
     x=u;y=z._Find_first();
    }
   }
   if(h==0){add(i,j);output();rem(i,j);}
   if(h==1){
    for(E e:{E{i,x},E{x,y},E{y,j}}){
     if(e.first==e.second)continue;
     if(e.first>e.second)swap(e.first,e.second);
     auto&v=one[e.first][e.second];if(v.empty())alive.push_back(e);
     v.emplace_back(i,j);
    }
   }
  }
 }
 auto test=[&](){
 for(auto [u,v]:alive){
   rem(u,v);
   for(auto [i,j]:one[u][v]){
    add(i,j);
    for(auto [x,y]:one[u][v])if(!a[x][y]){
     bool ok=!(a[x]&a[y]).any();each(k,a[x]) if((a[y]&a[k]).any())ok=false;
     if(ok){add(x,y);output();rem(x,y);}
    }
    auto join=[&](int x,int y){c[x].set(y);c[y].set(x);};
    auto cut=[&](int x,int y){c[x].reset(y);c[y].reset(x);};
    vector<E> plus,minus;
    auto inc=[&](int x,int y){if(!a[x][y]&&x!=y&&!c[x][y]&&(a[x]&a[y]).none()){join(x,y);plus.emplace_back(x,y);}};
    auto dec=[&](int x,int y){if(c[x][y]){cut(x,y);minus.emplace_back(x,y);}};
    inc(u,v);each(k,a[u])inc(v,k);each(k,a[v])inc(u,k);
    dec(i,j);each(k,a[i])dec(k,j);each(k,a[j])dec(k,i);
    for(auto [x,y]:plus){
     tmp.reset();
     if(clique(c[x]&c[y],goal-2)){
      tmp.set(x);tmp.set(y);extend();return;
     }
    }
    for(auto [x,y]:plus)cut(x,y);
    for(auto [x,y]:minus)join(x,y);
    rem(i,j);
   }
   add(u,v);
 }
 };
 test();
 for(auto [u,v]:alive)one[u][v].clear();
}
int main(){
 init(); bnd[124]=630;bnd[198]=1167;
 for(int t=198;t>=75;t--){
  ifstream f("best"+to_string(t));string g;
  while(f>>g){readg(g);run();}
 }
}
