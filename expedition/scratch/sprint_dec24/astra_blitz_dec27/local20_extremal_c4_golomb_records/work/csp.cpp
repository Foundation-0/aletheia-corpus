#include "plus.h"
struct choice{
 Grid L; int ok[9],req[9],u[9],v[9];
};
vector<choice> cs[9];
void candidates(){
 initGraphs();
 for(int l=0;l<9;l++)for(auto L:allp){
  choice c={};c.L=L;
  for(int x=0;x<9;x++){
   auto R=shiftG(L,mul(l,x));U mask=encodeG(R);
   for(int s=0;s<12;s++){
    Grid P=leftG(s); if(mask&encodeG(P))continue;
    c.ok[x]|=1<<s;
    for(auto [u,v]:find4(P,R)){
     c.req[x]=1<<s;
     c.u[x]=u;
     for(int j=0;j<9;j++)if((v>>f(j,mul(l,x)))&1)c.v[x]|=1<<j;
    }
   }
   if(!c.req[x])break;
  }
  if(c.req[8])cs[l].push_back(c);
 }
}
using Arr=array<int,9>;
Arr act;
int cnt[10],best=0,best1=0;
void search(int l,int k,Arr mask){
 cnt[k]++;
 int w=0,b=0;for(int i=0;i<9;i++)if(act[i]>=0){
  int a=0;
  for(int j=0;j<9;j++)if(cs[i][act[i]].req[j]&mask[j])a|=1<<j;
  w|=a;b+=a>0;
 }
 int v=min(__builtin_popcount(w),b);
 if(k>best||v>best1){
  best=max(best,k);best1=max(best1,v);cout<<k<<" "<<v<<": ";for(int a:act)cout<<a<<" ";cout<<endl;
 }
 for(;l<9;l++){
  if(k==0&&l!=0)return;
  for(int id=0;id<(int)cs[l].size();id++){
   auto &c=cs[l][id];Arr newm;
   bool ok=1;
   for(int j=0;j<9;j++)if(!(newm[j]=mask[j]&c.ok[j])){ok=0;break;}
   if(ok){act[l]=id;search(l+1,k+1,newm);act[l]=-1;}
  }
 }
}
int main(){
 candidates(); Arr u;u.fill(4095);act.fill(-1);search(0,0,u);
 for(int i=0;i<=9;i++)cout<<cnt[i]<<endl;
}
