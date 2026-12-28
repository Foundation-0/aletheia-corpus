#include "core.h"
void show(B ss,int lim=5){
 each(i,ss)cout<<i<<",";cout<<" | ";
}
int main(){
 string g;int z=0;
 while(cin>>g){
 readg(g); if(n!=163)continue;
 for(int i=0;i<n;i++)if(a[i].count()==4){
 show(a[i]);cout<<endl;
 each(j,a[i])a[j].reset(i);
 a[i].reset();all.reset(i);calc();
 for(int j=0;j<n;j++)c[j].reset(i);
 }
 for(int i=0;i<n;i++)if(a[i].any()){B bb=all;each(j,a[i])bb&=~a[j];}
 B side;ifstream("side163")>>side;
 for(int s:{0,1}){
 B rem=all&(s?side:~side);while(rem.any()){
 int i=rem._Find_first();B x=rem;
 each(j,a[i])if(side[j]!=s)x&=~a[j];
 x.set(i); show(x);B low;each(j,x)if(a[j].count()==11)low.set(j);show(low); cout<<endl;
 rem&=~x;
 }
 }
 dfs(all,0);cout<<freq[4]<<endl;
 }
}
