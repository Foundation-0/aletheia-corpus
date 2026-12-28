#include "opt.h"
int main(){
 initopt();vector<pair<int,int>> ed;
 for(int i=0;i<9;i++)for(int j=0;j<i;j++)if(i/3==j/3||i%3==j%3)ed.emplace_back(i,j);
 int best[512]={}; int num=0;
 for(int m=0;m<(1<<18);m++){
  int nb[9]={};bool good=true;
  for(int k=0;k<18;k++)if(m>>k&1){
   auto [i,j]=ed[k];
   if(nb[i]&nb[j]){good=false;break;}
   for(int x=0;x<9;x++)if(nb[i]>>x&1)if(nb[x]&nb[j])good=false;
   if(!good)break;
   nb[i]|=1<<j;nb[j]|=1<<i;
  }
  if(!good)continue;
  num++;
  for(int z=0;z<512;z++){int cost=0;for(int i=0;i<9;i++)if(!(z>>i&1))cost+=__builtin_popcount(nb[i]&~z);best[z]=max(best[z],cost/2);}
 }
 int cnt=0;for(int z=0;z<512;z++)if(best[z]>opt[0][z]){
  if(cnt<15)cout<<z<<" "<<best[z]<<" "<<opt[0][z]<<endl;
  cnt++;
 }
 cout<<"valid "<<num<<" changed "<<cnt<<endl;
}
