#include "csp.h"
int main(){
 candidates();
 map<pair<int,int>,int> num;
 for(int i=0;i<(int)cs[0].size();i++){
  auto &c=cs[0][i];int cnt=0;
  for(int z=0;z<12;z++)if(c.ok[0]>>z&1){
   auto P=leftG(z);int low=0;
   for(int t=0;t<9;t++)if(__builtin_popcount(P[t])==2)low|=1<<t;
   if(!(low&c.v[0]))cnt++;
  }
  if(cnt&&!num[{__builtin_popcount(c.ok[0]),cnt}]) cout<<i<<" "<<c.ok[0]<<" "<<c.req[0]<<" "<<c.u[0]<<" "<<c.v[0]<<endl;
  num[{__builtin_popcount(c.ok[0]),cnt}]++;
 }
 for(auto[k,v]:num)cout<<k.first<<" "<<k.second<<" "<<v<<endl;
}
