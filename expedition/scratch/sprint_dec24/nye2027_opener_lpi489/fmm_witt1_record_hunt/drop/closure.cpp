#include <bits/stdc++.h>
#include <cassert>
using namespace std;
struct Space{
 unsigned base[25]={}; int rank=0;
 bool add(unsigned x){
  while(x){int p=__builtin_ctz(x);if(base[p])x^=base[p];else {base[p]=x;rank++;return true;}}
  return false;
 }
 bool merge(const Space& w){
    bool c=false;for(unsigned x:w.base)c|=add(x);return c;
 }
 bool overlap(const Space& w) const{
   if(rank+w.rank>25)return true;
   Space z=*this;
   for(unsigned x:w.base)if(x&&!z.add(x))return true;
   return false;
 }
};
using Vec=array<Space,3>;
int main(int argc,char**argv){
 for(int z=1;z<argc;z++){
   ifstream f(argv[z]);int r,t;f>>r>>t>>t>>t;
   vector<Vec> S(r);
   for(auto&a:S)for(auto&b:a){unsigned x;f>>x;b.add(x);}
   bool changed=true;int step=0;
   while(changed){
      changed=false;
      for(int i=0;i<r;i++)for(int j=0;j<i;j++)for(int t=0;t<3;t++)if(S[i][t].overlap(S[j][t]))for(int k=0;k<3;k++)if(k!=t){
        changed|=S[i][k].merge(S[j][k]);changed|=S[j][k].merge(S[i][k]);
      }
      step++;
   }
   cout<<argv[z]<<" closure in "<<step<<" steps\n";
   map<array<int,3>,int> ranks;
   for(auto&a:S)ranks[{a[0].rank,a[1].rank,a[2].rank}]++;
   for(auto [k,v]:ranks)cout<<k[0]<<"/"<<k[1]<<"/"<<k[2]<<":"<<v<<" ";cout<<endl;
 }
}
