#include "g.h"
B tmp;
bool clique(B cand,int need){
 if(!need)return true;
 each(i,cand){cand.reset(i);if(clique(cand&c[i],need-1)){tmp.set(i);return true;}}
 return false;
}
int main(){
 init();
 for(int t=198;t>=75;t--){
  ifstream f("best"+to_string(t));string g;
  while(f>>g){readg(g);calc();
   tmp.reset();if(clique(all,bnd[n+1]+1-m)){
    a[n].reset();each(i,tmp)add(i,n);n++;output();continue;
   }
   for(int i=0;i<n;i++)if(m-(int)a[i].count()>bnd[n-1]){cerr<<"delete "<<n<<" "<<i<<endl;break;}
  }
 }
}
