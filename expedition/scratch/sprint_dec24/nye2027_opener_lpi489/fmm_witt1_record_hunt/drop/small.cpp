#include <bits/stdc++.h>
#include <cassert>
using namespace std;
using T=array<int,3>;
using Move=array<int,3>;
int main(){
 vector<T> x;
 for(int i=0;i<2;i++)for(int j=0;j<2;j++)for(int k=0;k<2;k++)x.push_back({1<<(2*i+j),1<<(2*j+k),1<<(2*i+k)});
 mt19937 gen(489);
 int best=80;
 vector<Move> sol;
 for(int tr=0;tr<100000;tr++){
   auto v=x;vector<Move> p;
   for(int q=0;q<best;q++){
      Move list[500];int n=0;
      for(int i=0;i<8;i++)for(int j=0;j<i;j++){
        int c=0,t=0;
        for(int k=0;k<3;k++)if(v[i][k]==v[j][k]){c++;t=k;}
        if(c==2){best=q;sol=p;sol.push_back({i,j,-1});goto next;}
        if(c==1){list[n++]={i,j,t};list[n++]={j,i,t};}
      }
      if(!n)break;
      Move a=list[gen()%n];p.push_back(a);
      auto [i,j,t]=a;int b=(t+1)%3,c=(t+2)%3;
      v[i][b]^=v[j][b];v[j][c]^=v[i][c];
   }
   next:;
 }
 cout<<sol.size()<<endl;for(auto [i,j,k]:sol)cout<<i<<" "<<j<<" "<<k<<endl;
}
