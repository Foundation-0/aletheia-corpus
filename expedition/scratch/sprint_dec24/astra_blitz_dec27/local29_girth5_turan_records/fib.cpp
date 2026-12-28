#include <algorithm>
#include <iostream>
#include <vector>
#include <utility>
using namespace std;
int n, A[20],mx, cnt;
vector<pair<int,int>> edges,ans,curr;
int masks[20];
bool good(int x,int y){
 if((A[x] & A[y])) return false;
 for(int W=A[x];W;W=W&(W-1))if(A[__builtin_ctz(W)]&A[y])return false;
 return true;
}
void run(int i,int left){
 int s=curr.size(); if(s>mx)mx=s,ans=curr;
 if(mx>=left+s||mx==15+(n==11))return;
 while(i<(int)edges.size()){
   if(left+s<=mx)return;
   auto [x,y]=edges[i++]; --left;
   if(!good(x,y))continue;
   A[x]|=1<<y; A[y]|=1<<x;curr.push_back({x,y});
   run(i,left);
   curr.pop_back();A[x]^=1<<y;A[y]^=1<<x;
 }
}
int main(int argc,char**argv){n=atoi(argv[1]);
 for(int m=1;m<32;m++){
 if(__builtin_popcount(m)>3)continue;
 edges.clear();mx=0;
 for(int j=0;j<n;j++)for(int i=j+1;i<n;i++)
 if(m>>(min(i-j,n-i+j)-1)&1)edges.push_back({j,i});
 run(0,edges.size());cout<<m<<"  "<<mx<<"  ";for(auto [x,y]:ans)cout<<x<<"-"<<y<<" ";cout<<endl;
 }}
