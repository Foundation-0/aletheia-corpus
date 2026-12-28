#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <sstream>
#include <vector>
using namespace std;
using V=vector<int>;
V tris[1024],four,five,A;
int res[1024];
int card(int x){return popcount(unsigned(x));}
bool can(int x){for(int j:tris[x])if(res[j]<=0)return false;return true;}
void setb(int x,int d){for(int j:tris[x])res[j]+=d;}
int target;
bool extend(V& choices,int start,int n,int t){
 if(n==0){
  if(!t)return true;
  V left;for(int x:four)if(can(x))left.push_back(x);
  return extend(left,0,t,0);
 }
 int avail=0;
 for(int j=start;j<int(choices.size());j++)if(can(choices[j]))avail+=2;
 if(avail<n)return false;
 for(int j=start;j<int(choices.size());j++){
  int x=choices[j];if(!can(x))continue;
  setb(x,-1);A.push_back(x);
  if(extend(choices,j,n-1,t))return true;
  A.pop_back();setb(x,1);
 }
 return false;
}
bool drop(V& blocks,int at,int n,int f,int g){
 if(n==0){
  V left;for(int x:five)if(can(x))left.push_back(x);
  if(!extend(left,0,f,g))return false;
  return true;
 }
 for(int j=at;j<=int(blocks.size())-n;j++){
  int x=blocks[j];if(j>at&&x==blocks[j-1])continue;
  setb(x,1);A.erase(find(A.begin(),A.end(),x));
  if(drop(blocks,j+1,n-1,f,g))return true;
  setb(x,-1);A.push_back(x);
 }
 return false;
}
int main(){
 for(int i=1;i<1024;i++){
  for(int j=i;j;j=(j-1)&i)if(card(j)==3)tris[i].push_back(j);
  if(card(i)==4)four.push_back(i);
  if(card(i)==5)five.push_back(i);
 }
 string line;
 while(getline(cin,line)){
  istringstream in(line);
  int l,q,x;in>>l>>q;
  if(l!=2||q%2||q<4)continue;
  A.clear();fill(res,res+1024,2);V blocks;
  while(in>>x){A.push_back(x);setb(x,-1);if(card(x)==5)blocks.push_back(x);}
  sort(blocks.begin(),blocks.end());
  for(int b:{5,9})if(q-b==1){
   for(int k=max(2*(q-b),0);k<=6;k++){
    cerr<<q<<" "<<b<<" "<<k<<endl;
    if(drop(blocks,0,k,2*(b-q)+k,5*(q-b))){
     cout<<2<<" "<<b;for(auto y:A)cout<<" "<<y;cout<<endl;return 0;
    }
   }
  }
 }
}
