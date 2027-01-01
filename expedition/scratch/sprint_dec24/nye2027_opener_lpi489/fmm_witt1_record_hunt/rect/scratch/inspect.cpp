#include <bits/stdc++.h>
#include <cassert>
using namespace std;
struct Basis{
 unsigned p[32]={};
 int rk=0;
 bool add(unsigned x){
 while(x){int t=31-__builtin_clz(x);if(p[t])x^=p[t];else{p[t]=x;rk++;return true;}}
 return false;
 }
 int meet(Basis b){
 int r=rk+b.rk;for(unsigned x:p)b.add(x);return r-b.rk;
 }
};
int main(int argc,char**argv){
 for(int a=1;a<argc;a++){
  ifstream in(argv[a]);int r,m,n,p;in>>r>>m>>n>>p;
  int ds[3][80];Basis b[3][80];
  for(int i=0;i<r;i++)for(int t=0;t<3;t++){unsigned x;in>>x;ds[t][i]=i;b[t][i].add(x);}
  int change=1;
  while(change){
   change=0;
   for(int t=0;t<3;t++)for(int i=0;i<r;i++)for(int j=0;j<i;j++){
    if(!b[t][ds[t][i]].meet(b[t][ds[t][j]]))continue;
    for(int w=0;w<3;w++)if(w!=t&&ds[w][i]!=ds[w][j]){
     int u=ds[w][i],v=ds[w][j];
     for(unsigned x:b[w][u].p)b[w][v].add(x);
     for(int k=0;k<r;k++)if(ds[w][k]==u)ds[w][k]=v;
     change++;
    }
   }
  }
  cout<<argv[a]<<" ";
  for(int t=0;t<3;t++){
   map<int,int> cnt;for(int i=0;i<r;i++)cnt[ds[t][i]]++;
   for(auto [i,c]:cnt)if(c>1)cout<<c<<"/"<<b[t][i].rk<<" ";
   cout<<"| ";
  }cout<<endl;
 }
}
