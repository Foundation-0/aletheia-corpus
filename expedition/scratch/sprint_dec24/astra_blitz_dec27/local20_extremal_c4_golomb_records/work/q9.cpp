#include "g.h"
int f(int x,int y){return (x%3+ y%3)%3+3*((x/3+y/3)%3);}
int mul(int x,int y){return (x%3*(y%3)+9-x/3*(y/3))%3+3*((x/3*(y%3)+x%3*(y/3))%3);}
int neg(int x){return f(x,x);}
int g(int x,int y){return f(x,neg(y));}
int id(int s,int x,int y){return 81*s+9*x+y;}
void base(int l,int r){
 n=162;m=0;
 for(int i=0;i<n;i++)a[i].reset();
 for(int x=0;x<9;x++)for(int j=0;j<9;j++)for(int y=0;y<9;y++)
    add(id(0,x,y),id(1,j,g(y,mul(x,j))));
 for(int s:{0,1})for(int x=0;x<9;x++)for(int i=0;i<3;i++)for(int h:{1,2}){
  auto V=[&](int row,int col){return id(s,x,mul(s?4:1,(row%3)*3+col%3));};
  add(V(i,i),V(i,i+h));add(V(i+(s?r:l),i),V(i+(s?r:l)+h,i));
 }
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)if((a[i]&a[j]).count()+a[i][j]>1)throw 42;
}
int main(){
 init();
 for(int l:{1,2})for(int r:{1,2}){
  base(l,r);cout<<m<<" "<<l<<" "<<r<<endl;
  auto h=encode();ofstream("base"+to_string(l)+to_string(r))<<h<<endl;
  int d[N]={};
  for(int v=0;v<n;v++)if(a[v].count()==11){
   each(j,a[v])if(a[j].count()==11)d[v]++;
  }
  for(int v=0;v<n;v++)if(a[v].count()==11)cout<<d[v]<<" ";cout<<endl;
 }
}
