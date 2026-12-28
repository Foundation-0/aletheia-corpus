#include "opt.h"
const int special[9]={176,192,88,388,5,321,38,11,40};
void modify(){
 for(int k=0;k<18;k++){
  int s=k==0?3:(k<9?5:0);
  for(int i=0;i<9;i++)for(int j=0;j<i;j++){
   int u=k*9+i,v=k*9+j;
   if(a[u][v])rem(u,v);
   if(k==9 ? (special[i]>>j&1) : (bool)X[k][s][i][j])add(u,v);
  }
 }
}
int main(){
 initopt();
 for(int k=2;k<=9;k++){
  base(1,1);modify();
  for(int i=0;i<k;i++)a[n++].reset();
  for(int i:{3,8,82,85})add(162,i);
  for(int i=1;i<k;i++)for(int j=0;j<9;j++)if(a[9*i+j].count()==11)add(162+i,9*i+j);
  for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){
   if(i>=5||j>=5)continue;
   if(i+1==j||(i==0&&j==4))add(162+i,162+j);
  }
  if(k>5)add(162,167);
  if(k>6)add(167,168),add(164,168);
  if(k>7)add(165,169),add(167,169);
  if(k>8)add(166,170),add(168,170);
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)if((a[i]&a[j]).count()+a[i][j]>1){cerr<<n<<" "<<i<<" "<<j<<endl;throw 12;}
  ofstream("first"+to_string(n))<<encode()<<endl;
  cout<<n<<" "<<m<<endl;
 }
}
