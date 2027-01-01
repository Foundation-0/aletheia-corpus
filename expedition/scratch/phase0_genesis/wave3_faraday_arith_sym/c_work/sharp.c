#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int r[9]={0,0,6,3,4,7,2,5,8},obs[16][16];
int layer(int x,int M){
 int h=0;
 for(int k=1;k<M;k*=9,x/=9)h+=k*r[x%9];
 return h/3+h%3*(M/3);
}
int main(){
 for(int m=1,M=9;m<=7;m++,M*=9){
 memset(obs,0,sizeof obs);
 for(int x=0;x<M;x++){
  int a=0,b=0,z=0,t=0;
  for(int k=x,q=0;q<m;q++,k/=9)a+=k/3%3!=2,b+=k%3!=2,z+=(k/3%3==0)+(k%3==0);
  if(!a||!b||!z||z==a+b)continue;
  int h=x;
  while(1){
    h=layer(h,M);t++;
    z=0;for(int k=h,q=0;q<m;q++,k/=9) z+=(k/3%3==0)+(k%3==0);
    if(z==a+b)break;
    if(t>100){printf("problem m=%d x=%d\n",m,x);return 1;}
  }
  if(t>obs[a][b])obs[a][b]=t;
 }
 for(int a=1;a<=m;a++)for(int b=1;b<=m;b++){
  int n=a-1, h=m+(m-a+1)+n/b*m+n%b+(n%b?m-b:0);
  if(obs[a][b]!=h)printf("m=%d a=%d b=%d obs=%d h=%d\n",m,a,b,obs[a][b],h);
 }
 }
}
