#include <stdio.h>
#include <stdlib.h>
int r[9],m[9],n[9],u[9],sz,b,ninv,nb,ny,nu;
int ybe(){
for(int k=0;k<27;k++){
 int x=k/9,y=k/3%3,z=k%3;
 int s=r[3*x+y],t=r[3*(s%3)+z],v=r[s/3*3+t/3];
 int a=r[3*y+z],b=r[3*x+a/3],c=r[3*(b%3)+a%3];
 if(3*v+t%3!=9*(b/3)+c)return 0;
}
return 1;}
int canonical(){
int p[3];
for(p[0]=0;p[0]<3;p[0]++)for(p[1]=0;p[1]<3;p[1]++)if(p[1]!=p[0]){
 p[2]=3-p[0]-p[1];
 for(int t=0;t<2;t++){
  int c[9];
  for(int i=0;i<9;i++) c[i]=t?3*p[i%3]+p[i/3]:3*p[i/3]+p[i%3];
  for(int i=0;i<9;i++) {
   int j=0;while(c[j]!=i)j++;
   if(r[i]<c[r[j]])break;
   if(r[i]>c[r[j]])return 0;
  }
 }
}
return 1;}
void f(int i,int bits){
 if(i==9){
  if(!ybe())return;
  ny++;
  if(bits==511)return;
  nb++;
  if(!canonical())return;
  nu++;
  for(int i=0;i<9;i++) printf("%d",r[i]);
  printf(" %d\n",__builtin_popcount(bits));
  return;
 }
 for(int j=0;j<9;j++){r[i]=j;f(i+1,bits|(1<<j));}
}
int main(){f(0,0);fprintf(stderr,"ybe %d nonbij %d orbits %d\n",ny,nb,nu);}
