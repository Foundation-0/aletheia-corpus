// gcc -O3 miracle_w3b_diagonal.c && ./a.out
#include <assert.h>
#include <stdio.h>
#include <string.h>
enum {N=64};
int g[4],s[N*N+1],f[N],e,seen[5],pairs[5],diag[5][4];
void boxes(int x,int t){
 for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j)
 for(int h=0;h<4;h++)if(h!=i&&h!=j){
  int a=g[i],b=g[j],c=g[h],d=g[6-i-j-h];
  if((x+a)%b||(x+b)%c)continue;
  int k=(x+a)/b,l=(x+b)/c;
  for(int m=1;m*d<=x+c;m++)if((x+c-m*d)%a==0)
  for(int n=1;n*a<=x+d;n++)if((x+d-n*a)%b==0){
   int u=(x+c-m*d)/a,q=k-(x+d-n*a)/b;
   assert(q>0&&n>=u&&a==1+k+k*l+q*l*m&&t==2+(n>u));
   int top[3]={k*b,(k-1)*b+l*c,(q-1)*b+(l-1)*c+m*d};
   for(int z=0;z<3;z++)assert(s[top[z]]&&(top[z]<a||!s[top[z]-a]));
   return;
  }
 }
 assert(0);
}
void check(){
 int bound=g[0]*g[e-1],F=0,t=0;
 memset(s,0,(bound+1)*sizeof(int));s[0]=1;
 for(int i=1;i<=bound;i++){
  for(int j=0;j<e&&g[j]<=i;j++){
   if(g[j]==i&&s[i])return;
   s[i]|=s[i-g[j]];
  }
  if(!s[i])F=i;
 }
 if(F>bound-g[0])return;
 seen[e]++;
 for(int i=1;i<=F;i++)if(!s[i]){
  int j=0;while(j<e&&s[i+g[j]])j++;
  if(j==e)f[t++]=i;
 }
 for(int i=0;i<t;i++)for(int j=i;j<t&&f[i]+f[j]<=F;j++)if(!s[f[i]+f[j]]){
  assert(t<=3);
  if(i==j){diag[e][t]++;if(e==4)boxes(f[i],t);}
  else {assert(t==3&&f[i]+f[j]==F);pairs[e]++;}
 }
}
void rec(int i,int lo){
 if(i==e){check();return;}
 for(g[i]=lo;g[i]<=N-e+1+i;g[i]++)rec(i+1,g[i]+1);
}
int main(void){
 for(e=3;e<=4;e++){
  rec(0,e);
  printf("e=%d minimal=%d doubles(type2,type3)=(%d,%d) distinct=%d\n",e,seen[e],diag[e][2],diag[e][3],pairs[e]);
 }
}
