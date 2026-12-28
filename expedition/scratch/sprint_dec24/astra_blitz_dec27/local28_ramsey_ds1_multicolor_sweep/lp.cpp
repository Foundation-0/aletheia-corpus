#include <cstdio>
#include <cmath>
#include <cstdint>
#include <algorithm>
using namespace std;
long long w[19],low;int S[18]={1,2,3,4,5,6,7,8,29,30,31,32,33,34,35,36,18,19};
int sol[18],cost[1<<18],ds[18][18];
long long W[1<<18];
void go(int a,int b,int c,int i,long long cur){
 if(cur>=low)return;
 if(i==18){low=cur;for(int u=0;u<18;u++)sol[u]=(a>>u&1)+2*(b>>u&1);return;}
 int x=1<<i;
 go(a|x,b,c,i+1,cur+W[a|x]);
 if(a)go(a,b|x,c,i+1,cur+W[b|x]);
 if(b)go(a,b,c|x,i+1,cur+W[c|x]);
}
int main(){
 for(int i=0;i<18;i++)for(int j=0;j<i;j++)ds[i][j]=min(abs(S[i]-S[j]),37-abs(S[i]-S[j]));
 for(int j=1;j<=18;j++)w[j]=100;
 for(int z=0;z<300;z++){
  long long cap=0;for(int j=1;j<=18;j++)cap+=3*w[j];
  for(int i=0;i<18;i++)for(int y=0;y<1<<i;y++){
   int j=__builtin_ctz(y|1<<i);
   W[y|1<<i]=y?W[(y&(y-1))|1<<i]+w[ds[i][j]]:0;
  }
  low=1e14;go(0,0,0,0,0);
  int f[19]={};
  for(int i=0;i<18;i++)for(int j=0;j<i;j++)if(sol[i]==sol[j])f[ds[i][j]]++;
  printf("%d %lld / %lld ",z,low,cap);for(int j=1;j<=18;j++)printf("%lld,",w[j]);printf(" -> ");for(int j=1;j<=18;j++)printf("%d,",f[j]);puts("");fflush(stdout);
  if(low>cap||!cap)break;
  for(int j=1;j<=18;j++)w[j]=max(0LL,w[j]+(f[j]-3)*3);
 }
}
