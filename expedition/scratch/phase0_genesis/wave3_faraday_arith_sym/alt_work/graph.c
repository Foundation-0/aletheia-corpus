#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
enum {N=68};
int a[5],k,seen[5],trip[5],duo[5],both[5],big[5],gen[5],h[100];
void check(){
 int m=a[0],d[N],r[N],in[N]={0},f[N],t=0;
 for(int i=1;i<m;i++)d[i]=N*N;
 d[0]=r[0]=0;
 for(int b=0,e=1;b!=e;b=(b+1)%N){
  int x=r[b];in[x]=0;
  for(int j=1;j<k;j++){
   int y=(x+a[j])%m,z=d[x]+a[j];
   if(d[y]>z){d[y]=z;if(!in[y]){r[e]=y; e=(e+1)%N; in[y]=1;}}
  }
 }
 if(d[1]==N*N)return;
 for(int i=1;i<k;i++){
   if(d[a[i]%m]<a[i])return;
   for(int j=1;j<i;j++)if(d[(a[i]-a[j])%m]==a[i]-a[j])return;
 }
 seen[k]++;
 for(int i=1;i<m;i++){
   int j=1;for(;j<k;j++)if(d[(i+a[j])%m]==d[i]+a[j])break;
   if(j==k)f[t++]=d[i]-m;
 }
 h[t]++;
 for(int i=0;i<t;i++)for(int j=i;j<t;j++){
  int z=f[i]+f[j]; if(d[z%m]<=z)continue;
  if(k==4){
  printf("%d,%d,%d,%d %d %d %d ",a[0],a[1],a[2],a[3],t,f[i],f[j]);
  for(int u=0;u<2;u++){
    int ff=u?f[j]:f[i];
    for(int ii=0;ii<k;ii++){
     int bits=0;for(int jj=0;jj<k;jj++){
      int w=ff+a[ii]-a[jj];if(w>=0&&d[w%m]<=w)bits|=1<<jj;
      }
     printf("%x",bits);
     }
    }
    printf("\n");
  }
  if(i==j)duo[k]++;else trip[k]++;
  if(t>3||(i!=j&&t!=3)){printf("BAD <%d,%d,%d,%d> type %d %d+%d\n",m,a[1],a[2],a[3],t,f[i],f[j]);exit(1);}
 }
}
void rec(int i,int lo){if(i==k)return check();for(a[i]=lo;a[i]<=N-k+1+i;a[i]++)rec(i+1,a[i]+1);}
int main(){for(k=3;k<=4;k++){rec(0,k);printf("%d: minimal=%d, doubles=%d triples=%d\n",k,seen[k],duo[k],trip[k]);} for(int i=1;i<40;i++)if(h[i])printf("type%d: %d\n",i,h[i]);}
