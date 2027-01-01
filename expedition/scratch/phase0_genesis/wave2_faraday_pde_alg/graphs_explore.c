#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define B(x) __builtin_popcount(x)
#define FOR(i,a) for(unsigned int s##i=(a), i; s##i && (i=__builtin_ctz(s##i),1); s##i&=s##i-1)
#define M 44
#define W 16
int n,sub,mask,k,d,maxf,minf,t,b,h,card;
unsigned a[M]; int ids[M][M]; 
typedef struct { uint64_t bits[W]; } Vec;
Vec base[M*(M-1)/2];int used[M*(M-1)/2];
int betti(){
 int ne=0;for(int i=0;i<n;i++) FOR(j,a[i])if(i<j)ids[i][j]=ne++;
 int r=ne-n+1;memset(used,0,sizeof(used));
 for(int i=0;i<n;i++) FOR(j,a[i])if(i<j)FOR(l,a[i]&a[j])if(j<l){
   Vec v={{0}}; int p=ids[i][j],q=ids[i][l],z=ids[j][l];
   v.bits[p>>6]^=1ull<<(p&63);v.bits[q>>6]^=1ull<<(q&63);v.bits[z>>6]^=1ull<<(z&63);
   for(int x=z>>6;x>=0;x--)while(v.bits[x]){
     int w=63-__builtin_clzll(v.bits[x])+(x<<6);
     if(!used[w]){ used[w]=1;base[w]=v;--r;goto out;}
     for(int y=0;y<=x;y++)v.bits[y]^=base[w].bits[y];
   } out: ;
 } return r;
}
int main(int argc,char **argv){
 clock_t start=clock();
 int maxn=argc>1?atoi(argv[1]):24;
 for(n=3;n<=maxn;n++){
 mask=(1u<<n)-1;
 for(int u=1;u<(1<<(n/2));u++){
  sub=0;for(int i=1;i<=n/2;i++)if(u>>(i-1)&1)sub|=(1<<i)|(1<<(n-i));
  d=B(sub);for(int i=0;i<n;i++)a[i]=((sub<<i)|(sub>>(n-i)))&mask;
  unsigned seen=1,open=1;while(open){int i=__builtin_ctz(open);open=(open|a[i])&~seen; seen|=a[i];}
  if(seen!=mask) continue;
  maxf=-99;minf=99;t=0;FOR(i,sub){int z=B(sub&a[i]);t+=z;z=4-2*d+3*z;if(z>maxf)maxf=z;if(z<minf)minf=z;}
  b=betti();card++;
  printf("%d %d %d %d %d %d %d\n",n,u,d,t,minf,maxf,b);
 }}
 fprintf(stderr,"%d in %.6fs\n",card,(double)(clock()-start)/CLOCKS_PER_SEC);
}
