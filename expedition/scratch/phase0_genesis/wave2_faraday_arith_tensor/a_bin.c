#include <stdio.h>
#include <stdint.h>
#include <time.h>
#include <stdlib.h>
#include <string.h>
static int seen[1<<25];
int k,M,t,u,c,m;
int D(int x,int j){
 if(j>=3){
 unsigned w=x;
 w=((w&0x55555555)<<1)|((w>>1)&0x55555555);
 w=((w&0x33333333)<<2)|((w>>2)&0x33333333);
 w=((w&0x0f0f0f0f)<<4)|((w>>4)&0x0f0f0f0f);
 x=__builtin_bswap32(w)>>(32-k);
 }
 return j%3==0?((x<<1)&M)|(x>>(k-1)):j%3==2?(x>>1)|((x&1)<<(k-1)):x;
}
int f(int x){
int y=D(x,t);
return ((m?x:0)+(D(x,u)^((x^y^(x+y+c))>>1)))&M;
}
int main(int argc,char**argv){
t=atoi(argv[1]);u=atoi(argv[2]);c=atoi(argv[3]);m=atoi(argv[4]);
for(k=2;k<=atoi(argv[5]);k++){
M=(1<<k)-1;
memset(seen,0,4*(M+1));int freq[65536]={0},ma=0,ct=0,tail=0;
for(int x=0;x<=M;x++)if(!seen[x]){
int y=x,n=0;
while(!seen[y])seen[y]=1+x,y=f(y),n++;
if(seen[y]==x+1){int p=1;for(int z=f(y);z!=y;z=f(z))p++;
if(p>=65536)abort();
if(p>ma)ma=p;
freq[p]++;ct+=p;}
}
printf("%2d %8d:",k,ct);
for(int j=1;j<=ma;j++)if(freq[j])printf(" %d^%d",j,freq[j]);
puts("");
}
fprintf(stderr,"CPU %.6f\n",(double)clock()/CLOCKS_PER_SEC);
}
