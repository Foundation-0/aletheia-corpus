#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <time.h>
#define N 2200000
static int seen[N],f[N];
int ix(int t,int i,int k){if(t>=3) i=k-1-i;return (i+t%3+k-1)%k;}
int main(void){
long long total=0,runs=0;
for(int b=2;b<=5;b+= b==2?1:2)
for(int t=0;t<6;t++)for(int u=0;u<6;u++)for(int s=1;s<=2;s++) for(int c=0;c<2;c++)for(int a=1;a<=2;a++)for(int m=0;m<2;m++){
int n=b;
for(int k=2;k<=(b==2?14:b==3?9:6);k++){
n*=b;
total+=n;runs++;
for(int x=0;x<n;x++){
int d[25],v[25],z=x,h=c;
for(int i=0;i<k;i++)d[i]=z%b,z/=b;
for(int i=0;i<k;i++){
int l=d[i]+d[ix(t,i,k)]+h;
h=(l>=b);
v[i]=(b+(a==1?d[ix(u,i,k)]:-d[ix(u,i,k)])+(s==1?h:-h))%b;
}
z=0;
for(int i=k-1;i>=0;i--)z=z*b+v[i];
f[x]=m?(z+x)%n:z;
seen[x]=0;
}
int cy=0,ne=0,max=0;
for(int x=0;x<n;x++)if(!seen[x]){
int y=x;
while(!seen[y])seen[y]=1+x,y=f[y];
if(seen[y]==x+1){int p=1;for(int z=f[y];z!=y;z=f[z])p++;if(max<p)max=p;ne+=p;cy++;}
}
printf("%d%d%d%d%d%d%d %d %d %d %d %d\n",b,t,u,s,c,a,m,k,n,cy,ne,max);
}
}
fprintf(stderr,"total %lld runs %lld CPU %.6f\n",total,runs,(double)clock()/CLOCKS_PER_SEC);
}
