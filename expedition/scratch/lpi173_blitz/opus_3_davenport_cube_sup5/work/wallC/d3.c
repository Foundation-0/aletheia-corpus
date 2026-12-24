// d3.c: exhaustive D3(m,n) = max length of a support-3 minimal zero-sum sequence (primitive positive circuit)
#include <stdio.h>
#include <stdlib.h>
static long g(long a,long b){if(a<0)a=-a;if(b<0)b=-b;while(b){long t=a%b;a=b;b=t;}return a;}
int main(int c,char**v){int m=atoi(v[1]),n=atoi(v[2]);int X[2000],Y[2000],N=0;
for(int x=-m;x<=m;x++)for(int y=-n;y<=n;y++)if(x||y){X[N]=x;Y[N]=y;N++;}
long best=0;
#pragma omp parallel for reduction(max:best) schedule(dynamic)
for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++){
 long a=(long)X[j]*Y[k]-(long)Y[j]*X[k], b=(long)X[k]*Y[i]-(long)Y[k]*X[i], cc=(long)X[i]*Y[j]-(long)Y[i]*X[j];
 if(!a||!b||!cc)continue; if(!((a>0&&b>0&&cc>0)||(a<0&&b<0&&cc<0)))continue;
 long L=(labs(a)+labs(b)+labs(cc))/g(g(a,b),cc); if(L>best)best=L;}
printf("%d %d %ld\n",m,n,best);}
