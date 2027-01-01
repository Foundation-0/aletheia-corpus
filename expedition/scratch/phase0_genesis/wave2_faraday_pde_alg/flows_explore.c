#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
int A[32],B[32],C[32],n,func;
int tab[3][3][256];
static inline int f(int x) {
  #define T(a) (tab[a][0][x&255]|tab[a][1][x>>8&255]|tab[a][2][x>>16])
  int a=T(0),b=T(1),c=T(2);
  switch(func) {
    case 0:return ((a&b)|((a|b)&~x));
    case 1:return ((a&x)|((a|x)&~b));
    case 2:return ((a&b)|((a|b)&~c));
    case 3:return (a&b)|((a|b)&c);
    case 4:return (a&~x)|(b&x);
    case 5:return (a&~b)|(b&x);
    case 6:return (a&~x)|(~b&x);
    case 7:return (a&~c)|(~b&c);
    case 8:return (a&~c)|(b&c);
  }
}
int hist[1000000],*dist;
void run(char *name,int m, int l) {
  int *p[3]={A,B,C};
  memset(tab,0,sizeof(tab));
  for(int k=0;k<3;k++) for(int i=0;i<n;i++)for(int v=0;v<256;v++)if(v>>(p[k][i]%8)&1)tab[k][p[k][i]/8][v]|=1<<i;
  int N=1<<n; dist=calloc(N,4);
  for(func=0;func<9;func++) {
    memset(hist,0,sizeof(hist)); memset(dist,0,4*N);
    int maxp=0,maxt=0,count=0;
    for(int i=0;i<N;i++) if(!dist[i]){
      int j=i,t=0;
      while(!dist[j]){dist[j]=--t;j=f(j);}
      int d=dist[j];
      if(d<0) {int P=d-t+1;hist[P]++;count+=P;if(P>maxp)maxp=P;
        for(int k=0;k<P;k++){dist[j]=1;j=f(j);}d=1;t+=P;}
      if(-t+d-1>maxt) maxt=-t+d-1;
      for(j=i;t<0;t++,j=f(j))dist[j]=d-t;
    }
    printf("%s %dx%d f%d t%d p%d # %d :",name,m,l,func,maxt,maxp,count);
    for(int p=1;p<=maxp;p++)if(hist[p])printf(" %dx%d",p,hist[p]);puts("");
  }free(dist);
}
int main(int argc,char**argv){for(int m=2;m<=8;m++)for(int l=2;l<=8;l++)if(m*l<=atoi(argv[1])){
 n=m*l;for(int i=0;i<n;i++){A[i]=i%m==m-1?i-m+1:i+1;B[i]=(i+m)%n;C[i]=(A[i]+m)%n;}
 run("tor",m,l);
}}
