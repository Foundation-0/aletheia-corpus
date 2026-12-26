/* max over weights of the sparsest half. argv: seed og trials. og=5 control 1/50; 7: 1/98; 9: 1/162 conjectured */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static double rnd(){return rand()/(RAND_MAX+1.0);}
static int n,adj[16];static double W[1<<13],E[1<<13];
static double H(double*x){double b=1;W[0]=E[0]=0;for(int m=1;m<1<<n;m++){int v=__builtin_ctz(m),r=m&(m-1);W[m]=W[r]+x[v];double d=0;for(int a=adj[v]&r;a;a&=a-1)d+=x[__builtin_ctz(a)];E[m]=E[r]+x[v]*d;}
 for(int m=0;m<1<<n;m++)if(W[m]<=.5&&E[m]<b)for(int v=0;v<n;v++)if(!(m>>v&1)&&W[m]+x[v]>=.5-1e-12){double d=0;for(int a=adj[v]&m;a;a&=a-1)d+=x[__builtin_ctz(a)];double e=E[m]+(.5-W[m])*d;if(e<b)b=e;}return b;}
static int bad(int a,int b,int og){/* walk a..b of even length <= og-3 would make a short odd closed walk */int s=1<<a;for(int l=1;l<=og-3;l++){int t=0;for(int z=s;z;z&=z-1)t|=adj[__builtin_ctz(z)];s=t;if(l%2==0&&(s>>b&1))return 1;}return 0;}
int main(int c,char**v){srand(atoi(v[1]));int og=atoi(v[2]),T=atoi(v[3]);double B=0,bx[16];int bn=0,ba[16];double u[16];
 {n=og;for(int i=0;i<n;i++){adj[i]=(1<<((i+1)%n))|(1<<((i+n-1)%n));u[i]=1./n;}printf("C%d uniform 1/%.4f; ",og,1/H(u));}
 for(int t=0;t<T;t++){n=og+rand()%(12-og+1);if(t<3)n=og;memset(adj,0,sizeof adj);if(t<3)for(int i=0;i<n;i++)adj[i]=(1<<((i+1)%n))|(1<<((i+n-1)%n));else{int p[128],k=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)p[k++]=i*16+j;for(int i=k-1;i>0;i--){int j=rand()%(i+1),z=p[i];p[i]=p[j];p[j]=z;}
   /* seed with an odd cycle so the graph is not bipartite */for(int i=0;i<og;i++){adj[i]|=1<<((i+1)%og);adj[(i+1)%og]|=1<<i;}
   for(int i=0;i<k;i++){int a=p[i]/16,b=p[i]%16;if(!(adj[a]>>b&1)&&!bad(a,b,og)){adj[a]|=1<<b;adj[b]|=1<<a;}}}
  double x[16],y[16],s=0;for(int i=0;i<n;i++)s+=x[i]=1+.6*rnd()*(t>0);for(int i=0;i<n;i++)x[i]/=s;double f=H(x),st=.3;
  for(int it=0;it<700;it++){s=0;for(int i=0;i<n;i++){y[i]=x[i]*exp(st*(rnd()-.5)*2);if(rnd()<.01)y[i]=.05*rnd();s+=y[i];}for(int i=0;i<n;i++)y[i]/=s;double q=H(y);if(q>f){f=q;memcpy(x,y,sizeof x);st=fmin(.5,st*1.2);}else st=fmax(1e-4,st*.98);}
  if(f>B){B=f;bn=n;memcpy(bx,x,sizeof x);memcpy(ba,adj,sizeof adj);}}
 printf("seed %s og %d best 1/%.4f (target 1/%d) n=%d",v[1],og,1/B,2*og*og,bn);if(B>1./(2*og*og)+1e-7){printf(" VIOLATION x=");for(int i=0;i<bn;i++)printf("%.4f ",bx[i]);printf("adj=");for(int i=0;i<bn;i++)printf("%x ",ba[i]);}puts("");}
