/* argv: seed. Max over weights of F=min cut cost, for random maximal triangle-free graphs n<=11, and max F with edge density (2e) <= .3197 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static double rnd(){return rand()/(RAND_MAX+1.0);}
static int n,adj[16];
static double F(double*x,double*rho){double e=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(adj[i]>>j&1)e+=x[i]*x[j];*rho=2*e;int side=0;double m=e,b=e;
 for(int g=1;g<1<<(n-1);g++){int v=__builtin_ctz(g);int s=(side>>v&1)?side:~side;double d=0;for(int a=adj[v];a;a&=a-1){int u=__builtin_ctz(a);d+=(s>>u&1)?x[u]:-x[u];}m-=x[v]*d;side^=1<<v;if(m<b)b=m;}return b;}
int main(int c,char**v){srand(atoi(v[1]));double B1=0,r1=0,B2=0,r2=0;int cnt=0;int T=atoi(v[2]);
 for(int t=0;t<T;t++){n=5+rand()%7;memset(adj,0,sizeof adj);int p[128],k=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)p[k++]=i*16+j;for(int i=k-1;i>0;i--){int j=rand()%(i+1),z=p[i];p[i]=p[j];p[j]=z;}
  for(int i=0;i<k;i++){int a=p[i]/16,b=p[i]%16;if(!(adj[a]&adj[b])&&rnd()<.97){adj[a]|=1<<b;adj[b]|=1<<a;}}
  for(int mode=0;mode<2;mode++){double x[16],y[16],s=0,rho;for(int i=0;i<n;i++)s+=x[i]=-log(rnd()+1e-9)+.3;for(int i=0;i<n;i++)x[i]/=s;double f=F(x,&rho);double o=f-(mode?3*fmax(0,rho-.3197):0);double st=.4;
   for(int it=0;it<1200;it++){s=0;for(int i=0;i<n;i++){y[i]=x[i]*exp(st*(rnd()-.5)*2);if(rnd()<.01)y[i]=.05*rnd();s+=y[i];}for(int i=0;i<n;i++)y[i]/=s;double q,ff=F(y,&q),oo=ff-(mode?3*fmax(0,q-.3197):0);if(oo>o){o=oo;f=ff;rho=q;memcpy(x,y,sizeof x);st=fmin(.6,st*1.2);}else st=fmax(1e-4,st*.985);}
   if(!mode&&f>B1){B1=f;r1=rho;}if(mode&&o>B2){B2=o;r2=rho;}}cnt++;}
 printf("seed %s graphs %d  maxF %.5f (1/%.3f) rho %.4f | in rho<=.3197: %.5f (1/%.3f) rho %.4f\n",v[1],cnt,B1,1/B1,r1,B2,1/B2,r2);}
