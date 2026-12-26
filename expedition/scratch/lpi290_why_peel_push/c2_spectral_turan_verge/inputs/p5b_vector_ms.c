/* argv: seed d omega trials nmax. Ascent on R=sum_{i~j}<xi,xj>_+^2/sum_{ij}<xi,xj>^2 over K_{omega+1}-free maximal graphs. d=3,omega=2 on C7 is a control that must exceed 1/2 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static double rnd(){return rand()/(RAND_MAX+1.0);}static double ga(){return sqrt(-2*log(rnd()+1e-300))*cos(2*M_PI*rnd());}
static int n,d,adj[20];
static int clq(int c,int s){if(!s)return 1;while(c){int v=__builtin_ctz(c);c&=c-1;if(clq(c&adj[v],s-1))return 1;}return 0;}
static double G(double x[][3],double g[][3]){double N=0,D=0,a[20][3]={{0}},b[20][3]={{0}};for(int i=0;i<n;i++)for(int j=0;j<n;j++){double p=0;for(int c=0;c<d;c++)p+=x[i][c]*x[j][c];D+=p*p;int e=(adj[i]>>j&1)&&p>0;if(e)N+=p*p;for(int c=0;c<d;c++){b[i][c]+=4*p*x[j][c];if(e)a[i][c]+=4*p*x[j][c];}}
 for(int i=0;i<n;i++)for(int c=0;c<d;c++)g[i][c]=(a[i][c]-N/D*b[i][c])/D;return N/D;}
int main(int ac,char**v){srand(atoi(v[1]));d=atoi(v[2]);int w=atoi(v[3]),T=atoi(v[4]),nm=atoi(v[5]);double B=0;int near=0;
 for(int t=0;t<T;t++){memset(adj,0,sizeof adj);if(t<40&&w==2){n=7;for(int i=0;i<7;i++)adj[i]=(1<<((i+1)%7))|(1<<((i+6)%7));}else{n=w+2+rand()%(nm-w-1);int p[400],k=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)p[k++]=i*32+j;for(int i=k-1;i>0;i--){int j=rand()%(i+1),z=p[i];p[i]=p[j];p[j]=z;}
   for(int i=0;i<k;i++){int a=p[i]/32,b=p[i]%32;if(!clq(adj[a]&adj[b],w-1)){adj[a]|=1<<b;adj[b]|=1<<a;}}}
  double x[20][3],y[20][3],g[20][3],h[20][3],s=.5;for(int i=0;i<n;i++)for(int c=0;c<d;c++)x[i][c]=ga();double R=G(x,g);
  for(int it=0;it<1500&&s>1e-10;it++){for(int i=0;i<n;i++)for(int c=0;c<d;c++)y[i][c]=x[i][c]+s*g[i][c];double q=G(y,h);if(q>R){R=q;memcpy(x,y,sizeof x);memcpy(g,h,sizeof g);s*=1.3;}else s*=.5;}
  if(R>B)B=R;}
 printf("d=%d omega=%d trials %d best %.9f vs %.9f %s\n",d,w,T,B,1-1./w,B>1-1./w+1e-8?"EXCEEDS":"ok");}
