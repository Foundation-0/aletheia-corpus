/* direct: weighted graphs, sum of squares of l largest positive eigenvalues / (2m) vs 1-1/omega. argv seed l omega trials nmax */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static double rnd(){return rand()/(RAND_MAX+1.0);}static int n,adj[20];
static int clq(int c,int s){if(!s)return 1;while(c){int v=__builtin_ctz(c);c&=c-1;if(clq(c&adj[v],s-1))return 1;}return 0;}
static double val(double*w,int l){double a[16][16],m=0;for(int i=0;i<n;i++)for(int j=0;j<n;j++){a[i][j]=(adj[i]>>j&1)?sqrt(w[i]*w[j]):0;m+=a[i][j]*a[i][j];}
 for(int s=0;s<12;s++){double off=0;for(int p=0;p<n;p++)for(int q=p+1;q<n;q++){off+=a[p][q]*a[p][q];if(fabs(a[p][q])<1e-14)continue;double t=(a[q][q]-a[p][p])/(2*a[p][q]);t=(t>=0?1:-1)/(fabs(t)+sqrt(t*t+1));double c=1/sqrt(t*t+1),z=t*c;for(int k=0;k<n;k++){double x=a[k][p],y=a[k][q];a[k][p]=c*x-z*y;a[k][q]=z*x+c*y;}for(int k=0;k<n;k++){double x=a[p][k],y=a[q][k];a[p][k]=c*x-z*y;a[q][k]=z*x+c*y;}}if(off<1e-18)break;}
 double e[16];for(int i=0;i<n;i++)e[i]=a[i][i];double r=0;for(int k=0;k<l;k++){int b=-1;for(int i=0;i<n;i++)if(e[i]>0&&(b<0||e[i]>e[b]))b=i;if(b<0)break;r+=e[b]*e[b];e[b]=-1;}return r/m;}
int main(int c,char**v){srand(atoi(v[1]));int l=atoi(v[2]),w=atoi(v[3]),T=atoi(v[4]),nm=atoi(v[5]);double B=0,bx[16];int bn=0,ba[16];
 for(int t=0;t<T;t++){memset(adj,0,sizeof adj);if(w==2&&t<20){n=7;for(int i=0;i<7;i++)adj[i]=(1<<((i+1)%7))|(1<<((i+6)%7));}else if(w==3&&t<20){n=8;for(int i=0;i<7;i++)adj[i]=(1<<((i+1)%7))|(1<<((i+6)%7))|128;adj[7]=127;}else{n=w+2+rand()%(nm-w-1);int p[400],k=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)p[k++]=i*32+j;for(int i=k-1;i>0;i--){int j=rand()%(i+1),z=p[i];p[i]=p[j];p[j]=z;}
  for(int i=0;i<k;i++){int a=p[i]/32,b=p[i]%32;if(rnd()<.95&&!clq(adj[a]&adj[b],w-1)){adj[a]|=1<<b;adj[b]|=1<<a;}}}
  double x[16],y[16];for(int i=0;i<n;i++)x[i]=1+(t%20?rnd():0);double f=val(x,l),st=.5;for(int it=0;it<500;it++){for(int i=0;i<n;i++)y[i]=x[i]*exp(st*(rnd()-.5)*2);double q=val(y,l);if(q>f){f=q;memcpy(x,y,sizeof x);st=fmin(1,st*1.2);}else st=fmax(1e-4,st*.98);}
  if(f>B){B=f;bn=n;memcpy(bx,x,sizeof x);memcpy(ba,adj,sizeof ba);}}
 printf("l=%d omega=%d trials %d best %.8f vs %.8f %s",l,w,T,B,1-1./w,B>1-1./w+1e-7?"EXCEEDS":"ok");if(B>1-1./w+1e-7){printf(" w=");for(int i=0;i<bn;i++)printf("%.3f ",bx[i]);printf("adj=");for(int i=0;i<bn;i++)printf("%x ",ba[i]);}puts("");}
