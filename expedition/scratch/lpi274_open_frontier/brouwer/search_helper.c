/* Non-certifying annealing helper. usage: search_helper n k mode seed seconds
   mode 0: any graph, 1: non-split graphs only. Prints gap and adjacency rows.
   Everything it reports is re-certified exactly by probe_brouwer_open.py */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <time.h>
static int n,k,mode; typedef struct{unsigned char a[24][24];}G;
static unsigned long long s; static double U(){s^=s<<13;s^=s>>7;s^=s<<17;return (s>>11)*(1.0/9007199254740992.0);}
static double gap(G*g){double M[24][24];double m=0;for(int i=0;i<n;i++){double d=0;for(int j=0;j<n;j++){M[i][j]=-(double)g->a[i][j];d+=g->a[i][j];}M[i][i]=d;m+=d/2;}
 for(int sw=0;sw<30;sw++){double off=0;for(int p=0;p<n;p++)for(int q=p+1;q<n;q++)off+=M[p][q]*M[p][q];if(off<1e-18)break;
  for(int p=0;p<n;p++)for(int q=p+1;q<n;q++){double x=M[p][q];if(fabs(x)<1e-13)continue;double th=(M[q][q]-M[p][p])/(2*x);double t=(th>=0?1:-1)/(fabs(th)+sqrt(th*th+1));double c=1/sqrt(t*t+1),z=t*c;
   for(int i=0;i<n;i++){double u=M[i][p],v=M[i][q];M[i][p]=c*u-z*v;M[i][q]=z*u+c*v;}
   for(int i=0;i<n;i++){double u=M[p][i],v=M[q][i];M[p][i]=c*u-z*v;M[q][i]=z*u+c*v;}}}
 double w[24];for(int i=0;i<n;i++)w[i]=M[i][i];double S=0;for(int r=0;r<k;r++){int b=0;for(int i=1;i<n;i++)if(w[i]>w[b])b=i;S+=w[b];w[b]=-1e9;}
 return m+k*(k+1)/2.0-S;}
static int split(G*g){int d[24];for(int i=0;i<n;i++){d[i]=0;for(int j=0;j<n;j++)d[i]+=g->a[i][j];}
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(d[j]>d[i]){int t=d[i];d[i]=d[j];d[j]=t;}
 int w=0;for(int i=0;i<n;i++)if(d[i]>=i)w++;int a=0,b=0;for(int i=0;i<n;i++)if(i<w)a+=d[i];else b+=d[i];return a==w*(w-1)+b;}
int main(int c,char**v){n=atoi(v[1]);k=atoi(v[2]);mode=atoi(v[3]);s=88172645463325252ULL^(atoll(v[4])*2654435761ULL);double T=atof(v[5]);clock_t t0=clock();
 G best;double bg=1e9;long its=0,rs=0;
 while((clock()-t0)/(double)CLOCKS_PER_SEC<T){G A;memset(&A,0,sizeof A);double p=.15+.6*U();for(int i=0;i<n;i++)for(int j=0;j<i;j++)A.a[i][j]=A.a[j][i]=U()<p;
  if(mode&&split(&A))continue;double g=gap(&A),t=1;rs++;
  for(int st=0;st<9000&&(clock()-t0)/(double)CLOCKS_PER_SEC<T;st++){t*=.999;if(t<1e-3)t=1e-3;its++;G B=A;int f=1+(int)(3*U()*U());while(f--){int i=n*U(),j=n*U();if(i!=j)B.a[i][j]=B.a[j][i]=!B.a[i][j];}
   if(mode&&split(&B))continue;double h=gap(&B);if(h<=g||U()<exp((g-h)/t)){A=B;g=h;}if(g<bg-1e-9){bg=g;best=A;}}}
 printf("%d %d %d %.9f %ld %ld ",n,k,mode,bg,its,rs);for(int i=0;i<n;i++){for(int j=0;j<i;j++)putchar('0'+best.a[i][j]);}puts("");}
