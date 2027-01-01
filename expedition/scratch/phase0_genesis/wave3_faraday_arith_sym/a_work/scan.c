#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define M 512
#define P 2048
int p,chi[P],inv[P],a[M],b[M],c[M],d[M],k,f[M][P],v[P],sz[P],z[P],s[P];
int gcd(int x,int y){return y?gcd(y,x%y):x;}
void init(int t){
 for(int i=-t;i<=t;i++)for(int j=-t;j<=t;j++)for(int l=-t;l<=t;l++)for(int m=-t;m<=t;m++){
 if((i?i:j?j:l?l:m)<1)continue;
 int det=abs(i*m-j*l);
 if(!det||det>2)continue;
 a[k]=i;b[k]=j;c[k]=l;d[k]=m;k++;
 }
 fprintf(stderr,"n=%d\n",k);
}
int prep(int n){
 for(int j=2;j*j<=n;j++)if(n%j==0)return 0;
 p=n;inv[0]=0;inv[1]=1;for(int j=2;j<p;j++)inv[j]=p-(inv[p%j]*(p/j))%p;
 memset(chi,0,p*4);
 for(int j=1;j<p;j++)chi[j*j%p]=1;
 chi[0]=1;
 for(int i=0;i<k;i++)for(int j=0;j<p;j++)f[i][j]=(((a[i]*j+b[i]+p*3)*inv[(c[i]*j+d[i]+p*3)%p])%p);
 return 1;
}
typedef struct {int cycles,per,hi,lo,one,two,three,four; } data;
data walk(int i,int j,int x0){
 memset(v,0,p*4);data r={0};
 for(int x=0;x<p;x++){
 if(v[x])continue;
 int y=x,h=0;
 while(!v[y]){v[y]=x+1;sz[y]=h++;y=y?f[chi[y]?i:j][y]:x0;}
 if(v[y]==x+1){
 int t=h-sz[y];r.cycles++;r.per+=t;r.hi=t>r.hi?t:r.hi;
 r.one+=t==1;r.two+=t==2;r.three+=t==3;r.four+=t==4;
 }
 }
 return r;
}
int alive[M][M][4],pp[8],mx[M][M][4],first[M][M][4][8],slope[M][M][4][8],c0[M][M][4][8],s0[M][M][4][8];
int main(int argc,char**argv){
 init(atoi(argv[1]));int end=atoi(argv[2]);
 for(int n=5;n<=end;n++)if(prep(n)){
 int h=n%8;
 for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(i!=j)for(int t=0;t<4;t++){
 if(alive[i][j][t])continue;
 int x0=t==0?0:t==1?1:t==2?f[i][0]:f[j][0];
 if((t==2&&x0<2)||(t==3&&(x0<2||x0==f[i][0]))){alive[i][j][t]=1;continue;}
 data r=walk(i,j,x0);
 if(mx[i][j][t]<r.hi)mx[i][j][t]=r.hi;
 int *u=&first[i][j][t][h],*m=&slope[i][j][t][h],*w=&c0[i][j][t][h],*l=&s0[i][j][t][h];
 if(pp[h]==0){*u=r.per;*w=r.cycles;}
 else if(pp[h]==1){*m=(r.per-*u)*8/(p-s[h]);*l=(r.cycles-*w)*8/(p-s[h]);}
 if(pp[h]&&((r.per-*u)*8!=*m*(p-s[h])||(r.cycles-*w)*8!=*l*(p-s[h])))alive[i][j][t]=1;
 }
 if(!pp[h]++)s[h]=p;
 }
 for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(i!=j)for(int t=0;t<4;t++)if(!alive[i][j][t]){
 printf("%d %d %d [%d %d %d %d] [%d %d %d %d] %d",i,j,t,a[i],b[i],c[i],d[i],a[j],b[j],c[j],d[j],mx[i][j][t]);
 for(int h=1;h<=7;h+=2)printf(" %d/%d",slope[i][j][t][h],s0[i][j][t][h]);puts("");
 }
}
