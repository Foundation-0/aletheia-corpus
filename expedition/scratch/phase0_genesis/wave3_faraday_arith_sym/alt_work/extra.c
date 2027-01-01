#include<stdio.h>
#include<string.h>
int k,A[6],s[10000],d[10000],t[10000],obs[2][100][5],N=56,p[200];
void compute(){
 int bound=A[0]*A[k-1],F=0,pf=9999,type=0;
 memset(s,0,(bound+1)*sizeof(int)); s[0]=1;
 for(int i=1;i<=bound;i++){
  for(int j=0;j<k&&A[j]<i;j++) s[i]|=s[i-A[j]];
  for(int j=0;j<k;j++) if(i==A[j]){if(s[i])return; s[i]=1;}
  if(!s[i]) F=i;
 }
 if(F>bound-A[0])return;
 for(int i=F;i;i--){
  d[i]=0;
  if(s[i])continue;
  d[i]=1;
  for(int j=0;j<k&&A[j]+i<=F;j++)if(d[i+A[j]]+1>d[i])d[i]=d[i+A[j]]+1;
  if(d[i]==1){pf=i;p[type++]=i;}
 }
 int g=0;for(int i=1;i<=F;i++)g+=!s[i]; int n=0,m=0,T=0,ob=0,nb=0;
 for(int i=0;i<type;i++)for(int j=i;j<type;j++)if(p[i]+p[j]<=F&&!s[p[i]+p[j]]){ob=1; printf("%d %d %d %d %d %d %d %d %d %d %d %d %d\n",k,A[0],A[1],A[2],A[3],F,type,p[0],p[1],p[2],p[i],p[j],2*g-F-type);}
 for(int i=F;i;i--){
 if(d[i]!=2)continue;
 for(int j=0;j<type;j++)if(i+p[j]<=F&&d[i+p[j]]>=2)nb++;
 }
 if(!obs[k-3][type][ob*2+!!nb]++&&ob!=!!nb)printf("counter <%d %d %d %d> type=%d pf=%d F=%d ob=%d nb=%d\n",A[0],A[1],A[2],A[3],type,pf,F,ob,nb);
}
void rec(int i,int b){if(i==k){compute();return;}for(A[i]=b;A[i]<=N;A[i]++)rec(i+1,A[i]+1);}
int main(){for(k=3;k<=4;k++)rec(0,k); for(int i=0;i<2;i++)for(int j=1;j<50;j++)if(obs[i][j][0]+obs[i][j][1]+obs[i][j][2]+obs[i][j][3])printf("%d,%d: %d %d %d %d\n",i+3,j,obs[i][j][0],obs[i][j][1],obs[i][j][2],obs[i][j][3]);}
