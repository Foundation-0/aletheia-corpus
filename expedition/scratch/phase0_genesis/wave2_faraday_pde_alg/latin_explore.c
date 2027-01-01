#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define N 9
int n, L[N][N], col[N], ind[N][N], count, lim;
int rank(int m,int A[36][36]) {
 int p=10007,k=0;
 for(int i=0;i<m;i++){
  int j=k; while(j<m && !A[j][i]) j++;
  if(j==m)continue;
  if(j!=k) for(int a=i;a<m;a++){int t=A[k][a]; A[k][a]=A[j][a]; A[j][a]=t;}
  for(int l=k+1;l<m;l++) if(A[l][i])
    for(int a=m-1;a>=i;a--) A[l][a]=(A[l][a]*A[k][i]-A[k][a]*A[l][i])%p;
  k++;
 }
 return k;
}
void check(int v[N][N]){
 int m=n*(n-1)/2,D[36][36]={{0}},S[36][36]={{0}},cnt[10]={0};
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<j;k++) {
  int u=v[i][j],w=v[i][k];
  D[ind[j][k]][ind[u][w]]+=u>w?1:-1;
  S[ind[j][k]][ind[u][w]]++;
 }
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
  int b[N]={0},a=0; for(int k=0;k<n;k++) b[v[i][k]]=v[j][k]; 
  for(int k=0;k<n;k++) if(b[b[k]]==k)a++;
  cnt[a/2]++;
 }
 printf(" %d %d %d %d %d",rank(m,D),rank(m,S),cnt[1],cnt[2],cnt[3]);
}
void visit(){
 int b[N][N],c[N][N];
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){b[j][i]=L[i][j];c[L[i][j]][j]=i;}
 check(L);check(b);check(c);printf(" ");
 for(int i=0;i<n;i++)for(int j=0;j<n;j++) putchar('0'+L[i][j]);
 puts(""); if(++count==lim)exit(0);
}
void rec(int i,int j,int used){
 if(i==n)return visit();
 for(int bits= ((1<<n)-1)&~(col[j]|used);bits;bits&=bits-1){
   int b=bits&-bits;
   L[i][j]=__builtin_ctz(b); col[j]^=b;
   if(j==n-1)rec(i+1,1,1<<(i+1));else rec(i,j+1,used|b);
   col[j]^=b;
 }
}
int main(int argc,char**argv){
 n=atoi(argv[1]);lim=argc>2?atoi(argv[2]):-1;
 int r=0;
 for(int i=0;i<n;i++){ L[0][i]=L[i][0]=i;col[i]=1<<i; for(int j=0;j<i;j++)ind[i][j]=ind[j][i]=r++;}
 rec(1,1,2);
 fprintf(stderr,"%d %f\n",count,clock()*1./CLOCKS_PER_SEC);
}
