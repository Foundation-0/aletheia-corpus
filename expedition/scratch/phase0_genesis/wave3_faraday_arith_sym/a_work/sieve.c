#define main oldmain
#include "scan.c"
#undef main
int shape[M][M],four[M][M];
int main(){
 init(2);int cnt=0,tot=0;
 for(int n=5;n<=199;n++)if(prep(n)){
 for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(i!=j){
 data r=walk(i,j,0);cnt++;tot+=n;
 if(r.four)four[i][j]++;
 if(r.one+r.four!=r.cycles)shape[i][j]++;
 }
 }
 int count=0;
 for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(i!=j && !shape[i][j] && four[i][j]){
 printf("%d %d [%d %d %d %d] [%d %d %d %d] %d\n",i,j,a[i],b[i],c[i],d[i],a[j],b[j],c[j],d[j],four[i][j]);count++;
 }
 printf("cases %d states %d hits %d\n",cnt,tot,count);
}
