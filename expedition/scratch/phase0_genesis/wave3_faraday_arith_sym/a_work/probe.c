#include <stdio.h>
#define MAX 2000010
int inv[MAX],sq[MAX],seen[MAX],idx[MAX];
int main(){
 for(int p=5;p<MAX;p++){
 int j;for(j=2;j*j<=p;j++)if(!(p%j))break;if(j*j<=p)continue;
 inv[1]=1;inv[p]=0;
 for(j=2;j<p;j++)inv[j]=p-((long long)inv[p%j]*(p/j))%p;
 for(j=1;j<p;j++)sq[(long long)j*j%p]=p;
 int bad=0,count=0;
 for(j=1;j<p;j++)if(seen[j]!=p){
 int x=j,k=0;
 while(x && seen[x]!=p){seen[x]=p;idx[x]=k++;x=sq[x]==p?(2*inv[x+1])%p:(long long)x*inv[(p+2-x)%p]%p;}
 if(x&&idx[x]>=0) {
 int t=k-idx[x];count+=t==4;bad+=t!=1&&t!=4;
 if(t!=1&&t!=4)printf("!!! %d %d %d\n",p,x,t);
 }
 x=j;while(x && idx[x]>=0){idx[x]=-1;x=sq[x]==p?(2*inv[x+1])%p:(long long)x*inv[(p+2-x)%p]%p;}
 }
 if(p<100||bad)printf("prime %d %d %d\n",p,count,bad);
 if(bad||p>30000)break;
 }
}
