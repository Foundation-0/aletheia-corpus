#include <algorithm>
#include <cstdio>
#include <vector>
#include <set>
using namespace std;
struct Search{
 int a[40],N=0,t[16],T=0,n=0,need=0;
 bool has[512]={};
 void put(int x){a[N++]=x;has[x]=true;}
 void back(int h){while(N>h)has[a[--N]]=false;}
 void close(){
 int h;
 do{
 h=N;
 for(int i=0;i<T;i++)if(!has[t[i]]){
 for(int j=0;j<N;j++)if(has[t[i]^a[j]]){put(t[i]);break;}
 }
 }while(N>h);
 }
 void init(int k,int x[15]){
 for(int i=0;i<k;i++)put(1<<i);
 n=k;for(int i=0;i<15;i++)if(!has[x[i]]&&find(t,t+T,x[i])==t+T)t[T++]=x[i];
 close();need=N<n+T;
 }
 bool search(int left,int target,int last=0,int bound=0){
 if(N==target)return true;
 if(!left)return false;
 int h=N;
 bool seen[512]={};
 for(int i=1;i<h;i++)for(int j=0;j<i;j++){
 int x=a[i]^a[j];
 if(has[x]||seen[x])continue;
 seen[x]=true;
 if(i<bound&&x<last)continue;
 if(left==1){
 bool ok=false;
 for(int r=0;r<T;r++)if(!has[t[r]]&&has[t[r]^x]){ok=true;break;}
 if(!ok)continue;
 }
 put(x);close();
 if(search(left-1,target+1,x,h))return true;
 back(h);
 }
 return false;
 }
 int cost(int r){
 for(int j=0;j<=r;j++)if(search(j,n+T))return j;
 return r+1;
 }
};
int main(int argc,char**argv){
 int maxcost=atoi(argv[1]);int l=0,ar[3][15];
 while(true){
 int nz=0;
 for(int i=0;i<15;i++)for(int j=0;j<3;j++){
 if(scanf("%d",&ar[j][i])!=1)return 0;
 nz+=__builtin_popcount(ar[j][i]);
 }
 l++;
 Search s[3];
 int c=6;for(int j=0;j<3;j++){s[j].init(j==2?9:6,ar[j]);c+=s[j].T;}
 int low=c+s[0].need+s[1].need+s[2].need;
 if(low>maxcost)continue;
 int cost[3];
 for(int j=0;j<3;j++){
 int more=s[j].cost(maxcost-c);
 cost[j]=s[j].T+more;c+=more;if(c>maxcost)break;
 }
 if(c<=maxcost){
 printf("%d %d %d %d %d %d",c,nz,l,cost[0],cost[1],cost[2]+6);
 for(auto &b:s){printf(" |");for(int i=b.n;i<b.N;i++)printf(" %d",b.a[i]);}puts("");fflush(stdout);}
 }
}
