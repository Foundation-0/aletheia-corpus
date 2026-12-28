#include <cstdio>
#include <vector>
#include <numeric>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <string>
using namespace std;
using U=uint64_t;
inline U bit(int i){return U(1)<<i;}
int n,s,t,m,b;long long calls=0;
U d[64][64],g[64],full;
template<int k> bool bad(U r,U* a,int v){
 for(int u=v;u>=k;--u){
  U w=r&a[u];if(__builtin_popcountll(w)<t)continue;
  if constexpr(k==1)return true;
  else if(bad<k-1>(w,a,u-1))return true;
 }
 return false;
}
bool test(U *a){
 if(s==3)return bad<2>(a[0],a,n-1);
 if(s==4)return bad<3>(a[0],a,n-1);
 return bad<4>(a[0],a,n-1);
}
bool go(int i,int deg){
 if(deg*2>n||deg*2<n-2){
   if(i==m)return false;
 }else{
  if(++calls&&test(g))return false;
  U h[64];for(int u=0;u<n;u++)h[u]=g[u]^full^bit(u);
  if(!test(h)){
   printf("FOUND %d %d %d %d\n",n,b,s,t);fflush(stdout);
   ofstream out("runs/bip"+to_string(s)+to_string(t)+"_"+to_string(n));
   for(int u=0;u<n;u++){for(int v=0;v<n;v++)out<<char(u==v?'x':(g[u]&bit(v)?'1':'0'));out<<'\n';}
   return true;
  }
  if(deg*2>=n-1)return false;
 }
 if(deg*2>=n||i>=m)return false;
 for(int j=i;j<m;j++){
  if((deg+2*(m-j))*2<n-2)break;
  if(b==n&&i==0&&n%(j+1))continue;
  for(int u=0;u<n;u++)g[u]^=d[j][u];
  if(go(j+1,deg+__builtin_popcountll(d[j][0])))return true;
  for(int u=0;u<n;u++)g[u]^=d[j][u];
 }
 return false;
}
int add(int i,int j){return (i%b+j%b)%b+b*((i/b+j/b)%(n/b));}
int main(int argc,char**argv){
 n=atoi(argv[1]);b=atoi(argv[2]);s=atoi(argv[3]);t=atoi(argv[4]);full=bit(n)-1;
 for(int i=1;i<n;i++)for(int j=i;j<n;j++)if(!add(i,j)){
  for(int u=0;u<n;u++)d[m][u]=bit(add(i,u))|bit(add(j,u));
  m++;
 }
 go(0,0);printf("checked %d %d %d %d %lld\n",n,b,s,t,calls);
}
