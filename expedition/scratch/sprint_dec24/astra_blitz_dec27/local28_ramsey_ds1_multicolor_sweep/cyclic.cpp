#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <vector>
#include <string>
#include <fstream>
using namespace std;
using U=__uint128_t;
using L=uint64_t;
inline int pop(U v){return __builtin_popcountll(v)+__builtin_popcountll(v>>64);}
inline int ctz(U v){return L(v)?__builtin_ctzll(v):64+__builtin_ctzll(v>>64);}
inline U bit(int i){return U(1)<<i;}
#define LOOP(u,x) for(U q##u=(x),u;q##u&&((u=ctz(q##u)),true);q##u&=q##u-1)
int n,b,r,h,l,j,m,nn,ts;
int add(int x,int y){return ((x/b+y/b)%m)*b+(x%b+y%b)%b;}
int neg(int x){return ((m-x/b)%m)*b+(b-x%b)%b;}
U A[128],B[128],orbs[128],D[128][128],full;
long long calls,tries;
bool bad(U*g,U pool,U both,int k,int a){
 if(k==1){LOOP(u,pool){U e=both&g[u];if(a?(e&&(e&(e-1))):bool(e))return true;}return false;}
 LOOP(u,pool){
  U s=qu&g[u];if(s&&bad(g,s,both&g[u],k-1,a))return true;
 }
 return false;
}
int check(U*g,int k,int a){
 if(k==3&&!a){LOOP(u,g[0])if(g[u]&g[0])return 1;return 0;}
 return bad(g,g[0],g[0],k-2-a,a);
}
int gcd1(int a,int b){return b?gcd1(b,a%b):a;}
bool canonical(U s){
 for(int k=2;k<n/2+1;k++)if(gcd1(k,n)==1){
  LOOP(u,s){int v=int(u)*k%n;v=min(v,n-v);if(!(s&bit(v))){U rem=s&(bit(v)-1);if(!rem)return false;break;}}
 }
 return true;
}
bool go(int idx,int deg){
 calls++;
 if(deg>=l){
   tries++;
   for(int u=0;u<n;u++)B[u]=full^bit(u)^A[u];
   if(!check(B,h,j)){
    printf("FOUND %d %d %d %d %d n=%d b=%d d=%d ",r,ts,h,j,idx,n,b,deg);
    string name="runs/"+string(ts?"J":"K")+to_string(r)+string(j?"J":"K")+to_string(h)+"_"+to_string(n)+"_"+to_string(b);
    ofstream f(name);
    for(int i=0;i<n;i++){for(int t=0;t<n;t++)f<<(t==i?'x':(A[i]&bit(t)?'0':'1'));f<<'\n';}
    LOOP(u,A[0])printf("%d,",(int)u);
    puts("");fflush(stdout);return true;
   }
 }
 for(int i=idx;i<nn;i++){
   if(deg+2*(nn-i)<l)break;
   if(b==n&&!idx&&n%(i+1)!=0)continue;
   for(int u=0;u<n;u++)A[u]|=D[i][u];
   if(!check(A,r,ts)&&go(i+1,deg+pop(orbs[i])))return true;
   for(int u=0;u<n;u++)A[u]^=D[i][u];
 }
 return false;
}
int main(int argc,char**argv){
 n=atoi(argv[1]);b=atoi(argv[2]);m=n/b;full=bit(n)-1;
 r=atoi(argv[3]);ts=atoi(argv[4]);h=atoi(argv[5]);j=atoi(argv[6]);l=atoi(argv[7]);
 for(int i=1;i<n;i++)if(i<=neg(i)){
   orbs[nn]=bit(i)|bit(neg(i));
   for(int u=0;u<n;u++)D[nn][u]=bit(add(u,i))|bit(add(u,neg(i)));
   nn++;
 }
 go(0,0);
 printf("n %d b %d %d %d %d %d min %d calls %lld tries %lld\n",n,b,r,ts,h,j,l,calls,tries);
}
