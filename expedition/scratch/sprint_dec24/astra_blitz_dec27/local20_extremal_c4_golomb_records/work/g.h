#include<bits/stdc++.h>
using namespace std;
using B=bitset<256>;
const int N=256;
B a[N],c[N],all;
int n,m;
void readg(string g){
 n=(g[2]-63)*64+g[3]-63;m=0;all.reset();
 int k=0;
 for(int i=0;i<n;i++){
  a[i].reset();all.set(i);
  for(int j=0;j<i;j++,k++)if(((g[4+k/6]-63)>>(5-k%6))&1)
   a[i].set(j),a[j].set(i),m++;
 }
}
#define each(x,S) for(int x=(S)._Find_first();x<N;x=(S)._Find_next(x))
int freq[N],co[N][N];
void dfs(B cand,int d){
 freq[d]++;
 each(i,cand){cand.reset(i); dfs(cand&c[i],d+1);}
}
void calc(){
 for(int i=0;i<n;i++){ c[i]=all&~a[i];c[i].reset(i);each(j,a[i]) c[i]&=~a[j];}
}
string encode(){
 string g="~?";g+=(char)(63+n/64);g+=(char)(63+n%64); int h=0,k=0;
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
 h=2*h+a[i][j]; if(++k==6)g+=(char)(63+h),h=k=0;
 }
 if(k)g+=(char)(63+(h<<(6-k)));
 return g;
}
int bnd[N];
void init(){
 int i,e;ifstream f("bounds");while(f>>i>>e)bnd[i]=e;
}
void add(int i,int j){a[i].set(j);a[j].set(i);m++;}
void rem(int i,int j){a[i].reset(j);a[j].reset(i);m--;}
void output(){
 if(m>bnd[n]){cerr<<"FOUND "<<n<<" "<<m<<endl;bnd[n]=m; ofstream("win"+to_string(n)+"_"+to_string(m)+".g6")<<encode()<<"\n";}
}
