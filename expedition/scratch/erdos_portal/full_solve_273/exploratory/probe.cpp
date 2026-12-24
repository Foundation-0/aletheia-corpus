#include<bits/stdc++.h>
using namespace std;
using i64=long long;
using u128=__uint128_t;
i64 pw(i64 a,i64 b,i64 n=LLONG_MAX){
 i64 z=1;
 for(;b;b/=2,a=u128(a)*a%n)if(b%2)z=u128(z)*a%n;
 return z;
}
bool prime(i64 n){
 for(int p:{2,3,5,7,11,13,17,19,23,29,31,37,41})
  if(n%p==0)return n==p;
 if(n<2)return false;
 int r=__builtin_ctzll(n-1);
 for(int p:{2,325,9375,28178,450775,9780504,1795265022}){
  if(p%n==0)continue;
  i64 x=pw(p,(n-1)>>r,n);
  if(x==1||x==n-1)continue;
  int s=r;
  while(--s&&x!=n-1)x=u128(x)*x%n;
  if(x!=n-1)return false;
 }
 return true;
}
const i64 unit=1000000000000000;
int main(int argc,char**argv){
 vector<i64>D{1},W{unit}; vector<int> str;
 i64 tot=0;
 int ix=1;
 for(int p:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}){
  int a,t;
  if(ix>=argc)break;
  a=atoi(argv[ix++]);t=atoi(argv[ix++]);if(!a)continue;
  i64 pk=pw(p,a);
  int n=D.size();
  vector<i64>N(n);
  for(i64 r=p;r<=pk;r*=p)for(int j=0;j<n;++j){
    i64 m=r*D[j];if(m>=4&&m%2==0&&prime(m+1))N[j]+=pk/r;
  }
  for(int st:str)for(int j=0;j<n;j+=st){
    int block=j?min(st,n-j):0;
    if(j==0)continue;
    auto it=upper_bound(str.begin(),str.end(),st);int k=it==str.end()?n:*it;
    if(j%k==0)continue;
    for(int i=j;i<j+block;++i)N[i]+=N[i-st];
  }
  cout<<p<<" "<<n<<" :";
  for(int s=0;s<p;s++){
   u128 v=0;
   for(int j=0;j<n;++j)v+=u128(W[j])*max(0LL,N[j]-pk/p*s);
   i64 cost=v/(pk/p*(p-s));
   if(t==s)tot+=cost;
   cout<<" "<<cost/10000000;
  }
  cout<<" t="<<t<<" total="<<tot/10000000<<endl;
  str.push_back(n);
  D.resize(n*(a+1));W.resize(n*(a+1));
  for(int j=0;j<n;++j){
   for(i64 e=1,r=p;e<=a;++e,r*=p){
    D[j+e*n]=D[j]*r;
    W[j+e*n]=u128(W[j])*(e==a?p:p-1)/r/(p-t);
   }
   W[j]=W[j]*(p-t-1)/(p-t);
  }
 }
}
