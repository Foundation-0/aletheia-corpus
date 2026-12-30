// Weight-five two-block CSS codes, all abelian factors of order <=38.
// Rows are orbit translates.  Unsigned 128-bit packing covers both blocks.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using V = __uint128_t;
using namespace std;
int top(V v) {
  auto hi=uint64_t(v>>64);
  return hi?127-__builtin_clzll(hi):63-__builtin_clzll(uint64_t(v));
}
struct Space {
  array<V,80> r{};
  int rank=0;
  bool add(V x){
    while(x){int i=top(x); if(!r[i]){r[i]=x;++rank;return true;} x^=r[i];}
    return false;
  }
};
int parity(V v){return __builtin_parityll(uint64_t(v)^uint64_t(v>>64));}
int plus_g[38][38], neg_g[38];
int run(const vector<int>& f,int m){
  for(int i=0;i<m;++i)for(int j=0;j<m;++j){
    int q=0,r=1;
    for(int t:f){q+=((i/r+j/r)%t)*r;r*=t;}
    plus_g[i][j]=q;
    if(!q)neg_g[i]=j;
  }
  int all=0,pos=0,high=0,best=0,survive=0;
  for(int a=1;a<m;++a){
    V orbit=0; int s=0,len=0;
    do{orbit|=V(1)<<s; s=plus_g[s][a];++len;}while(s);
    for(int b=1;b<m;++b)for(int c=b+1;c<m;++c){
      ++all;
      V x[38],z[38]; Space sx,sz;
      for(int i=0;i<m;++i){
        auto u=[&](int off){return V(1)<<plus_g[i][off];};
        x[i]=(u(0)|u(a))|((u(0)|u(b)|u(c))<<m);
        z[i]=(u(0)|u(neg_g[b])|u(neg_g[c]))|((u(0)|u(neg_g[a]))<<m);
        sx.add(x[i]);sz.add(z[i]);
      }
      // Translation invariance reduces all pairs of checks to one X row.
      for(int i=0;i<m;++i) if(parity(x[0]&z[i])||parity(x[i]&orbit))return 2;
      int k=2*m-sx.rank-sz.rank;
      best=max(best,k);
      if(!k)continue;
      ++pos;
      if(!sz.add(orbit))return 3; // a nontrivial Z logical of weight len
      if(k>=12){++high;if(len>=5)++survive;}
    }
  }
  string name="";
  for(int v:f)name+=(name.empty()?"":"x")+to_string(v);
  cout<<name<<','<<2*m<<','<<all<<','<<pos<<','<<best<<','<<high<<','<<survive<<'\n';
  return 0;
}
int grow(vector<int> f,int n,int first){
  if(n>=3){int rc=run(f,n); if(rc)return rc;}
  for(int i=first;i*n<=38;++i){
    auto v=f;v.push_back(i);
    int rc=grow(v,n*i,i);if(rc)return rc;
  }
  return 0;
}
int main(){
  cout<<"factors,n,normalized,positive_k,max_k,k_at_least_12,not_excluded_at_d5_k12\n";
  return grow({},1,2);
}
