#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64; typedef array<u64,4> B256;
struct Sub{int d,rb,rc,avg;vector<int> b;B256 m;};
int main(int argc,char**argv){
  ifstream f(argv[1]); string line; vector<Sub> subs; map<B256,int> idx;
  while(getline(f,line)){istringstream is(line);Sub s;is>>s.d>>s.rb>>s.rc>>s.avg;int x;while(is>>x)s.b.push_back(x);
    B256 m={1,0,0,0};for(int y:s.b){B256 nm=m;for(int e=0;e<256;e++)if(m[e>>6]>>(e&63)&1){int g=e^y;nm[g>>6]|=1ULL<<(g&63);}m=nm;}
    s.m=m; idx[m]=subs.size(); subs.push_back(s);}
  vector<int> F(subs.size());
  for(size_t i=0;i<subs.size();i++){auto&s=subs[i]; int d=s.d;
    int l=max(s.rb,s.rc); int av=(s.avg+(1<<(d-1))-1)>>(d-1); l=max(l,av);
    if(d>1){
      // elements
      vector<int> el; for(int e=1;e<256;e++) if(s.m[e>>6]>>(e&63)&1) el.push_back(e);
      // hyperplanes of W: for each functional phi on W (given by values on basis), H = ker
      // enumerate functionals via mask over basis (1..2^d-1)
      vector<int> hyp; vector<B256> hm;
      for(int ph=1;ph<(1<<d);ph++){B256 m={0,0,0,0};
        // element e = combination of basis with coeffs c ; phi(e)=parity(c&ph)
        for(int c=0;c<(1<<d);c++){int e=0;for(int t=0;t<d;t++)if(c>>t&1)e^=s.b[t]; if(!__builtin_parity(c&ph)) m[e>>6]|=1ULL<<(e&63);}
        hm.push_back(m); hyp.push_back(F[idx.at(m)]);}
      int best=0;
      for(int x0:el){int mn=1000;for(size_t h=0;h<hm.size();h++) if(!(hm[h][x0>>6]>>(x0&63)&1)) mn=min(mn,hyp[h]+1); best=max(best,mn);}
      l=max(l,best);}
    F[i]=l;}
  map<pair<int,int>,int> cnt; for(size_t i=0;i<subs.size();i++) cnt[{subs[i].d,F[i]}]++;
  for(auto&[k,v]:cnt) printf("d=%d f=%d : %d\n",k.first,k.second,v);
}
