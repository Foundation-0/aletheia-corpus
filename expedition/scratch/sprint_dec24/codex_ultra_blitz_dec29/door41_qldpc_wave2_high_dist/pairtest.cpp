#include <cstdint>
#include <algorithm>
using U=__uint128_t;
struct Vec{ U a=0; unsigned long long b=0;
 Vec operator^(Vec t)const{return {a^t.a,b^t.b};}
 bool any()const{return a||b;}
 int i()const{return a?((uint64_t)a?__builtin_ctzll(a):64+__builtin_ctzll(a>>64)):128+__builtin_ctzll(b);}
};
inline Vec unit(int i){return i<128?Vec{U(1)<<i,0}:Vec{0,1ull<<(i-128)};}
inline int weight(U a){return __builtin_popcountll(a)+__builtin_popcountll(a>>64);}
struct Scan{
  Vec basis[160],rows[120]; U col[160]={}; int maxdeg=0;
  Vec red(Vec y){while(y.any()){int i=y.i(); if(!basis[i].any())break;y=y^basis[i];}return y;}
  bool rec(int rem,Vec use,Vec forbid,U sy){
    if(!sy)return red(use).any();
    if(!rem||weight(sy)>rem*maxdeg)return false;
    int i=(uint64_t)sy?__builtin_ctzll(sy):64+__builtin_ctzll(sy>>64);
    Vec cand=rows[i];cand.a&=~forbid.a;cand.b&=~forbid.b;
    while(cand.any()){
      int q=cand.i(); Vec e=unit(q);cand=cand^e;forbid=forbid^e;
      if(rec(rem-1,use^e,forbid,sy^col[q]))return true;
    }
    return false;
  }
};
extern "C" int test(int n,int cap,int p,int q,int a,int b,int *mat){
 Scan scan;
 for(int i=0;i<a+b;i++){
   Vec x;
   for(int j=0;j<n;j++)if(*mat++){
     x=x^unit(j);
     if(i>=a)scan.col[j]^=U(1)<<(i-a);
   }
   if(i<a){x=scan.red(x);if(x.any())scan.basis[x.i()]=x;}
   else scan.rows[i-a]=x;
 }
 for(int i=0;i<n;i++)scan.maxdeg=std::max(scan.maxdeg,weight(scan.col[i]));
 if(p>=0){Vec u=unit(p)^unit(q);return scan.rec(cap-2,u,u,scan.col[p]^scan.col[q]);}
 Vec skip;
 for(int i=0;i<n;i++){skip=skip^unit(i);if(scan.rec(cap-1,unit(i),skip,scan.col[i]))return 1;}
 return 0;
}
