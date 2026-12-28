#include "learn.hpp"
#include "data.hpp"
#include "codec.hpp"
using namespace meridian;
void rtn(Real& w,int b) {
 double mx=0;
 for(double x:w) mx=std::max(std::abs(x),mx);
 double delta=mx/((1<<(b-1))-1);
 for(double& x:w) x=std::round(x/delta)*delta;
}
int main(){
 for(int seed=0;seed<10;++seed)for(int t=0;t<4;++t){
  Machine m(t); Corpus c(m,seed);
  auto f=train(m,seed,c.xs,c.ys,true);
  auto z=scores(m,f.w);
  std::cout<<seed<<" "<<t<<" kurt "<<std::setw(9)<<codec::kurtosis(f.w.embedding)<<" ";
  auto check=[&](Weights w) {
   auto s=scores(m,w);auto r=decode(m,s); double gamma=1e5,eps=0; int err=0;
   for(int u=0;u<m.v;++u) {
    err+=int(r[u]!=c.truth[u]);
    for(int j=0;j<m.k;++j) {
     int ix=u*m.k+j; eps=std::max(eps,std::abs(s[ix]-z[ix]));
     if(j!=c.truth[u]) gamma=std::min(gamma,s[u*m.k+c.truth[u]]-s[ix]);
    }
   }
   std::cout<<err<<"/"<<int(gamma*10)<<"/"<<int(eps*10)<<" ";
  };
  check(f.w);
  for(int b:{3,4}){
   auto w=f.w;rtn(w.embedding,b);rtn(w.head,b);check(w);
   for(bool vq:{false,true}) {
    w=f.w; w.embedding=codec::unpack(codec::pack(w.embedding,b,vq)); check(w); rtn(w.head,b); check(w);
   }
  }
  std::cout<<std::endl;
 }
}
