#include "learn.hpp"
#include "data.hpp"
#include "codec.hpp"
using namespace meridian;
int main(){
 for(int seed=0;seed<10;++seed)for(int t=0;t<4;++t){
  Machine m(t); Corpus c(m,seed);
  auto f=train(m,seed,c.xs,c.ys,true);
  auto z=scores(m,f.w); auto r=decode(m,z);
  double margin=1e5;
  std::cout<<seed<<" "<<t<<" loss "<<f.loss<<" errors ";
  for(int u=0;u<m.v;++u) {
   if(r[u]!=c.truth[u])std::cout<<u<<"("<<c.truth[u]<<"->"<<r[u]<<") ";
   for(int j=0;j<m.k;++j) if(j!=c.truth[u]) margin=std::min(margin,z[u*m.k+c.truth[u]]-z[u*m.k+j]);
  }
  std::cout<<" gamma "<<margin<<" kurt "<<codec::kurtosis(f.w.embedding)<<std::endl;
 }
}
