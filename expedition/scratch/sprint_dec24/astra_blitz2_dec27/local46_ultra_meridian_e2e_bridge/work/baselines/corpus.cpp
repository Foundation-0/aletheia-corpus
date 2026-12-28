#include "baselines.hpp"
#include "data.hpp"
#include <iostream>
int main() {
    using namespace meridian;
    for (int t=0;t<4;t++) {
      Machine m(t); Corpus set(m,0);
      for(bool a:{false,true}) {
        base::Net net(t,m.v,m.params(),a,17);
        double e=net.check(set.xs[0],set.ys[0]);
        double loss=net.train(set.xs,set.ys);
        int acc=0, eval=0;
        for (int j=0;j<200;j++) {
          acc += net.predict(set.xs[j])==set.ys[j];
          auto x=set.random(16);
          eval += net.predict(x)==set.answer(x);
        }
        std::cout<<t<<" "<<a<<" fd "<<e<<" loss "<<loss<<" train "<<acc<<" test "<<eval<<std::endl;
      }
    }
}
