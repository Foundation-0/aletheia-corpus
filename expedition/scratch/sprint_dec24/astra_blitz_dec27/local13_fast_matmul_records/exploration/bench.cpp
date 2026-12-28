#define main main_walk
#include "walk.cpp"
#undef main
#include "replace.inc"
int main(int argc,char**argv){
 Sch base;base.read(cin);gen.seed(4);
 for(auto &m:base.b)if(!Graph(m).prune(m))throw runtime_error("invalid");
 cerr<<argv[1]<<" "<<base.cost()<<" ";
 for(auto &m:base.b){
  for(int i=0;i<atoi(argv[2]);i++){
   if(m.h.empty())break;
   if(!SwapGraph(m).improve(m,i%5!=0)){
    if(i%5!=0)break;
   }
  }
 }
 cerr<<base.cost()<<"\n";base.dump(cout);
}
