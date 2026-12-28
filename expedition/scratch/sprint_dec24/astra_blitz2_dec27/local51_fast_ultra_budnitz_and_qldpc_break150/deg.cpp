#define CUSTOM_SOLVER
#include "distance.cpp"
int main(){
 w=6;p=31;build(25,23,1,18);
 cout<<check()<<endl;
 for(int lim=3;lim<=23;lim++){
 auto ptr=make_unique<Solver>();
 if(ptr->run(lim)){
   cout<<ptr->best<<" "<<ptr->nodes<<endl;
   for(int i=0;i<n;i++)if(ptr->answer[i])cout<<i<<",";
   cout<<endl;break;
 }
 }
}
