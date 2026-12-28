#define CUSTOM_SOLVER
#include "../deliverable/src/cpp/distance.cpp"
int main(){
  while(cin>>w>>p){
   int a[6]={};for(int i=0;i<w-2;i++)cin>>a[i];
   build(a[0],a[1],a[2],a[3],a[4],a[5]);int dim=check();
   cout<<w<<" "<<p<<" "<<dim;
   for(int d=2;d<=12;d++){
    auto t=make_unique<Solver>();bool has=t->run(d);
    if(has){cout<<" d="<<d<<" nodes="<<t->nodes<<"\n";break;}
   }
  }
}
