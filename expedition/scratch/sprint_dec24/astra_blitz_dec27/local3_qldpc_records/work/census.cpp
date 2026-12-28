#include "census.hpp"
int main(int argc,char** argv){
  int n,m,r,w;cin>>n>>m>>r>>w;
  Code c(n,m); c.h[1].resize(r);
  for(auto& h:c.h) for(auto& row:h){int l;cin>>l;row.resize(l);for(int& q:row)cin>>q;}
  for(int t=0;t<2;t++){
    cout<<"side "<<t<<"\n";
    Sector x(c,t);
    x.through(stoi(argv[1]));
    cerr<<t<<" "<<x.nodes<<" "<<x.zero<<endl;
  }
}
