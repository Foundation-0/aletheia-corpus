// Replay the asymmetric 96 -> 93 trajectory, recording each local edit by value.
#define main original_walk_main
#include "drop/walk.cpp"
#undef main
using V=array<unsigned,3>;
V at(int i){return {g.s.x[0][i],g.s.x[1][i],g.s.x[2][i]};}
void enc(V t){cout<<"["<<t[0]<<","<<t[1]<<","<<t[2]<<"]";}
void terms(){cout<<"[";for(int i=0;i<g.s.r;i++){if(i)cout<<",";enc(at(i));}cout<<"]";}
int main(){
 state=489617;
 g.s.read("drop/sym/17_r96.in");g.s.check();g.init();
 cout<<"{\"shape\":[5,5,5],\"seed\":489617,\"peak\":96,\"start\":";terms();cout<<",\"moves\":[";
 for(int k=1;k<=2852;k++){
  assert(g.count&&g.a<0);
  auto e=g.edges[randn(g.count)];if(rand64()&1)swap(e.i,e.j);
  if(k>1)cout<<",";
  cout<<"[[";enc(at(e.i));cout<<",";enc(at(e.j));cout<<"],[";
  g.flip(e.i,e.j,e.t);enc(at(e.i));cout<<",";enc(at(e.j));cout<<"]]";
  while(g.a>=0){
   int i=max(g.a,g.b),j=min(g.a,g.b),r=g.s.r;
   cout<<",[[";enc(at(i));cout<<",";enc(at(j));cout<<"],[";
   g.reduce();assert(g.s.r==r-1);enc(at(j));cout<<"]]";
   g.s.check();
  }
 }
 assert(g.s.r==93);cout<<"],\"end\":";terms();cout<<"}\n";
}
