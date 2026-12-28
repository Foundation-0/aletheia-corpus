#define main main_walk
#include "walk.cpp"
#undef main
#include "replace.inc"
#include "cse.inc"
int main(int argc,char**argv){
 gen.seed(21);Sch s;int n;string k;cin>>k>>n>>s.r;
 for(int j=0;j<3;j++){
  char c=j<2?k[j]:'g';
  s.d[j]=s.b[j].n=c=='g'?n*n:n*(n+(c=='k'?-1:1))/2;
 }
 for(int i=0;i<s.r;i++)for(Map &m:s.b){
  F x=0;for(int j=0;j<m.n;j++){int a;cin>>a;if(a)x|=signF(atom(j),a);}
  m.t.push_back(x);
 }
 for(Map &m:s.b){
  auto b=build(m);
  for(int i=0;i<atoi(argv[1])&&!b.h.empty();i++){
    Map v=build(m);
    if(v.h.size()<b.h.size())b=v;
    if(i%20==0){
     Map t=b;
     for(int j=0;j<10&&!t.h.empty()&&SwapGraph(t).improve(t,true);j++)if(t.h.size()<b.h.size())b=t;
    }
  }
  m=b;
  cerr<<m.nt()<<"+"<<m.h.size()<<" ";
 }
 cerr<<" total "<<s.cost()<<" expanded "<<s.raw()<<"\n";
 s.dump(cout);
}
