#include "linear.hpp"
int main(int argc,char**argv){
 assert(argc==7);
 string path=argv[1];string out=argv[2];int loops=stoi(argv[3]);Shape sh(stoi(argv[4]),stoi(argv[5]),stoi(argv[6]));auto s=read(path);
 Jac original(sh,s);auto ans=Jac(original).solve({},true,true);
 cout<<path<<" rank "<<ans.rank<<" defect "<<!ans.cert.empty()<<" weight "<<ans.cert.size()<<endl;
 vector<int>order(sh.cells),weight(sh.cells);
 iota(order.begin(),order.end(),0);
 for(int i:order)for(int k=0;k<original.w;k++)weight[i]+=__builtin_popcountll(original.row(i)[k]);
 Dice rng{489};
 if(!ans.cert.empty())for(int it=1;it<=loops;it++){
  vector<int>score(sh.cells);int r=1+rng.draw(6),bonus=it%7?rng.draw(12):0;
  for(int i:order)score[i]=weight[i]*100+rng.draw(100*r);
  for(int i:ans.cert)score[i]-=100*bonus;
  sort(order.begin(),order.end(),[&](int a,int b){return pair(score[a],a)<pair(score[b],b);});
  auto alt=Jac(original).solve(order,false);assert(!alt.cert.empty());
  if(alt.cert.size()<ans.cert.size()){
   ans.cert=alt.cert;cout<<"iteration "<<it<<" size "<<ans.cert.size()<<endl;
  }
 }
 ofstream f(out);assert(f);
 f<<"{\"input\":\""<<path<<"\",\"shape\":["<<sh.m<<","<<sh.n<<","<<sh.p<<"],\"rank\":"<<s.size()<<",\"terms_bitmasks\":";dump(f,s);
 f<<",\"variables\":"<<ans.vars<<",\"jacobian_rank\":"<<ans.rank<<",\"errors_F2\":0,\"seed\":489,\"trials\":"<<loops<<",\"defect\":"<<!ans.cert.empty();
 if(!ans.cert.empty()){
  original.verify(ans.cert);
  auto small=Jac(original).solve(ans.cert);assert(small.rank+1==(int)ans.cert.size());int rhs=0,odd=0;
  for(int i:ans.cert)rhs+=original.b[i]/2,odd+=(original.b[i]/2)%2;
  f<<",\"restricted_rank\":"<<small.rank<<",\"carry_integer_sum\":"<<rhs<<",\"odd_carries\":"<<odd<<",\"cells\":";arrayout(f,ans.cert);
 }else{f<<",\"mod4_correction\":";arrayout(f,ans.lift);}
 f<<"}\n";cout<<"done "<<path<<" "<<ans.cert.size()<<endl;
}
