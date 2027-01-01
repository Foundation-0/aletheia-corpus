#include "linear.hpp"
// For each source i, enlarge J by the three slices of i and all cross blocks of seed flips.
int main(int argc,char**argv){
 assert(argc==3);Shape sh(5,5,5);auto s=read(argv[1]);int r=s.size();
 vector<array<int,3>>cross;
 for(int i=0;i<r;++i)for(int j=0;j<r;j++)if(i!=j)for(int a=0;a<3;a++)if(s[i][a]==s[j][a])cross.push_back({i,j,a});
 int extra=25*cross.size()+3*625;
 Jac J(sh,s,extra);int h=sh.l*r;
 for(auto [i,j,a]:cross){
  int b=(a+1)%3,c=(a+2)%3;
  for(int k=0;k<25;k++){
   ++h;BITS(x,s[i][b])BITS(y,s[j][c])J.set(k*sh.stride[a]+x*sh.stride[b]+y*sh.stride[c],h);
  }
 }
 ofstream out(argv[2]);assert(out);
 int lo=99999,hi=0,success=0;cout<<argv[1]<<" cross "<<cross.size()<<endl;
 for(int i=0;i<r;i++){
  Jac M(J);int k=h;for(int a=0;a<3;a++)k=M.slice(k,a,s[i][a]);assert(k==M.cols);
  auto ans=Jac(M).solve({},false);if(ans.cert.empty()){
   cout<<"three slices insufficient for a common detector at "<<i<<endl;
   bool complete=true;
   for(int t=0;t<3;t++){
    Jac P(J);int last=h;
    for(int a=0;a<3;a++)if(a!=t)last=P.slice(last,a,s[i][a]);
    auto sub=Jac(P).solve({},false);if(sub.cert.empty()){cout<<"unresolved "<<i<<" "<<t<<endl;complete=false;continue;}
    P.verify(sub.cert);auto test=P.solve(sub.cert);assert(test.rank+1==(int)sub.cert.size());
    lo=min(lo,test.rank+1);hi=max(hi,test.rank+1);
    out<<"{\"term\":"<<i<<",\"split_axis\":"<<t<<",\"cells\":";arrayout(out,sub.cert);out<<"}\n";
   }
   success+=complete;continue;
  }
  M.verify(ans.cert);auto test=M.solve(ans.cert);assert(test.rank+1==(int)ans.cert.size());
  lo=min(lo,test.rank+1);hi=max(hi,test.rank+1);
  out<<"{\"term\":"<<i<<",\"cells\":";arrayout(out,ans.cert);out<<"}\n";success++;
 }
 cout<<"obstructed "<<success<<"/"<<r<<" weights "<<lo<<".."<<hi<<endl;
}
