#include "linear.hpp"
// Cover split vectors by subspaces. Drop two basis vectors, then add back
// their sum or one of the two, giving three hyperplanes covering the parent.
struct Cover{
 Jac &J;int h;Term f;int t;ofstream out;Dice d{489};
 bool go(vector<unsigned>X,int dep){
  Jac P(J);int last=h;
  for(auto x:X)for(int a=0;a<3;a++)if(a!=t){
   int b=3-t-a;
   for(int i=0;i<25;i++){
    last++;
    BITS(j,x)BITS(k,f[b])P.set(j*P.stride[t]+i*P.stride[a]+k*P.stride[b],last);
   }
  }
  auto ans=Jac(P).solve({},false);
  if(!ans.cert.empty()){
   P.verify(ans.cert);assert(P.solve(ans.cert).rank+1==(int)ans.cert.size());
   out<<"{\"axis\":"<<t<<",\"basis\":";arrayout(out,X);out<<",\"cells\":";arrayout(out,ans.cert);out<<"}"<<endl;return true;
  }
  if(dep>=7){cerr<<"deeper than 7"<<endl;return false;}
  for(int k=0;k<250;k++){int i=d.draw(X.size()),j=d.draw(X.size());if(i!=j)X[i]^=X[j];}
  unsigned x=X.back();X.pop_back();unsigned y=X.back();X.pop_back();
  for(unsigned z:{x,y,x^y}){X.push_back(z);if(!go(X,dep+1))return false;X.pop_back();}
  return true;
 }
};
int main(){
 Shape sh(5,5,5);auto s=read("inputs/drop_168067816_146105.in");int r=s.size();
 vector<array<int,3>>cross;
 for(int i=0;i<r;++i)for(int j=0;j<r;j++)if(i!=j)for(int a=0;a<3;a++)if(s[i][a]==s[j][a])cross.push_back({i,j,a});
 cross.clear();
 Jac J(sh,s,25*cross.size()+1250);int h=sh.l*r;
 for(auto [i,j,a]:cross){
  int b=(a+1)%3,c=(a+2)%3;
  for(int k=0;k<25;k++){
   ++h;BITS(x,s[i][b])BITS(y,s[j][c])J.set(k*sh.stride[a]+x*sh.stride[b]+y*sh.stride[c],h);
  }
 }
 for(int t:{0,2}){
  Cover C{J,h,s[30],t,ofstream("slabs/special_"+to_string(t)+".jsonl")};
  vector<unsigned> X;for(int i=0;i<25;i++)X.push_back(1u<<i);
  bool ok=C.go(X,0);cout<<t<<" "<<ok<<endl;
 }
}
