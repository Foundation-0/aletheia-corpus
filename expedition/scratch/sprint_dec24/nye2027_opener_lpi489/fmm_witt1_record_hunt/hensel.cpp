#include "linear.hpp"
// Full Hensel solve, first pivot on supported coordinates, then on zeros.
// Free coordinates take zero correction. Ties between +/-m choose +m.
using I=long long;
vector<I> residual(const vector<I>&v){
 vector<I>R(N);
 for(int i=0;i<5;i++)for(int j=0;j<5;j++)for(int k=0;k<5;k++)R[(5*i+j)*625+(5*j+k)*25+i*5+k]=-1;
 for(int t=0;t<(int)v.size();t+=75)
 for(int i=0;i<25;i++)if(v[t+i])for(int j=0;j<25;j++)if(v[t+25+j])
 for(int k=0;k<25;k++)R[625*i+25*j+k]+=v[t+i]*v[t+25+j]*v[t+50+k];
 return R;
}
void write_scheme(ostream&o,const vector<I>&v){
 o<<"[";
 for(int t=0;t<(int)v.size();t+=75){
  o<<(t?",[":"[");
  for(int a=0;a<3;a++){
   o<<(a?",[":"[");for(int i=0;i<25;i++)o<<(i?",":"")<<v[t+a*25+i];o<<"]";
  }o<<"]";
 }o<<"]";
}
int main(int argc,char**argv){
 assert(argc==4);string f=argv[1];auto s=read(f);Shape sh(5,5,5);
 Jac J(sh,s);int len=J.cols;vector<I>x;for(auto a:s)for(auto y:a)for(int i=0;i<25;i++)x.push_back((y>>i)&1);
 Dice rng{489};
 for(int tr=0;tr<stoi(argv[3]);tr++){
  auto v=x;
  vector<int> ord(len),perm(len);iota(ord.begin(),ord.end(),0);
  if(tr)for(int i=len-1;i>0;i--)swap(ord[i],ord[rng.draw(i+1)]);
  stable_sort(ord.begin(),ord.end(),[&](int i,int j){return x[i]<x[j];});
  for(int i=0;i<len;i++)perm[ord[i]]=i;
  Jac K(J);fill(K.data.begin(),K.data.end(),0);
  for(int i=0;i<N;i++)for(int a=0;a<J.w;a++){
   for(U z=J.row(i)[a];z;z&=z-1){
    int j=64*a+__builtin_ctzll(z);if(j)K.set(i,1+perm[j-1]);
   }
  }
  int rank=0;vector<vector<I>> tower;
  cout<<f<<" trial="<<tr;
  for(int m=2;m<=4096;m*=2){
   auto R=residual(v);int e=0;
   for(int i=0;i<N;i++){assert(R[i]%m==0);e+=R[i]!=0;K.row(i)[0]=(K.row(i)[0]&~1ull)|((R[i]/m)&1);}
   cout<<" Z_errors_at_"<<m<<"="<<e;
   tower.push_back(v);
   if(!e&&m>=16){
    cout<<" exact rankJ="<<rank<<endl;
    ofstream o(argv[2]);assert(o);
    o<<"{\"shape\":[5,5,5],\"rank\":"<<s.size()<<",\"source\":\""<<f<<"\",\"seed\":489,\"trial\":"<<tr<<",\"jacobian_rank\":"<<rank<<",\"field\":\"Z\",\"cells\":15625,\"errors\":0,\"terms\":";
    write_scheme(o,v);o<<",\"tower_balanced_flat_by_modulus\":{";
    int q=2;for(auto &z:tower){o<<(q==2?"":",")<<"\""<<q<<"\":";arrayout(o,z);q*=2;}
    o<<"}}\n";return 0;
   }
   auto ans=Jac(K).solve({},true,true);rank=ans.rank;if(ans.cert.size())break;
   for(int i=0;i<len;i++)if(ans.lift[perm[i]])v[i]+=v[i]>0?-m:m;
  }cout<<" retry"<<endl;
 }
 return 1;
}
