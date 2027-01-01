#include <bits/stdc++.h>
#define main walk_main
#include "walk.cpp"
#undef main
#define main lift_main
namespace Witt {
#include "lift.cpp"
}
#undef main
int main(int argc,char**argv){
 if(argc<5)return 1;
 Witt::init(argv[1]);rng=stoul(argv[2]);int steps=stoi(argv[3]),interval=stoi(argv[4]);
 string prefix=argv[5];
 State s={},start={};
 s.r=Witt::R;
 M=Witt::m;N=Witt::n;P=Witt::p;
 for(int h=0;h<s.r;h++)for(int t=0;t<3;t++)s.x[t][h]=Witt::masks[h][t];
 s.build();start.copy(s);
 int low=INT_MAX,high=0,drop=0,checks=0,lifts=0;
 cout<<"input "<<argv[1]<<" seed "<<rng<<" steps "<<steps<<" interval "<<interval<<endl;
 for(int step=1;step<=steps;step++){
  if(!s.n)s.copy(start);
  Edge p=s.e[pick(s.n)];
  if(next_u32()&1)s.flip(p.i,p.j,p.t);else s.flip(p.j,p.i,p.t);
  if(s.di>=0){
   do{s.reduce();}while(s.di>=0);
   dump(s,(prefix+"_drop").c_str(),++drop);cout<<"drop "<<step<<' '<<s.r<<endl;s.copy(start);
  }
  if(step%interval==0){
   checks++;
   for(int h=0;h<s.r;h++)for(int t=0;t<3;t++){
    Witt::masks[h][t]=s.x[t][h];
    for(int i=0;i<Witt::D[t];i++)Witt::A[Witt::var(h,t,i)]=(s.x[t][h]>>i)&1;
   }
   assert(!Witt::contract(2));
   if(Witt::solve(2,false)){
    dump(s,(prefix+"_mod4").c_str(),++lifts);
    cout<<"lift "<<step<<" rk "<<Witt::rk<<endl;
    if(lifts>=3)break;
   }
   low=min(low,Witt::rk);high=max(high,Witt::rk);
  }
 }
 cout<<"checks "<<checks<<" lifts "<<lifts<<" rank_min "<<low<<" rank_max "<<high<<" drops "<<drop<<endl;
}
