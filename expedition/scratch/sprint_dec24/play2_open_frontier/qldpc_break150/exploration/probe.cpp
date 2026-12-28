#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int P,W,L,A[64];U M;
U rot(U x,int a){return ((x<<a)|(x>>(P-a)))&M;}
U step(U x,int a){return rot(x,a)^rot(x,P-a)^(W==8?x:0);}
int best,dir,bw;
U seed;
void eval(U x,int s,int l){
 U y=x;int wt=0;
 for(int i=0;i<L;i++){
   wt+=__builtin_popcountll(y);
   y=step(y,A[(l+(s?i:L-1-i))%L]);
 }
 if(y!=x)abort();
 if(wt<best)best=wt,dir=s,bw=__builtin_popcountll(x),seed=x;
}
void gen(U x,int i,int left){
 if(left==0){
  for(int s=0;s<=1;s++)eval(x,s,0);
  return;
 }
 for(;i<=P-left;i++)gen(x|(1ull<<i),i+1,left-1);
}
int main(int argc,char**argv){
 for(int w:{6,8})for(int p:{29,31,37,41,43,47,53,59,61}){
 W=w;P=p; M=(1ull<<P)-1;L=P/2;
 for(int g=2;g<=L;g++){
  A[0]=1;set<int> seen{1};for(int i=1;i<L;i++)A[i]=A[i-1]*g%P,seen.insert(min(A[i],P-A[i]));
  if(seen.size()!=unsigned(L))continue;
  best=100000;
  for(int j=(W==6?2:1);j<=4;j+=(W==6?2:1))gen(1,1,j-1);
  double v=pow(best*1.0/L*(P-(W==6))/P,2);
  if(v>= (W==6?85:175))cout<<W<<" "<<P<<" "<<g<<" "<<best<<" "<<bw<<" "<<seed<<" "<<dir<<" "<<v<<endl;
 }
 }
}
