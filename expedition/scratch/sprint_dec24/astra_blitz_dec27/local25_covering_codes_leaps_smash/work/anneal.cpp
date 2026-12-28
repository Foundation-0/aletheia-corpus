#include <algorithm>
#include <vector>
#include <iostream>
#include <fstream>
#include <cmath>
#include <random>
#include <ctime>
#include <numeric>
using namespace std;
using VI=vector<int>;
mt19937 rnd(615373);
int roll(int m){return rnd()%m;}
struct Set{
 VI val,idx;
 Set(int m):idx(m,-1){}
 void add(int x){idx[x]=val.size();val.push_back(x);}
 void del(int x){int y=val.back();val[idx[x]]=y;idx[y]=idx[x];idx[x]=-1;val.pop_back();}
 int pick(){return val[roll(val.size())];}
};
void go(int t,int b,int R,int K,int reps, int rounds, int q=3){
 int n=t+b,m=1;
 for(int i=0;i<n;i++)m*=i<t?q:2;
 vector<VI> ball(m);
 for(int i=0;i<m;i++){
  auto gen=[&](auto&& self,int x,int p,int u,int l)->void{
    if(!l||p==n){ball[i].push_back(x);return;}
    int a=p<t?q:2,h=x/u%a;
    for(int j=0;j<a;j++)self(self,x+(j-h)*u,p+1,u*a,l-(j!=h));
  };
  gen(gen,i,0,1,R);
 }
 int v=ball[0].size();
 VI counts(m),c(K),sel(m);
 Set holes(m);
 auto add=[&](int x){sel[x]=1;for(int y:ball[x])if(!counts[y]++)holes.del(y);};
 auto del=[&](int x){sel[x]=0;for(int y:ball[x])if(!--counts[y])holes.add(y);};
 int best=m;
 string name="found-"+to_string(q)+"-"+to_string(t)+"-"+to_string(b)+"-"+to_string(R)+"-"+to_string(K);
 for(int it=0;it<reps;it++){
  fill(counts.begin(),counts.end(),0);fill(sel.begin(),sel.end(),0);
  holes.val.clear();for(int i=0;i<m;i++)holes.add(i);
  for(int& x:c){x=roll(m);while(sel[x])x=roll(m);add(x);}
  double T0=v*.088,Tf=.16+v*.002;
  for(int step=0;step<rounds;step++){
   double T=T0*pow(Tf/T0,(double)step/rounds);
   int old=holes.val.size();
   if(old<best){
    best=old;
    if(!old){
     ofstream f(name);for(auto x:c)f<<x<<" ";f<<"\n";
     cerr<<name<<" solved "<<it<<" "<<step<<endl;return;
    }
   }
   int h=holes.pick(),to=ball[h][roll(v)],i=roll(K);
   if(roll(4)==0){
    int d=c[i];to=ball[d][roll(v)];if(sel[to])continue;
   }
   int from=c[i];del(from);
   int gain=0; for(int y:ball[to])gain+=!counts[y];
   int delta=int(holes.val.size())-old-gain;
   if(delta<=0 || rnd() < exp(-delta/T)*4294967296.)add(c[i]=to);else add(from);
  }
 }
 cerr<<name<<" min "<<best<<endl;
}
int main(){
 int a,b,r,k,it,steps,q;
 while(cin>>a>>b>>r>>k>>it>>steps>>q)go(a,b,r,k,it,steps,q);
}
