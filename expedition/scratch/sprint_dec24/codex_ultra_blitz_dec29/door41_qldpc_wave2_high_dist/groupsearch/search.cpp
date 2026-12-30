#include <algorithm>
#include <vector>
#include <iostream>
#include <fstream>
#include <string>
#include <array>
#include <sstream>
#include <set>
#include <cstdlib>
#include <cstdint>
using namespace std;
using U=__uint128_t;
int bot(U a){return (uint64_t)a?__builtin_ctzll(a):64+__builtin_ctzll(a>>64);}
int wt(U a){return __builtin_popcountll(a)+__builtin_popcountll(a>>64);}
U u(int i){return U(1)<<i;}
int m,n,w,b[11][8][3][145],mul[80][80],inv[80];
string name;
struct V{
 U l=0,r=0;
 V operator^(V y) const {return {l^y.l,r^y.r};}
 V& operator^=(V y){l^=y.l;r^=y.r;return *this;}
 bool operator!() const {return !(l|r);}
 explicit operator bool() const {return l|r;}
 int lead() const{return l?bot(l):m+bot(r);}
 bool at(int i) const{return i<m?l&u(i):r&u(i-m);}
};
V v(int i){return i<m?V{u(i),0}:V{0,u(i-m)};}
struct Space{
 V p[145];
 int rank=0;
 V reduce(V a) const{while(a){int i=a.lead();if(!p[i])break; a^=p[i];} return a;}
 bool add(V a){if((a=reduce(a))){p[a.lead()]=a; ++rank;return true;}return false;}
};
struct Matrix{
 V row[80];
 U col[145];
 Space s;
 void init(){
  fill(col,col+n,0);
  fill(s.p,s.p+n,V{});
  s.rank=0;
  for(int i=0;i<m;++i){
   s.add(row[i]);
   V a=row[i];
   while(a){int j=a.lead();col[j]|=u(i);a^=v(j);}
  }
 }
 bool connected(){
  V got={1,0},front=got;
  while(front){
   int i=front.lead();front^=v(i);
   U nb=col[i];V reach;
   while(nb){int j=bot(nb);nb&=nb-1;reach.l|=row[j].l;reach.r|=row[j].r;}
   reach.l&=~got.l;reach.r&=~got.r;
   got^=reach;front^=reach;
  }
  return wt(got.l)+wt(got.r)==n;
 }
 bool rec(const Space& own,V use,V forbid,U syndrome,int left,int maxdeg) const{
  if(!syndrome)return bool(own.reduce(use));
  if(!left || wt(syndrome)>left*maxdeg)return false;
  auto cand=row[bot(syndrome)];
  cand.l&=~forbid.l;cand.r&=~forbid.r;
  while(cand){
   int i=cand.lead();V e=v(i);
   cand^=e;forbid^=e;
   if(rec(own,use^e,forbid,syndrome^col[i],left-1,maxdeg))return true;
  }
  return false;
 }
 bool below(const Space& own,int d,int maxdeg) const{
  V forbid;
  for(int i=0;i<n;++i){
   forbid^=v(i);
   if(rec(own,v(i),forbid,col[i],d-2,maxdeg))return true;
  }
  return false;
 }
 void print(ostream& f){
  f<<"[";
  for(int i=0;i<m;i++){
   f<<(i?",[":"["); V r=row[i];
   bool first=true;
   while(r){int j=r.lead();f<<(first?"":",")<<j;first=false;r^=v(j);}
   f<<"]";
  }
  f<<"]";
 }
};
using S=vector<int>;
vector<S> reps(int k) {
 vector<S> out;S a={0};
 auto gen=[&](auto&& rec)->void{
  if(a.size()!=unsigned(k)){
   for(int i=a.back()+1;i<m;++i){a.push_back(i);rec(rec);a.pop_back();}
   return;
  }
  S x=a;
  for(int c=0;c<m;c++) for(int e:a){
   int y=inv[mul[c][e]];
   for(int j=0;j<k;j++)x[j]=mul[mul[c][a[j]]][y];
   sort(x.begin(),x.end());if(x<a)return;
  }
  out.push_back(a);
 };
 gen(gen);return out;
}
string names(const S& a){
 string s;for(int i:a)s+="-"+to_string(i);return s;
}
int main(int argc,char**argv){
 ifstream t("thresholds");
 for(int d=4;d<=10;++d)for(int h=5;h<=7;++h)for(int l=0;l<3;++l)for(int i=0;i<=144;++i)t>>b[d][h][l][i];
 int maxm=atoi(argv[1]),p=atoi(argv[2]),q=atoi(argv[3]),minm=atoi(argv[4]),minD=atoi(argv[5]),maxD=atoi(argv[6]);
 w=p+q;
 cout<<"group,n,w,p,pairs,connected,positive,screened,passed\n";
 Matrix x,z;
 while(cin>>name>>m){
  n=2*m;
  for(int i=0;i<m;i++)for(int j=0;j<m;j++){
   cin>>mul[i][j];if(!mul[i][j])inv[i]=j;
  }
  if(m<minm||m>maxm)continue;
  auto A=reps(p),B=p==q?A:reps(q);
  int pairs=0,conn=0,pos=0,scr=0,pass=0;
  for(auto &a:A)for(auto &bb:B){
   ++pairs;
   for(int i=0;i<m;++i){
    U x1=0,x2=0,z1=0,z2=0;
    for(int g:a){x1|=u(mul[g][i]);z2|=u(mul[inv[g]][i]);}
    for(int g:bb){x2|=u(mul[i][g]);z1|=u(mul[i][inv[g]]);}
    x.row[i]={x1,x2};z.row[i]={z1,z2};
   }
   x.init();if(!x.connected())continue;++conn;
   z.init();int k=n-x.s.rank-z.s.rank;if(!k)continue;++pos;
   int d=minD;
   int cls=m<=21?0:1;
   while(d<=maxD&&b[d][w][cls][n]>=k)++d;
   if(d>maxD)continue;++scr;
   if(x.below(z.s,d,q)||z.below(x.s,d,q))continue;
   while(d<maxD&&!x.below(z.s,d+1,q)&&!z.below(x.s,d+1,q))++d;
   ++pass;
   int best=2;while(best&&b[d][w][best][n]>=k)best--;
   string label=to_string(n)+"-"+to_string(k)+"-"+to_string(d)+"-"+to_string(w)+"-"+name+names(a)+names(bb);
   cerr<<label<<" "<<best<<"\n";
   ofstream f("hits/"+label+".json");f<<"{\"X\":";x.print(f);f<<",\"Z\":";z.print(f);f<<"}\n";
  }
  cout<<name<<","<<n<<","<<w<<","<<p<<","<<pairs<<","<<conn<<","<<pos<<","<<scr<<","<<pass<<endl;
 }
}
