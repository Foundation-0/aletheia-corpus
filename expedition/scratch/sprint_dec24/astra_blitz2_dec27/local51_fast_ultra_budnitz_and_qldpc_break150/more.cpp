#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int p,L,w;
U mask;
vector<int> a;
U rot(U x,int d){return (x<<d&mask)|(x>>(p-d));}
U mul(U x,int d){return w==6?rot(x,d)^rot(x,p-d):x^rot(x,d)^rot(x,p-d);}
int check(int mwt,int limit){
 int res=1000000;
 for(int wt= (w==6?2:1);wt<=mwt;wt+=w==6?2:1){
 U u=(U(1)<<(wt-1))-1;
 do {
  U x=2*u+1;
  U r=x^1;
  bool skip=false;
  while(r){if(rot(x,p-__builtin_ctzll(r))<x){skip=true;break;}r&=r-1;}
  if(!skip)for(int i=0;i<L;i++)for(int s:{-1,1}){
    U t=x;
    int tot=0;
    for(int k=0;k<L;k++){
       int wt2=__builtin_popcountll(t);
       if(wt2<wt || tot+wt2+wt*(L-k-1)>=res){tot=10000000;break;}
       tot+=wt2;
       t=mul(t,a[(i+s*k+L)%L]);
    }
    res=min(res,tot);
    if(res<limit)return res;
  }
  if(!u)break;
  U l=u&-u,v=u+l;
  u=v+(((u^v)/l)>>2);
 }while(u<(1ull<<(p-1)));
 }
 return res;
}
int main(int,char**argv){
 w=atoi(argv[1]);p=atoi(argv[2]);L=(p-1)/2;
 mask=(U(1)<<p)-1;
 int count=atoi(argv[3]);
 vector<int> ind;
 int r=w==6?2:3;
 for(int i=1;i<=L;i++){
    if(find(ind.begin(),ind.end(),i)!=ind.end())continue;
    int x=i;
    do{
      ind.push_back(x);
      x=x*r%p;x=min(x,p-x);
    }while(x!=i);
 }
 L=count;a=vector<int>(ind.begin(),ind.begin()+L);
 if(mul(1,a[0])==0)return 1;
 mt19937 gen(413);
 int best=0;
 for(int trial=0;trial<15000;trial++){
  shuffle(a.begin(),a.end(),gen);
  int sc=check(2,best+1);
  if(sc<=best)continue;
  int t=check(4,best+1);if(t<=best)continue;
  if(w==8 && t<L*12)continue;best=t;cout<<best<<" "<<(double(best)*(p-(w==6))/(L*p))<<"  ";for(auto x:a)cout<<x<<",";cout<<endl;
 }
}
