#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int p,L,w;
U mask;
vector<int> a;
U rot(U x,int d){return (x<<d&mask)|(x>>(p-d));}
U mul(U x,int d){return w==6?x^rot(x,d):x^rot(x,d)^rot(x,p-d);}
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
int main(){
 p=37;w=8;L=18;mask=(U(1)<<p)-1;
 a={15,13,10,5,6,8,2,17,11,9,18,14,16,3,4,7,1,12};
 for(int i=4;i<=8;i++)cout<<i<<" "<<check(i,0)<<endl;
}
