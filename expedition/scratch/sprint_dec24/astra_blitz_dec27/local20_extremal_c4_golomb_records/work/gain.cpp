#include "g.h"
vector<B> cl;
void findcl(B cand,B chosen,int need){
 if(need==0){cl.push_back(chosen);return;}
 if(cand.count()<(unsigned)need)return;
 each(x,cand){cand.reset(x); chosen.set(x);findcl(cand&c[x],chosen,need-1); chosen.reset(x);}
}
int goal[N],mx[N],start;
string orig;
mt19937 gen(78);
void findext(int d,int limit){
 if(n>=limit)return;
 if(mx[n+1]>=goal[n+1]&&mx[limit]>=goal[limit])return;
 calc();
 for(int need=12;need>=max(3,goal[n+1]-m-1);need--){
  cl.clear();findcl(all,B(),need);if(cl.empty())continue;
  auto temp=move(cl);
  shuffle(temp.begin(),temp.end(),gen);
  for(B x:temp){
   a[n].reset();each(i,x)add(i,n);
   all.set(n++);
   if(m>mx[n]){mx[n]=m;cout<<start<<" "<<n<<" "<<m<<endl;ofstream("up"+to_string(n))<<encode()<<endl;}
   if(m>=goal[n] || n==164)findext(d+1,limit);
   all.reset(--n);each(i,x)rem(i,n);
   if(mx[limit]>=goal[limit])return;
   if(temp.size()>300)break;
  }
  break;
 }
}
int main(){
 for(int i=137;i<=171;i++){
 ifstream f("first"+to_string(i));string g;if(f>>g){readg(g);goal[i]=m;}}
 string g;
 while(cin>>g){readg(g);start=n;
 if(n==145)findext(0,151);if(n==163)findext(0,171);}
}
