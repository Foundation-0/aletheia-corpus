#include "g.h"
int main(){
 string g; while(cin>>g){readg(g); mt19937 gen(42);B w;int mx=0;
 for(int k=0;k<100;k++){
 B s;int score=0;
 for(int i=0;i<n;i++){s[i]=gen()%2;each(j,a[i])if(j<i)score+=s[i]!=s[j];}
 for(int t=0;t<30000;t++){
 int i=gen()%n;
 int d=2*int((s&a[i]).count())-int(a[i].count());if(!s[i])d=-d;
 if(d>=0||exp(d/(2.2-t*.000070))>gen()/4294967296.)s.flip(i),score+=d;
 if(score>mx)mx=score,w=s;
 }
 }
 cout<<n<<" "<<m<<" "<<mx<<" "<<w.count()<<endl;
 for(int t=0;t<2;t++){
 map<pair<int,int>,int> ct;
 for(int i=0;i<n;i++)if(w[i]==t)ct[{a[i].count(),(a[i]&(t?~w:w)).count()}]++;
 for(auto [p,y]:ct)cout<<p.first<<"/"<<p.second<<":"<<y<<" ";cout<<endl;
 }
 ofstream("side"+to_string(n))<<w<<endl;
 }}
