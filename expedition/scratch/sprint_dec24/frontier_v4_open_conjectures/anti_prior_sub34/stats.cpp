#include<bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
if(argc!=3)return 1;
int w=atoi(argv[1]),h=atoi(argv[2]);
map<vector<int>,int> counts;
for(unsigned a=1;a<(1u<<(w*h));a++){
 vector<int> t;
 for(auto [x,y]:vector<pair<int,int>>{{1,0},{0,1},{1,1},{1,-1},{1,2},{1,-2},{2,1},{2,-1},{1,3},{1,-3},{3,1},{3,-1},{2,3},{2,-3},{3,2},{3,-2},{4,1},{4,-1},{4,3},{4,-3}}){
 int l=100,r=-100; for(unsigned s=a;s;s&=s-1){int i=__builtin_ctz(s); int f=i%w*x+i/w*y;l=min(l,f);r=max(r,f);}
 if(!y&&l)break;
 if(!x&&l)break;
 t.push_back(r-l);
 }
 if(t.size()==20) counts[t]++;
}
long long n=0,mx=0,p=0;
for(auto &kv:counts){long long k=kv.second;n+=k;p+=k*k;mx=max(k,mx);}
cout<<counts.size()<<" "<<n<<" "<<p<<" "<<mx<<endl;
}
