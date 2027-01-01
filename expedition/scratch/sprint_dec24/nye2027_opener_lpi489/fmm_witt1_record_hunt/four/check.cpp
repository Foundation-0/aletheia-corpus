#include <bits/stdc++.h>
using namespace std;
using T=array<uint16_t,3>; using S=array<T,48>; 
S base;
struct H { size_t operator()(S const& s)const{
uint64_t x=14;
for(auto [a,b,c]:s)x=(x^((uint64_t(a)<<32)+(b*65536u+c)))*0xdc568ddff5e5e4bbul;
return x^(x>>31);
}};
int dist(S s){
int d=0;for(T x:s) if(!binary_search(base.begin(),base.end(),x))d++; return d;
}
int main(){
if (ifstream f("seed47.txt");f) for(int i=0;i<47;i++)for(auto&x:base[i])f>>x;
sort(base.begin(),base.end());
set<S> init;
for(int k=0;k<3;k++)for(int i=1;i<48;i++)for(int j=1;j<48;j++)if(i!=j){
S s=base;s[0]=s[i];s[0][k]=s[j][k];s[i][k]^=s[j][k];sort(s.begin(),s.end());init.insert(s);
}
cerr<<"init "<<init.size()<<endl;
mt19937 r(7791);
vector<S> todo(init.begin(),init.end()); shuffle(todo.begin(),todo.end(),r);
map<int,int>h;int c=0,n=0;
while(!init.empty()){
S start=todo.back();todo.pop_back();if(!init.count(start)) continue;
unordered_set<S,H> seen; vector<const S*> q;
q.push_back(&*seen.insert(start).first);int m=0,ns=0;
for(int p=0;p<q.size();p++){
auto s=*q[p]; if(init.erase(s))ns++; m=max(m,dist(s)); 
if(q.size()>=1000000) {cerr<<"large "<<p<<" "<<m<<" "<<ns<<endl;return 0;}
for(int k=0;k<3;k++)for(int i=0;i<48;i++)for(int j=0;j<i;j++)if(s[i][k]==s[j][k]){
for(int t=1;t<=2;t++){int u=(k+t)%3,v=(k+3-t)%3;
if(s[i][u]==s[j][u]||s[i][v]==s[j][v]) {auto z=s;z[i][s[i][u]==s[j][u]?v:u]^=s[j][s[i][u]==s[j][u]?v:u];z[j]={};sort(z.begin(),z.end());if(z!=base)abort();continue;}
auto z=s;z[i][u]^=s[j][u];z[j][v]^=s[i][v];sort(z.begin(),z.end());auto [it,b]=seen.insert(z);if(b)q.push_back(&*it);
}
}}
c++;n+=q.size();h[q.size()]++;if(q.size()>50||m>5)cerr<<"comp "<<q.size()<<" d "<<m<<" seeds "<<ns<<endl;
}
cerr<<"total "<<n<<" comps "<<c<<endl;for(auto[k,v]:h)cerr<<k<<" "<<v<<endl;
}
