#define main oldmain
#include "ext.cpp"
#undef main
bool compat(U a,U b){
 U c=a&b; for(U x=c;x;x&=x-1)if(pop(G[0][pos(x)]&c)>1)return false;
 return true;
}
int main(){
 init();vector<pair<U,U>> P;
 for(int i=0;i<64;i++)for(U c=G[0][i];c;c&=c-1){
 int j=pos(c);
 U a=G[0][i]&~G[0][j]&~b(j);
 U d=G[0][j]&~G[0][i]&~b(i);
 P.push_back({a,d});
 }
 U a=P[0].first,d=P[0].second;
 vector<pair<U,U>> Q;
 map<int,int> m;
 for(auto [x,y]:P)if(compat(x,a)&&compat(x,d)&&compat(y,a)&&compat(y,d))Q.push_back({x,y});
 cout<<Q.size()<<endl;
 for(auto [x,y]:Q)for(auto [u,v]:Q)if(compat(x,u)&&compat(x,v)&&compat(y,u)&&compat(y,v)){
 auto l={a,d,x,y,u,v};int z=0;for(U r:l)for(U s:l)for(U t:l)if(r<s&&s<t)z+=pop(r&s&t);
 m[z]++;
 if(!z){for(U r:l)cout<<hex<<r<<" ";cout<<endl;return 0;}}
 for(auto [i,j]:m)cout<<i<<" "<<j<<endl;
 return 0;
}
