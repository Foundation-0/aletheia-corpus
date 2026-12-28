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
 for(auto [x,y]:P)if(compat(x,a)&&compat(x,d)&&compat(y,a)&&compat(y,d)){
 cout<<hex<<a<<" "<<d<<" "<<x<<" "<<y<<endl;return 0;}
 cerr<<"no two pairs"<<endl;
 for(auto [x,y]:P)if(compat(x,d)&&freeof(C[1][6],~(a|x)))cout<<hex<<a<<" "<<d<<" "<<x<<endl;
 return 0;
}
