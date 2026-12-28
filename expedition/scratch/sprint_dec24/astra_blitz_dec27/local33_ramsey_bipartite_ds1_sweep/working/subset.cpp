#define main oldmain
#include "ext.cpp"
#undef main
int main(){
 init();mt19937_64 rng(11);
 for(auto [t,k]:vector<pair<int,int>>{{1,6},{0,4}}){
 auto &v=C[t][k];
 vector<vector<int>> inc(64);
 for(int i=0;i<(int)v.size();i++)for(U x=v[i];x;x&=x-1)inc[pos(x)].push_back(i);
 int best=0;
 for(int i=0;i<500;i++){
 int wt[4000]={};
 U a=0;
 for(int j=0;j<30000;j++){
 int z=rng()%64;bool add=!(a&b(z));
 if(add){
 bool ok=true;
 for(int r:inc[z])if(wt[r]==k-1){ok=false;break;}
 if(!ok)continue;
 }else if(rng()%10000>1000-999*(j%5000)/5000)continue;
 for(int r:inc[z])wt[r]+=add?1:-1;
 a^=b(z);
 if(pop(a)>best){
 best=pop(a);cerr<<t<<" "<<best<<" "<<hex<<a<<dec<<endl;
 if(best>=43 && t==1)return 0;
 }
 }
 }
 }
}
