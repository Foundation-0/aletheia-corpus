#define main oldmain
#include "ext.cpp"
#undef main
int main(){
 init();U H=G[1][0]; vector<U> sets;
 for(int i=0;i<64;i++)for(int j=-1;j<64;j++){
 U a=G[0][i]&H;if(j>=0)a&=~G[0][j];
 if(!freeof(C[0][3],a)||!freeof(C[1][5],H&~a))continue;
 sets.push_back(a);}
 sort(sets.begin(),sets.end());sets.erase(unique(sets.begin(),sets.end()),sets.end());
 map<int,int> sizes;
 for(U x:sets)sizes[pop(x)]++;
 for(auto [i,j]:sizes)cout<<i<<" "<<j<<endl;
 map<pair<int,int>,int> hist;
 for(auto x:sets)for(auto y:sets)if(x<y){
 U z=x&y;
 bool r=true;for(U u=z;u;u&=u-1)if(pop(z&G[0][pos(u)])>=2)r=false;
 bool bl=freeof(C[1][4],H&~(x|y));
 hist[{r,bl}]++;
 }
 for(auto [i,j]:hist)cout<<i.first<<" "<<i.second<<" "<<j<<endl;
}
