#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
int n,k,b;
U G[5][64];int pc(U x){return __builtin_popcountll(x);}
int cl(U p,int d){
 if(d==1)return pc(p);int s=0;
 while(pc(p)>=d){int i=__builtin_ctzll(p);p&=p-1;s+=cl(p&G[k-1][i],d-1);}
 return s;}
string tag;
int near(U pool,U common,int d){
 if(!d){int z=pc(common);return z*(z-1)/2;}
 int r=0;while(pc(pool)>=d){int i=__builtin_ctzll(pool);pool&=pool-1;r+=near(pool&G[k-1][i],common&G[k-1][i],d-1);}return r;
}
int score(int c){
 int s=0;
 for(int i=0;i<n;i+=b){
 if(c==k-1)s+=near(G[c][i],G[c][i],tag[c]-'3');
 else for(int j=0;j<n;j++)if(i!=j&&(tag[c]=='C'||(G[c][i]>>j&1))){
 int z=pc(G[c][i]&G[c][j]);
 s+=tag[c]=='T'?z:z*(z-1)/2;
 }}
 return s;
}
int main(){
 mt19937 rnd(56739); int rounds;
 while(cin>>tag>>n>>b>>rounds){
 k=tag.size();vector<vector<pair<int,int>>> orb;
 bool vis[64][64]={};int best=INT_MAX;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!vis[i][j]){
 orb.emplace_back();for(int a=0;a<b;a++){
 int x=i/b*b+(i+a)%b,y=j/b*b+(j+a)%b;
 if(!vis[x][y])orb.back().emplace_back(x,y);vis[x][y]=vis[y][x]=true;}}
 int z=orb.size();vector<int>col(z);
 auto change=[&](int o,int c){for(auto [x,y]:orb[o])G[c][x]^=1ULL<<y,G[c][y]^=1ULL<<x;};
 for(int r=0;r<rounds&&best;r++){
 memset(G,0,sizeof G);
 for(int i=0;i<z;i++){col[i]=rnd()%k;change(i,col[i]);}
 int v[5]={},s=0;for(int i=0;i<k;i++)s+=v[i]=score(i);
 for(int t=0;t<3100&&best;t++){
 int x=rnd()%z,y=rnd()%z,u=col[x],a=(u+1+rnd()%(k-1))%k;bool swapit=rnd()%3==0;
 if(swapit){a=col[y];if(u==a)continue;}
 auto toggle=[&](){change(x,u);change(x,a);if(swapit){change(y,u);change(y,a);}};toggle();
 int p=score(u),q=score(a),d=p+q-v[u]-v[a];
 if(d<=0||rnd()/4294967296.<exp(-d/(.08+5.*pow(1.-t/3100.,3)))){
 col[x]=a;if(swapit)col[y]=u;v[u]=p;v[a]=q;s+=d;
 if(s<best){best=s;if(!s){
 string name="N"+tag+"_"+to_string(n);ofstream f(name);
 for(int i=0;i<n;i++){for(int j=0;j<n;j++){if(i==j)f<<".";for(int c=0;c<k;c++)if(G[c][i]>>j&1)f<<c;}f<<"\n";}
 }}
 }else toggle();
 }
 }
 cerr<<tag<<" "<<n<<" "<<b<<" "<<best<<endl;
 }}
