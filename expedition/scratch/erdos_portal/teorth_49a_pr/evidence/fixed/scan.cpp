#include <bits/stdc++.h>
using namespace std;
using Mask=__uint128_t;
struct Label {int e,w;};
struct Pair {uint16_t y,z;};
Mask block[100][100],twice[100],own[32768];
bool R[10][10][10];
vector<Label> A;
vector<Pair> pairs[32768];
vector<int> repeats[32768];
int n,nt,m;
int main(int argc,char**argv){
 ifstream f(argv[1]); f>>n>>nt;
 for(int i=0,s,t,u;i<nt;i++){f>>s>>t>>u;R[s][t][u]=1;}
 f>>m;
 for(int i=0,s,t,c,w;i<m;i++){f>>s>>t>>c;int e=s*10+t;while(c--){f>>w; own[w]|=Mask(1)<<e;A.push_back({e,w});}}
 if(argc>2){
   memset(R,0,sizeof R);ifstream h(argv[2]);int s,t,u;while(h>>s>>t>>u)R[s][t][u]=1;
 }
 for(int e=0;e<100;e++)for(int g=0;g<100;g++)for(int j=0;j<100;j++)
  if(R[e/10][g/10][j/10]&&(!R[e%10][g%10][j%10]||(e%10==g%10&&e%10==j%10))){
    block[g][j]|=Mask(1)<<e;if(e==g)twice[j]|=Mask(1)<<e;
  }
 long long np=0;
 for(uint16_t y=0;y<A.size();y++){
   int a=A[y].w;
   for(int s=a;;s=(s-1)&a){repeats[s].push_back(y);if(!s)break;}
   for(uint16_t z=0;z<=y;z++){
     int b=A[z].w, v=(a&b), t=32767^(a|b);
     for(int s=t;;s=(s-1)&t){pairs[v|s].push_back({y,z});np++;if(!s)break;}
   }
 }
 cerr<<np<<" compatible old pairs summed over words\n";
 long counts[3]={};
 for(int x=0;x<32768;x++){
  vector<tuple<Mask,int,int>> C;
  for(int y:repeats[x])C.emplace_back(twice[A[y].e],y,y);
  for(auto [y,z]:pairs[x])C.emplace_back(block[A[y].e][A[z].e],y,z);
  Mask possible=((Mask(1)<<100)-1)^own[x];
  auto walk=[&](auto&&self,Mask candidates,int start,int a,int b)->void{
    for(int i=start;candidates&&i<C.size();i++){
     auto [u,y,z]=C[i]; if(a==y||a==z||b==y||b==z)continue;
     Mask hit=candidates&u;if(!hit)continue;
     candidates^=hit;
     if(b!=-1)continue;
     self(self,hit,i+1,y,a);if(z!=y)self(self,hit,i+1,z,a);
    }
    while(candidates){
     int e=(uint64_t)candidates?__builtin_ctzll(candidates):64+__builtin_ctzll(candidates>>64);candidates^=Mask(1)<<e;
     counts[(a>=0)+(b>=0)]++;
     cout<<e<<" "<<x<<" "<<a<<" "<<b<<"\n";
    }
  };
  walk(walk,possible,0,-1,-1);
 }
 cerr<<"raw cover counts "<<counts[0]<<" "<<counts[1]<<" "<<counts[2]<<"\n";
}
