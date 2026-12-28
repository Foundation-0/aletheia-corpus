#include "opt.h"
using U=uint64_t;
using Grid=array<int,9>;
U encodeG(Grid const& p){
 U g=0;
 for(int i=0;i<9;i++)for(int j=0;j<i;j++)if(p[i]>>j&1)g|=1ULL<<(i*(i-1)/2+j);
 return g;
}
vector<Grid> allp;
void initGraphs(){
 initopt();
 set<U> seen;
 int perm[9];iota(perm,perm+9,0);
 do{
  Grid p={};
  for(int i=0;i<9;i++)each(j,X[9][0][i])p[perm[i]]|=1<<perm[j];
  if(seen.insert(encodeG(p)).second)allp.push_back(p);
 }while(next_permutation(perm,perm+9));
}
Grid shiftG(Grid p,int offset){
 Grid q={}; for(int i=0;i<9;i++)for(int j=0;j<9;j++)if(p[i]>>j&1)q[f(i,offset)]|=1<<f(j,offset);
 return q;
}
int ctz(int p){return __builtin_ctz(p);}
vector<pair<int,int>> find4(Grid P,Grid L){
 vector<pair<int,int>> out;
 for(int i=0;i<9;i++)for(int j=0;j<i;j++)if(!(P[i]>>j&1)&&!(P[i]&P[j])){
  int u=1<<i|1<<j,bad=u|P[i]|P[j]|L[i]|L[j];
  for(int x=0;x<9;x++)for(int y=0;y<x;y++)if(!(bad>>x&1)&&!(bad>>y&1)&&!(L[x]>>y&1)&&!(L[x]&L[y]))out.emplace_back(u,1<<x|1<<y);
 }
 return out;
}
Grid leftG(int s){Grid p;for(int i=0;i<9;i++)p[i]=X[0][s][i].to_ulong();return p;}
int main(){
 initGraphs(); map<pair<int,int>,int> cts;
 vector<Grid>an;
 for(auto L:allp){
  int q=0,h=0;
  for(int s=0;s<12;s++){
   Grid P=leftG(s);
   if(encodeG(P)&encodeG(L))continue;
   q++;h+=find4(P,L).size();
  }
  if(h)an.push_back(L);
  cts[{q,h}]++;
 }
 for(auto [kh,y]:cts)cout<<kh.first<<" "<<kh.second<<" : "<<y<<endl;
 cout<<an.size()<<endl;
}
