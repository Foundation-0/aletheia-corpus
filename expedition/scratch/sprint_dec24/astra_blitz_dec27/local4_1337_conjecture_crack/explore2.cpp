#include <cstdio>
#include <bitset>
#include <vector>
using namespace std;
constexpr int M=320;
int h,best,ext,depth,limit; vector<int>a;
using Bits=bitset<M>;
long nodes;
void rec(Bits *p,int S,int cut) {
 int L=(~p[h])._Find_first();
 if(L==M)__builtin_trap();
 ++nodes;
 if(L-S>=best || L-S+(int)a.size()>ext) {
  if (L-S>best||L-S+(int)a.size()>ext) {
   printf("h=%d L=%d S=%d B=%d T=%d hard=%d: ",h+1,L,S,L-S,L-S+(int)a.size(),!p[h-1][L-1]);
   for(int c:a)printf("%d ",c);puts("");
  }
  best=max(best,L-S);ext=max(ext,L-S+(int)a.size());
 }
 if((int)a.size()>=depth)return;
 for(int i=a.empty()?1:a.back()+1; i<=L&&i<=limit&&i<=cut-S;i++){
  Bits q[12]; q[0]=p[0]; for(int j=1;j<=h;j++)q[j]=p[j]|(q[j-1]<<i);
  a.push_back(i);rec(q,S+i,cut);a.pop_back();
 }
}
int main(){depth=13;limit=72;for(h=4;h<=4;h++){best=0;ext=0;nodes=0; Bits p[12];for(auto &b:p)b.set(0);rec(p,0,145);printf("nodes=%ld\n",nodes);}}
