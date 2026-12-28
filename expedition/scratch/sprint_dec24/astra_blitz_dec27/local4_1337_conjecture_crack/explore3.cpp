#include <cstdio>
#include <bitset>
#include <vector>
using namespace std;
constexpr int M=512;
using Bits=bitset<M>;
long nodes;
int best=25,ext=34;
vector<int>a;
void rec(Bits *p,int S,int dep) {
 int L=(~p[4])._Find_first();
 ++nodes;
 if(L-S>=best || L-S+(int)a.size()>ext) {
  if (L-S>best||L-S+(int)a.size()>ext) {
   printf("h=5 L=%d S=%d B=%d T=%d hard=%d: ",L,S,L-S,L-S+(int)a.size(),!p[3][L-1]);
   for(int c:a)printf("%d ",c);puts(""); fflush(stdout);
  }
  best=max(best,L-S);ext=max(ext,L-S+(int)a.size());
 }
 if(!dep)return;
 for(int i=a.back()+1; i<=L&&i<=120&&i<=260-S;i++){
  Bits q[5]; q[0]=p[0]; for(int j=1;j<=4;j++)q[j]=p[j]|(q[j-1]<<i);
  a.push_back(i);rec(q,S+i,dep-1);a.pop_back();
 }
}
int main(){for(int k=3;k<=18;++k){Bits p[5];a.clear();for(int i=1;i<=k;++i)a.push_back(i);for(int j=0;j<=4;++j)for(int i=0;i<=j*k;++i)p[j].set(i);rec(p,k*(k+1)/2,4);}printf("nodes=%ld\n",nodes);}
