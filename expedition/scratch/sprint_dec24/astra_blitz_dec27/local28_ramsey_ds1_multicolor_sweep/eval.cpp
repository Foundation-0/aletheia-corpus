#include <cstdint>
#include <algorithm>
#include <cstdio>
#include <vector>
#include <array>
#include <cassert>
#include <string>
#include <fstream>
using namespace std;
using U=uint64_t;
int n;
U G[2][64];
void pal(int p){
 n=p;
 for(int i=0;i<n;i++){
  U z=0;
  if(n==49){
   for(int x=0;x<7;x++)for(int y=0;y<7;y++)if(x||y)z|=U(1)<<((i%7+x*x-y*y+49)%7+7*((i/7+2*x*y)%7));
  }else for(int x=1;x<n;x++)z|=U(1)<<((i+x*x)%n);
  G[0][i]=z;G[1][i]=z^((U(1)<<n)-1)^(U(1)<<i);
 }
}
int main(){
 for(int p:{37,41,49,53,61}){
  pal(p);
  for(int h=0;h<2;h++){
   int f[6][64]={};
   auto g=G[h];
   for(int a=0;a<n;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++){
    U s=g[a]&g[b]&g[c];f[3][__builtin_popcountll(s)]++;
    for(int d=0;d<c;d++){
     U t=s&g[d];f[4][__builtin_popcountll(t)]++;
     for(int e=0;e<d;e++)f[5][__builtin_popcountll(t&g[e])]++;
    }
   }
   printf("%d %d ",n,h);
   for(int k:{3,4,5}){for(int i=0;i<64;i++)if(f[k][i])printf("%d:%d ",i,f[k][i]);printf(" | ");}
   puts("");
  }
 }
}
