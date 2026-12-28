#include "plus.h"
struct choice{
 Grid L; int ok[9],req[9],u[9],v[9];
};
vector<choice> cs[9];
void candidates(){
 initGraphs();
 for(int l=0;l<9;l++)for(auto L:allp){
  choice c={};c.L=L;
  for(int x=0;x<9;x++){
   auto R=shiftG(L,mul(l,x));U mask=encodeG(R);
   for(int s=0;s<12;s++){
    Grid P=leftG(s); if(mask&encodeG(P))continue;
    c.ok[x]|=1<<s;
    for(auto [u,v]:find4(P,R)){
     c.req[x]=1<<s;
     c.u[x]=u;
     for(int j=0;j<9;j++)if((v>>f(j,mul(l,x)))&1)c.v[x]|=1<<j;
    }
   }
   if(!c.req[x])break;
  }
  if(c.req[8])cs[l].push_back(c);
 }
}
