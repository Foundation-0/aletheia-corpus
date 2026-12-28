#include "core.h"
using namespace std;
int opt[18][512],pat[18][512];
B X[18][12][9];
int wt[18][512],nbr[162],mask[18];
int mate[162][9];
void initopt(){
 base(1,1);
 for(int k=0;k<18;k++){
  auto &x=X[k];
  for(int s=0;s<12;s++){
   auto V=[&](int i,int j){return mul(k>=9?4:1, (i%3)*3+ ((j*(s%2+1)+s/4)%3));};
   for(int i=0;i<3;i++)for(int h:{1,2}){
    int b=1+(s/2)%2;
    auto link=[&](int u,int v){x[s][u].set(v);x[s][v].set(u);};
    link(V(i,i),V(i,i+h));link(V(i+b,i),V(i+b+h,i));
   }
   for(int w=0;w<512;w++){
    int cost=0;for(int i=0;i<9;i++)if(!(w>>i&1))cost+=(x[s][i]&B(511^w)).count();
    if(cost/2>opt[k][w])opt[k][w]=cost/2,pat[k][w]=s;
   }
  }
  for(int w=0;w<512;w++)wt[k][w]=opt[k][w]-12+2*__builtin_popcount(w);
 }
 for(int i=0;i<162;i++){int j=0;each(x,a[i])if(x/9!=i/9)mate[i][j++]=x;}
}
int ch(int i){
 int k=i/9,w=mask[k];return wt[k][w^(1<<(i%9))]-wt[k][w]+((w>>(i%9)&1)?-nbr[i]:nbr[i]);
}
void flip(int i){
 int k=i/9;int d=(mask[k]>>(i%9)&1)?-1:1;
 mask[k]^=1<<(i%9);
 for(int x:mate[i])nbr[x]+=d;
}
int old[N],res[N];
void save(int t,int score){
 int z=162-t;
 if(score<=res[z])return;res[z]=score;
 cout<<z<<" "<<score<<" "<<score-old[z]<<"   ";for(int w:mask)cout<<w<<" ";cout<<endl;
 ofstream f("sol"+to_string(z));for(int w:mask)f<<w<<" ";f<<endl;
}
