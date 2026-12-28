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
int main(int argc,char**argv){
 init();ifstream f("bong");int z;
 while(f>>z)for(int t=z;t<z+10;t++){int x;f>>x;bnd[t]=max(bnd[t],x);}
 copy(bnd,bnd+N,old);initopt();
 mt19937 gen(723);
 int d[162];iota(d,d+162,0);
 for(int epoch=0;epoch<atoi(argv[1]);epoch++){
  shuffle(d,d+162,gen);memset(nbr,0,sizeof(nbr));memset(mask,0,sizeof(mask));
  int gain=0;
  for(int t=1;t<=42;t++){
   int i=d[t-1];gain+=ch(i);flip(i);save(t,945-11*t+gain);
   for(int it=0;it<22000;it++){
    int x=gen()%t,y=t+gen()%(162-t);
    int u=d[x],v=d[y];
    int delta=ch(u)+ch(v)-int(u/9!=v/9&&a[u][v]);
    if(u/9==v/9){int k=u/9,w=mask[k];delta=wt[k][w^(1<<(u%9))^(1<<(v%9))]-wt[k][w]+nbr[v]-nbr[u];}
    if(delta>=0||exp(delta/(0.68-it*0.00003))>gen()/4294967296.){
     flip(u);flip(v);swap(d[x],d[y]);gain+=delta;save(t,945-11*t+gain);
    }
   }
  }
 }
}
