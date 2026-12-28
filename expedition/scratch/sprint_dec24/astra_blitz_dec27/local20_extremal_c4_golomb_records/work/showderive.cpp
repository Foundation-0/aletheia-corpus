#include "g.h"
int main(){
 mt19937 gen(485);
 string g;
 while(cin>>g){
 readg(g);if(n<145||n>163)continue;
 int ans[40]={};
 for(int epoch=0;epoch<150;epoch++){
  int deg[N],d[N]; iota(d,d+n,0);shuffle(d,d+n,gen);
  for(int i=0;i<n;i++)deg[i]=a[i].count();
  int sc=m;
  auto flip=[&](int v,int s){each(j,a[v])deg[j]+=s;};
  for(int t=1;t<=n-136;t++){
   sc-=deg[d[t-1]];flip(d[t-1],-1);
   for(int it=0;it<12000;it++){
    int i=gen()%t,j=gen()%(n-t)+t,u=d[i],v=d[j],delta=deg[u]-deg[v]-int(a[u][v]);
    if(delta>=0||exp(delta/(0.65-it*0.00005))>gen()/4294967296.){
     sc+=delta;flip(u,1);flip(v,-1);swap(d[i],d[j]);
    }
    if(sc>ans[t]){ans[t]=sc;ofstream f("drop"+to_string(n)+"_"+to_string(n-t)); for(int k=0;k<t;k++)f<<d[k]<<" ";}
   }
  }
 }
 for(int t=1;t<=n-136;t++)cout<<n<<" -> "<<n-t<<" "<<ans[t]<<endl;
 }
}
