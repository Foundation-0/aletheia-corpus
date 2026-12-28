#include <bits/stdc++.h>
using namespace std;
int n,g,m,A[64],f[2048],occ[2048],ban[2048],d[72],freq[2048];
mt19937 gen(12331);int R(int m){return ((uint64_t)gen()*m)>>32;}
int curr;
void add(int i,int x){
  for(int j=0;j<n;j++)if(j!=i && A[j]>=0)curr+=f[abs(A[j]-x)]++>=g;
  occ[x]=1;A[i]=x;
}
void del(int i){
  int x=A[i];
  for(int j=0;j<n;j++)if(j!=i) curr-=--f[abs(A[j]-x)]>=g;
  occ[x]=0;A[i]=-1;
}
int run(int steps){
  for(int round=0;round<steps;round+=600){
    memset(ban,0,sizeof(ban)); memset(occ,0,sizeof(occ)); memset(f,0,sizeof(f));fill_n(A,n,-1); curr=0;
    add(0,0);add(1,m);
    for(int i=2;i<n;i++){
      int x; do {x=R(m+1); if(R(4)==0)x=R(2)?x/3:m-x/3;}while(occ[x]);add(i,x);
    }
    for(int it=1;it<=600;it++){
      if(!curr)return it+round;
      int b=-1,best=1e5, ties=0;
      for(int i=2;i<n;i++){
        int cost=0; for(int j=0;j<n;j++)if(i!=j)cost+=f[abs(A[i]-A[j])]>g;
        if(cost==0)continue;
        int score=3*(ban[A[i]]>it)-cost+(int)R(3);
        if(score<best)best=score,b=i,ties=1;
        else if(score==best&&!R(++ties))b=i;
      }
      if(b==-1)break;
      int y=A[b];del(b);
      int all[64],d[64],l=0;
      for(int i=0;i<n;i++)if(i!=b)all[l++]=A[i];
      int z=-1;best=1e6;ties=0;
      for(int x=1;x<m;x++)if(!occ[x]&&x!=y){
        int score=0;
        for(int j=0;j<l;j++)score+=(f[abs(x-all[j])]>=g);
        if(score>best)continue;
        for(int j=0;j<l;j++)if(all[j]<x&&all[j]+m>=x*2&&occ[2*x-all[j]])score+=f[x-all[j]]==g-1;
        if(ban[x]>it && curr+score>0)continue;
        if(score<best)best=score,z=x,ties=1;
        else if(score==best&&!R(++ties))z=x;
      }
      if(z<0)break;
      ban[y]=it+5+R(9);
      add(b,z);
    }
  }
  return -1;
}
int main(int argc,char**argv){
 while(cin>>g>>n>>m){
  for(;;m--){
    int k=run(atoi(argv[1]));if(k<0)break;
    sort(A,A+n);cout<<g<<" "<<n<<" "<<m<<" "<<k<<" :"; for(int i=0;i<n;i++)cout<<" "<<A[i];cout<<endl;
  }
  cerr<<"stuck "<<g<<" "<<n<<" "<<m<<" at "<<clock()/1e6<<endl;
 }
}
