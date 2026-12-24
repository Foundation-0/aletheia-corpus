#include <bits/stdc++.h>
using namespace std;
int n, R[14][14], w[14], x[14];
vector<int> avail[15][14]; long long visited[15];
void nextrow(int i, int equal){
  visited[i]++;
  if(i==14){
    for(int c=0;c<n;c++){
      int m=0;for(int b=0;b<14;b++)m|=((x[b]>>c)&1)<<b;
      cout<<(c?", ":"[")<<m;
    }
    cout<<"]"<<endl;exit(0);
  }
  for(int y:avail[i][i]){
    if((~y)&(y>>1)&equal)continue;
    x[i]=y; int z=i+1;
    for(;z<14;z++){
      auto &b=avail[i+1][z];b.clear();
      for(int u:avail[i][z])if(__builtin_popcount(u&y)==R[z][i])b.push_back(u);
      if(b.empty())break;
    }
    if(z==14)nextrow(i+1,equal & ~(y^(y>>1)));
  }
}
int main(int argc,char**argv){
  n=atoi(argv[1]);string s=argv[2];
  int o=0,E[14][14]={};
  for(char ch:s){
    int l=ch-'0';
    if(l==0)l=14;
    for(int a=0;a<l;a++){
      int u=o+a,v=o+(a+1)%l;
      if(n==19){u=(u%2)*7+u/2;v=(v%2)*7+v/2;}
      E[u][v]=E[v][u]=1;
    }
    o+=l;
  }
  int p[14];iota(p,p+14,0);
  if(argc>3)shuffle(p,p+14,mt19937(atoi(argv[3])));
  for(int i=0;i<14;i++){
    w[i]=(n+(p[i]<7))/2;
    for(int j=0;j<i;j++){
      int a=min(p[i],p[j]),b=max(p[i],p[j]);
      R[i][j]=4+E[a][b]-(n==17&&a>=7)+(n==19&&b<7);
    }
    for(int a=0;a<1<<n;a++)if(__builtin_popcount(a)==w[i])avail[0][i].push_back(a);
  }
  nextrow(0,(1<<(n-1))-1);
  for(auto v:visited)cerr<<v<<" ";
}
