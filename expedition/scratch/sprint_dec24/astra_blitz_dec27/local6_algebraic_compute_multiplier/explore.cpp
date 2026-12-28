#include<bits/stdc++.h>
using namespace std;
int t[4],r,q[65536],d[256],a[65536],b[65536],pr[65536];
vector<int> v,cls[65536];
int basis[16];
long long sl[128],tests[128];int shown;
int main(int argc,char**argv){
r=atoi(argv[1]);for(int i=0;i<4;i++)for(int j=0;j<4;j++)t[i^j]|=1<<(4*i+j);
for(int x=1;x<=15;x++)for(int y=1;y<=15;y++){int h=0;for(int i=0;i<4;i++)if(x>>i&1)h|=y<<(4*i);
int u=h;for(int i=0;i<4;i++)if(u>>i&1)u^=t[i];cls[u].push_back(h);a[h]=x;b[h]=y;}
for(int i=1;i<65536;i++)if(cls[i].size())v.push_back(i);
auto rec=[&](auto&&self,int j,int z,int c)->void{
if(z==(1<<(r-4))){tests[c]++;if(c<r)return;memset(basis,0,sizeof basis);int n=0;
for(int l=0;l<z;l++)for(int g:cls[d[l]]){int h=g;while(h){int k=__builtin_ctz(h);if(basis[k])h^=basis[k];else{basis[k]=h;n++;break;}}}
if(n==r){sl[c]++;if(shown++<6){for(int l=0;l<z;l++)for(int g:cls[d[l]])cout<<a[g]<<":"<<b[g]<<" ";cout<<endl;}}return;}
for(;j<(int)v.size();j++){int m=c;int x=v[j];bool ok=true;
for(int l=0;l<z;l++){int y=d[l]^x;if(y<x&&cls[y].size()){ok=false;break;}d[z+l]=y;m+=cls[y].size();}
if(ok)self(self,j+1,z*2,m);}
};
rec(rec,0,1,1);for(int i=0;i<40;i++)if(tests[i])cout<<i<<" "<<tests[i]<<" "<<sl[i]<<endl;}
