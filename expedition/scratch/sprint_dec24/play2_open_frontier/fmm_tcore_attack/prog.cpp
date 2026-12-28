#include<bits/stdc++.h>
using namespace std;
int r[256], w[256],m=16,d=8;
long long cnt[9];
const int N=1024;
using bits=array<uint64_t,N>;
bits b[10][1024];
void go(int k) {
 cnt[k]++;
 if((cnt[k]%100000)==0){for(auto z:cnt)cerr<<z<<" ";cerr<<endl;} if(k==d){if(cnt[d]<5){for(int j=1;j<(1<<d);j*=2)cout<<w[j]<<" ";cout<<endl;}return;}
 int n=1<<k;
 // order by rank
 static int ord[9][256];
 if(cnt[k]==1){
 iota(ord[k],ord[k]+n,0);
 sort(ord[k],ord[k]+n,[&](int a,int b){return r[a+n]>r[b+n];});
 }
 int c[16]={},last[256]={};int mask=0;
 for(int i=0;i<m;i++){
 int t=0;for(int j=1;j<n;j*=2)if(w[j]>>i&1)t+=j;
 if(last[t]){c[i]=last[t]-1;mask|=1<<i;}
 last[t]=i+1;
 }
 for(int j=0;j<(1<<(m-6));j++){
 uint64_t a=~0ULL;
 for(int i=0;i<n&&a;i++){
 int q=ord[k][i];a&=b[r[n+q]][w[q]&63][j^(w[q]>>6)];
 }
 for(;a;a&=a-1){
 int x=j*64+__builtin_ctzll(a);bool good=true;
 for(int h=x&mask;h;h&=h-1)if(!(x>>c[__builtin_ctz(h)]&1)){good=false;break;}
 if(!good)continue;
 for(int i=0;i<n;i++)w[n+i]=w[i]^x;
 go(k+1);
 }
 }
}
int main(int argc,char**argv){
 m=atoi(argv[1]);d=atoi(argv[2]);
 for(int i=0;i<(1<<d);i++)cin>>r[i];
 for(int a=0;a<10;a++)for(int i=0;i<64;i++)for(int j=0;j<1<<m;j++)if(__builtin_popcount(i^j)>=a)b[a][i][j>>6]|=1ULL<<(j&63);
 go(0);for(auto x:cnt)cout<<x<<" ";cout<<endl;
}
