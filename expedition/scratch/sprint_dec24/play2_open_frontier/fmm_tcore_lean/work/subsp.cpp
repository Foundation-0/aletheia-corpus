#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64; typedef array<u64,4> B256;
u64 S[8]; u64 M[256]; int R[256];
int rk(vector<int> v){int piv[9]={0};int r=0;for(int x:v){while(x){int h=31-__builtin_clz(x);if(piv[h])x^=piv[h];else{piv[h]=x;r++;break;}}}return r;}
vector<int> rowsOf(u64 m){vector<int> v;for(int j=0;j<8;j++)v.push_back((m>>(8*j))&255);return v;}
vector<int> colsOf(u64 m){vector<int> v;for(int k=0;k<8;k++){int c=0;for(int j=0;j<8;j++)c|=((m>>(8*j+k))&1)<<j;v.push_back(c);}return v;}
int main(int argc,char**argv){int mode=atoi(argv[1]);
 for(int l=0;l<=mode;l++)for(int i=0;i<8;i++)cin>>S[i];
 for(int x=0;x<256;x++){u64 m=0;for(int i=0;i<8;i++)if(x>>i&1)m^=S[i];M[x]=m;R[x]=rk(rowsOf(m));}
 map<B256,vector<int>> cur; B256 z={1,0,0,0}; cur[z]={};
 for(int d=1;d<=8;d++){map<B256,vector<int>> nxt;
  for(auto&[mask,basis]:cur){for(int x=1;x<256;x++){if(mask[x>>6]>>(x&63)&1)continue;B256 nm=mask;for(int e=0;e<256;e++)if(mask[e>>6]>>(e&63)&1){int f=e^x;nm[f>>6]|=1ULL<<(f&63);}
    if(!nxt.count(nm)){auto b=basis;b.push_back(x);nxt[nm]=b;}}}
  for(auto&[mask,basis]:nxt){vector<int> rr,cc;for(int x:basis){for(int v:rowsOf(M[x]))rr.push_back(v);for(int v:colsOf(M[x]))cc.push_back(v);}
   int avg=0;for(int e=1;e<256;e++)if(mask[e>>6]>>(e&63)&1)avg+=R[e];
   printf("%d %d %d %d",d,rk(cc),rk(rr),avg);for(int x:basis)printf(" %d",x);printf("\n");}
  fprintf(stderr,"%d %zu\n",d,nxt.size());cur.swap(nxt);}
}
