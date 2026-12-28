#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
U a[6][64];int n,m,d;string typ;int pc(U x){return __builtin_popcountll(x);}
int cl(U x,int r){
 if(r==1)return pc(x);
 int s=0;while(pc(x)>=r){int j=__builtin_ctzll(x);x&=x-1;s+=cl(x&a[m][j],r-1);}return s;}
int score(int c,int i,int j){
 U x=a[c][i],y=a[c][j];
 if(c==m)return cl(x&y,d-2);
 if(typ[c]=='T')return pc(x&y);
 int s=0;
 if(typ[c]=='C'){while(x){int k=__builtin_ctzll(x);x&=x-1;s+=pc(y&a[c][k]);}return s;}
 U z=x&y;s=pc(z)*(pc(z)-1)/2;
 while(z){int k=__builtin_ctzll(z);z&=z-1;s+=pc(x&a[c][k])+pc(y&a[c][k]);}return s;
}
int main(int argc,char**argv){
 typ=argv[1];n=atoi(argv[2]);m=typ.size()-1;d=typ.back()-48;
 mt19937 gen(339);int C[64][64],best=INT_MAX;
 auto change=[&](int i,int j,int c){a[c][i]^=1ULL<<j;a[c][j]^=1ULL<<i;};
 for(int it=0;it<50&&best;it++){
 int s=0;memset(a,0,sizeof a);
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){int c=gen()%(m+1);C[i][j]=c;s+=score(c,i,j);change(i,j,c);}
 for(int t=0;t<500000&&best;t++){
 int i=gen()%n,j=gen()%n;if(i==j)continue;if(j>i)swap(i,j);
 int c=C[i][j],b=(c+1+gen()%m)%(m+1);
 change(i,j,c);int v=score(b,i,j)-score(c,i,j);
 if(v<=0||gen()/4294967296.<exp(-v/(.10+1.05*pow(1.-t/500000.,4))))s+=v,C[i][j]=b;
 change(i,j,C[i][j]);
 if(s<best){best=s;if(best<10)cerr<<s<<" ";if(!best){ofstream f(typ+"_"+to_string(n));for(int i=0;i<n;i++){for(int j=0;j<n;j++)f<<(i==j?'.':char(48+C[max(i,j)][min(i,j)]));f<<"\n";}}}
 }}
}
