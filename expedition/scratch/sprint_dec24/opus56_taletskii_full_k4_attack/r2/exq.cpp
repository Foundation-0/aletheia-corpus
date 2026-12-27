// exhaustive over all labelled graphs n<=7: connected; check Phi<=1 violators and D4>i with S<=0
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long L;typedef __int128 I;
int main(int c,char**a){int n=atoi(a[1]);int M=n*(n-1)/2;vector<pair<int,int>>e;for(int i=0;i<n;i++)for(int j=0;j<i;j++)e.push_back({i,j});L tot=0,v1=0,v2=0,eq=0,eq2=0,conn=0,sle=0;
#pragma omp parallel for reduction(+:tot,v1,v2,eq,eq2,conn,sle) schedule(dynamic,4096)
 for(L g=0;g<(1ull<<M);g++){unsigned ad[8]={0};for(L m=g;m;m&=m-1){auto p=e[__builtin_ctzll(m)];ad[p.first]|=1u<<p.second;ad[p.second]|=1u<<p.first;}
  bool ord=true;for(int i=1;i<n;i++)if(__builtin_popcount(ad[i])>__builtin_popcount(ad[i-1])){ord=false;break;}if(!ord)continue;
  tot++;unsigned s=1,f=1;while(f){unsigned nf=0;for(unsigned m=f;m;m&=m-1)nf|=ad[__builtin_ctz(m)];f=nf&~s;s|=f;}bool co=s==(1u<<n)-1;
  long D=0,i=0;for(unsigned A=0;A<(1u<<n);A++){bool d=true,k=true;for(unsigned m=A;m&&(d||k);m&=m-1){int v=__builtin_ctz(m);int x=__builtin_popcount(ad[v]&A);if(x)k=false;if(x>__builtin_popcount(ad[v])-4)d=false;}D+=d;i+=k;}
  int S=2*__builtin_popcountll(g)-4*n;if(!co){continue;}conn++;I l=(I)D*D*D*D,r=(I)i*i*i*i;if(S<0)l<<=-S;else r<<=S;if(l>r)v1++;{long double x=6*logl(D)-6*logl(i)-S*logl(2.8L); if(S!=0&&x>=-1e-12){
#pragma omp critical
printf("q=14/5 fails n=%d S=%d D=%ld i=%ld\n",n,S,D,i);}}if(l==r)eq++;if(S<=0){sle++;if(D>i)v2++;if(D==i)eq2++;}}
 printf("n=%d degree-sorted labelled connected=%llu Phi>1:%llu Phi=1:%llu | S<=0:%llu D4>i:%llu D4=i:%llu\n",n,conn,v1,eq,sle,v2,eq2);}
