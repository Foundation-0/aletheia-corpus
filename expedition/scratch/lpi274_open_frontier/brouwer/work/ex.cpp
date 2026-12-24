// exhaustive iso-free generation to n=Nmax (reps to 9), min nonsplit gap for all k ; for last level evaluate only
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std; typedef unsigned long long u64; typedef vector<unsigned> G;
static void eig(int n,const unsigned*g,double*w){double M[12][12];for(int i=0;i<n;i++){for(int j=0;j<n;j++)M[i][j]=-(double)((g[i]>>j)&1);M[i][i]=__builtin_popcount(g[i]);}
 for(int sw=0;sw<30;sw++){double off=0;for(int p=0;p<n;p++)for(int q=p+1;q<n;q++)off+=M[p][q]*M[p][q];if(off<1e-16)break;
 for(int p=0;p<n;p++)for(int q=p+1;q<n;q++){double x=M[p][q];if(fabs(x)<1e-12)continue;double th=(M[q][q]-M[p][p])/(2*x),t=(th>=0?1:-1)/(fabs(th)+sqrt(th*th+1)),c=1/sqrt(t*t+1),z=t*c;
 for(int i=0;i<n;i++){double u=M[i][p],v=M[i][q];M[i][p]=c*u-z*v;M[i][q]=z*u+c*v;}for(int i=0;i<n;i++){double u=M[p][i],v=M[q][i];M[p][i]=c*u-z*v;M[q][i]=z*u+c*v;}}}
 for(int i=0;i<n;i++)w[i]=M[i][i];sort(w,w+n,greater<double>());}
static bool split(int n,const unsigned*g){int d[12];for(int i=0;i<n;i++)d[i]=__builtin_popcount(g[i]);sort(d,d+n,greater<int>());int w=0;for(int i=0;i<n;i++)w+=d[i]>=i;int a=0,b=0;for(int i=0;i<n;i++)(i<w?a:b)+=d[i];return a==w*(w-1)+b;}
// canonical form: refine to colors then permute in color cells, brute minimal w/ pruning
static u64 canon(int n,const unsigned*g){u64 c[12];for(int i=0;i<n;i++)c[i]=__builtin_popcount(g[i]);
 auto refine=[&](u64*c){for(int r=0;r<n;r++){u64 s[12];for(int i=0;i<n;i++){vector<u64>v;for(int j=0;j<n;j++)if(g[i]>>j&1)v.push_back(c[j]);sort(v.begin(),v.end());u64 h=c[i]*1000003+7;for(u64 x:v)h=(h^x)*0x9E3779B97F4A7C15ULL,h^=h>>29;s[i]=h;}
  vector<u64>u(s,s+n);sort(u.begin(),u.end());u.erase(unique(u.begin(),u.end()),u.end());int old;{vector<u64>o(c,c+n);sort(o.begin(),o.end());old=unique(o.begin(),o.end())-o.begin();}for(int i=0;i<n;i++)c[i]=lower_bound(u.begin(),u.end(),s[i])-u.begin();if((int)u.size()==old&&r>0)break;}};
 refine(c);u64 best=~0ULL;
 function<void(u64*)>rec=[&](u64*c){int cnt[12]={0};for(int i=0;i<n;i++)cnt[c[i]]++;int t=-1;for(int i=0;i<n;i++)if(cnt[i]>1){t=i;break;}
  if(t<0){u64 k=0;int pos[12];for(int i=0;i<n;i++)pos[c[i]]=i;for(int i=0;i<n;i++)for(int j=0;j<i;j++)k=k*2+(g[pos[i]]>>pos[j]&1);best=min(best,k);return;}
  // twin shortcut: only branch on non-twin reps
  vector<int>done;for(int i=0;i<n;i++)if((int)c[i]==t){bool tw=false;for(int d:done){unsigned m=~((1u<<i)|(1u<<d));if((g[i]&m)==(g[d]&m)){tw=true;break;}}if(tw)continue;done.push_back(i);
   u64 e[12];for(int j=0;j<n;j++)e[j]=c[j]*2+1;e[i]--; // individualize; relabel
   vector<u64>u(e,e+n);sort(u.begin(),u.end());u.erase(unique(u.begin(),u.end()),u.end());for(int j=0;j<n;j++)e[j]=lower_bound(u.begin(),u.end(),e[j])-u.begin();refine(e);rec(e);}};
 rec(c);return best;}
int main(int c,char**v){int N=atoi(v[1]);vector<G>L={{0}};
 for(int n=2;n<=N;n++){bool last=(n==N&&n>=10);int T=16;vector<unordered_map<u64,G>>H(T);vector<vector<pair<double,G>>>B(T,vector<pair<double,G>>(n,{1e9,{}}));vector<thread>th;atomic<size_t>nx(0);
  vector<array<long,1>>cn(T);
  for(int t=0;t<T;t++)th.emplace_back([&,t]{size_t i;while((i=nx.fetch_add(64))<L.size())for(size_t q=i;q<min(L.size(),i+64);q++)for(unsigned s=0;s<(1u<<(n-1));s++){unsigned g[12];int dn=__builtin_popcount(s);bool ok=true;for(int j=0;j<n-1;j++){g[j]=L[q][j]|((s>>j&1)<<(n-1));if((int)__builtin_popcount(g[j])>dn)ok=false;}if(!ok)continue;g[n-1]=s;
    if(!last){u64 k=canon(n,g);if(!H[t].emplace(k,G(g,g+n)).second)continue;}
    else{ if(split(n,g))continue; double w[12];eig(n,g,w);double m=0;for(int j=0;j<n;j++)m+=__builtin_popcount(g[j])/2.0;double S=0;for(int k=1;k<n;k++){S+=w[k-1];double gp=m+k*(k+1)/2.0-S;if(gp<B[t][k].first-1e-9)B[t][k]={gp,G(g,g+n)};}}}});
  for(auto&x:th)x.join();
  if(!last){for(int t=1;t<T;t++)H[0].merge(H[t]);L.clear();for(auto&p:H[0])L.push_back(p.second);
   for(auto&gg:L){if(split(n,gg.data()))continue;double w[12];eig(n,gg.data(),w);double m=0;for(int j=0;j<n;j++)m+=__builtin_popcount(gg[j])/2.0;double S=0;for(int k=1;k<n;k++){S+=w[k-1];double gp=m+k*(k+1)/2.0-S;if(gp<B[0][k].first-1e-9)B[0][k]={gp,gg};}}
   printf("n=%d reps=%zu\n",n,L.size());}
  for(int k=1;k<n;k++){auto b=B[0][k];for(int t=1;t<T;t++)if(B[t][k].first<b.first)b=B[t][k];if(b.first>1e8)continue;printf(" n=%d k=%d min=%.9f deg",n,k,b.first);for(int i=0;i<n;i++)printf(" %d",__builtin_popcount(b.second[i]));printf(" E ");for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(b.second[i]>>j&1)printf("%d%d ",j,i);puts("");}fflush(stdout);}
}
