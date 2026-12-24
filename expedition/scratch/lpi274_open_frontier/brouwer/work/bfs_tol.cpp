// connected graphs as independent-twin-class weighted graphs; hereditary filter m-S2 < gamma; d1<=D1,d2<=D2,d3<=D3
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std;typedef unsigned long long u64;typedef unsigned u32;
struct W{int c;int m[32];u32 a[32];};
static void norm(W&g){for(bool ch=true;ch;){ch=false;for(int i=0;i<g.c&&!ch;i++)for(int j=i+1;j<g.c&&!ch;j++)if(g.a[i]==g.a[j]&&!(g.a[i]>>j&1)){g.m[i]+=g.m[j];int l=g.c-1;
 // delete j, move l to j
 for(int t=0;t<g.c;t++)g.a[t]&=~(1u<<j); if(l!=j){g.m[j]=g.m[l];g.a[j]=g.a[l];for(int t=0;t<g.c;t++)if(g.a[t]>>l&1)g.a[t]=(g.a[t]&~(1u<<l))|(1u<<j);}g.c--;ch=true;}}}
static int deg(const W&g,int i){int d=0;for(int j=0;j<g.c;j++)if(g.a[i]>>j&1)d+=g.m[j];return d;}
static double S2(const W&g){int n=g.c;double M[32][32];double w1=0,w2=0;auto put=[&](double x){if(x>w1)w2=w1,w1=x;else if(x>w2)w2=x;};
 for(int i=0;i<n;i++){int d=deg(g,i);for(int j=0;j<n;j++)M[i][j]=(g.a[i]>>j&1)?-sqrt((double)g.m[i]*g.m[j]):0;M[i][i]=d;if(g.m[i]>=2)put(d);if(g.m[i]>=3)put(d);}
 for(int sw=0;sw<40;sw++){double off=0;for(int p=0;p<n;p++)for(int q=p+1;q<n;q++)off+=M[p][q]*M[p][q];if(off<1e-20)break;
 for(int p=0;p<n;p++)for(int q=p+1;q<n;q++){double x=M[p][q];if(fabs(x)<1e-14)continue;double th=(M[q][q]-M[p][p])/(2*x),t=(th>=0?1:-1)/(fabs(th)+sqrt(th*th+1)),c=1/sqrt(t*t+1),z=t*c;
 for(int i=0;i<n;i++){double u=M[i][p],v=M[i][q];M[i][p]=c*u-z*v;M[i][q]=z*u+c*v;}for(int i=0;i<n;i++){double u=M[p][i],v=M[q][i];M[p][i]=c*u-z*v;M[q][i]=z*u+c*v;}}}
 for(int i=0;i<n;i++)put(M[i][i]);return w1+w2;}
static bool split(const W&g){vector<int>d;for(int i=0;i<g.c;i++){int x=deg(g,i);for(int t=0;t<g.m[i];t++)d.push_back(x);}sort(d.rbegin(),d.rend());int w=0,n=d.size();for(int i=0;i<n;i++)w+=d[i]>=i;int a=0,b=0;for(int i=0;i<n;i++)(i<w?a:b)+=d[i];return a==w*(w-1)+b;}
typedef vector<unsigned char> Key;
static Key canon(const W&g){int n=g.c;typedef array<u64,32>C;auto rel=[&](C&c){vector<u64>u(c.begin(),c.begin()+n);sort(u.begin(),u.end());u.erase(unique(u.begin(),u.end()),u.end());for(int i=0;i<n;i++)c[i]=lower_bound(u.begin(),u.end(),c[i])-u.begin();return (int)u.size();};
 auto ref=[&](C&c){int k=rel(c);while(1){C s;for(int i=0;i<n;i++){u64 h=0;for(int j=0;j<n;j++)if(g.a[i]>>j&1){u64 x=(c[j]+1)*0x9E3779B97F4A7C15ULL;x^=x>>31;x*=0xBF58476D1CE4E5B9ULL;x^=x>>29;h+=x;}s[i]=(c[i]<<56)|(h>>8);}int k2=rel(s);c=s;if(k2==k)return;k=k2;}};
 C c;for(int i=0;i<n;i++)c[i]=deg(g,i)*1000+g.m[i];ref(c);Key best;
 function<void(C)>rec=[&](C c){int cnt[33]={0};for(int i=0;i<n;i++)cnt[c[i]]++;int t=-1;for(int i=0;i<n;i++)if(cnt[i]>1){t=i;break;}
  if(t<0){int pos[32];for(int i=0;i<n;i++)pos[c[i]]=i;Key k;k.push_back(n);for(int i=0;i<n;i++)k.push_back(g.m[pos[i]]);int b=0,x=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++){x=x*2+(g.a[pos[i]]>>pos[j]&1);if(++b==8){k.push_back(x);b=x=0;}}k.push_back(x);if(best.empty()||k<best)best=k;return;}
  vector<int>done;for(int i=0;i<n;i++)if((int)c[i]==t){bool tw=false;for(int d:done){u32 m=~((1u<<i)|(1u<<d));if((g.a[i]&m)==(g.a[d]&m)&&g.m[i]==g.m[d]){tw=true;break;}}if(tw)continue;done.push_back(i);C e;for(int j=0;j<n;j++)e[j]=c[j]*2+1;e[i]--;ref(e);rec(e);}};
 rec(c);return best;}
static W dec(const Key&k){W g;g.c=k[0];for(int i=0;i<g.c;i++)g.m[i]=k[1+i],g.a[i]=0;int p=1+g.c,T=g.c*(g.c-1)/2,ix=0;for(int i=0;i<g.c;i++)for(int j=0;j<i;j++,ix++){int by=ix/8,inb=(by==T/8)?T%8:8;if(k[p+by]>>(inb-1-ix%8)&1)g.a[i]|=1u<<j,g.a[j]|=1u<<i;}return g;}
struct KH{size_t operator()(const Key&k)const{u64 h=1469598103934665603ULL;for(auto x:k)h=(h^x)*1099511628211ULL;return h^(h>>32);}};
int main(int c,char**v){int D1=atoi(v[1]),D2=atoi(v[2]),D3=atoi(v[3]),M=atoi(v[4]);const double gam=2-sqrt(2.0);W s;s.c=2;s.m[0]=s.m[1]=1;s.a[0]=2;s.a[1]=1;vector<Key>L={canon(s)};const int NS=64;double worst=9;long tot=1;int maxc=0;
 for(int m=2;m<=M&&!L.empty();m++){vector<unordered_set<Key,KH>>H(NS);vector<mutex>mx(NS);atomic<size_t>nx(0);atomic<long>child(0);vector<thread>th;mutex om;double ming=9;Key mk;long ns=0;
  for(int t=0;t<16;t++)th.emplace_back([&]{size_t i;double lm=9;Key lk;long lns=0;while((i=nx.fetch_add(16))<L.size())for(size_t q=i;q<min(L.size(),i+16);q++){W g=dec(L[q]);
    vector<W>ch;auto sp=[&](W&h,int i){if(h.m[i]==1)return i;h.m[i]--;int n=h.c++;h.m[n]=1;h.a[n]=h.a[i];for(int j=0;j<n;j++)if(h.a[i]>>j&1)h.a[j]|=1u<<n;return n;};
    for(int i=0;i<g.c;i++){W h=g;if(h.c>28){puts("OVERFLOW");exit(1);}int x=sp(h,i);int n=h.c++;h.m[n]=1;h.a[n]=1u<<x;h.a[x]|=1u<<n;ch.push_back(h);
     for(int j=i;j<g.c;j++){if(i==j?g.m[i]<2:(g.a[i]>>j&1))continue;W h=g;int x=sp(h,i),y;if(i==j){ if(h.m[i]==1)y=i;else y=sp(h,i);}else y=sp(h,j);h.a[x]|=1u<<y;h.a[y]|=1u<<x;ch.push_back(h);}}
    for(W&h:ch){norm(h);vector<int>d;for(int i=0;i<h.c;i++){int x=deg(h,i);for(int t=0;t<min(3,h.m[i]);t++)d.push_back(x);}sort(d.rbegin(),d.rend());if(d[0]>D1||d[1]>D2||(d.size()>2&&d[2]>D3))continue;child++;
     double e=m-S2(h);if(e>=gam+1e-3)continue;Key k=canon(h);int b=KH()(k)>>7&(NS-1);bool nw;{lock_guard<mutex>l(mx[b]);nw=H[b].insert(k).second;}if(nw&&!split(h)){lns++;if(e+3<lm)lm=e+3,lk=k;}}}
   lock_guard<mutex>l(om);ns+=lns;if(lm<ming)ming=lm,mk=lk;});
  for(auto&x:th)x.join();L.clear();for(auto&h:H){L.insert(L.end(),h.begin(),h.end());h.clear();}
  tot+=L.size();for(auto&k:L)maxc=max(maxc,(int)k[0]);printf("m=%d kept=%zu nonsplit=%ld children=%ld mingap=%.7f excess=%.7f maxclasses=%d |",m,L.size(),ns,(long)child,ming,ming-gam,maxc);if(ming<8){W g=dec(mk);for(int i=0;i<g.c;i++)printf(" %dx%d",g.m[i],deg(g,i));}puts("");fflush(stdout);}
 printf("total %ld\n",tot);}
