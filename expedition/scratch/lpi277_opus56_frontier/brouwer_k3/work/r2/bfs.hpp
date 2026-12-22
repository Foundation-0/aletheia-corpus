#pragma once
#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <thread>
#include <vector>
#include <functional>
using u32=std::uint32_t; using u64=std::uint64_t; using u128=unsigned __int128; using std::vector;
constexpr int MX=20;
struct Gr{int n=0; std::array<u32,MX> a{};};
struct Key{u128 k[2]; bool operator<(const Key&o)const{return k[0]!=o.k[0]?k[0]<o.k[0]:k[1]<o.k[1];} bool operator==(const Key&o)const{return k[0]==o.k[0]&&k[1]==o.k[1];}};
inline Key pack(const Gr&g){Key r{{0,0}};int b=0;for(int i=1;i<g.n;i++)for(int j=0;j<i;j++,b++)if(g.a[i]>>j&1)r.k[b>>7]|=(u128)1<<(b&127);return r;}
inline Gr unpack(const Key&r,int n){Gr g;g.n=n;int b=0;for(int i=1;i<n;i++)for(int j=0;j<i;j++,b++)if(r.k[b>>7]>>(b&127)&1){g.a[i]|=1u<<j;g.a[j]|=1u<<i;}return g;}
struct Canon{const Gr*g;Key best;bool have;typedef vector<u32> Cells;
 void refine(Cells&c){bool ch=true;while(ch){ch=false;for(size_t s=0;s<c.size()&&!ch;s++)for(size_t t=0;t<c.size();t++){if((c[t]&(c[t]-1))==0)continue;
  std::array<u32,MX+1> by{};int lo=99,hi=-1;for(u32 m=c[t];m;m&=m-1){int v=__builtin_ctz(m),d=__builtin_popcount(g->a[v]&c[s]);by[d]|=1u<<v;lo=std::min(lo,d);hi=std::max(hi,d);}
  if(lo==hi)continue;Cells nc(c.begin(),c.begin()+t);for(int d=lo;d<=hi;d++)if(by[d])nc.push_back(by[d]);nc.insert(nc.end(),c.begin()+t+1,c.end());c.swap(nc);ch=true;break;}}}
 void rec(Cells c){refine(c);size_t t=0;while(t<c.size()&&(c[t]&(c[t]-1))==0)t++;
  if(t==c.size()){Gr h;h.n=g->n;std::array<int,MX>pos{};for(size_t i=0;i<c.size();i++)pos[__builtin_ctz(c[i])]=(int)i;
   for(int v=0;v<g->n;v++)for(u32 m=g->a[v];m;m&=m-1)h.a[pos[v]]|=1u<<pos[__builtin_ctz(m)];Key p=pack(h);if(!have||best<p){best=p;have=true;}return;}
  vector<int>done;for(u32 m=c[t];m;m&=m-1){int v=__builtin_ctz(m);bool tw=false;for(int w:done)if(((g->a[v]^g->a[w])&~(1u<<v|1u<<w))==0){tw=true;break;}if(tw)continue;done.push_back(v);
   Cells nc(c.begin(),c.begin()+t);nc.push_back(1u<<v);nc.push_back(c[t]&~(1u<<v));nc.insert(nc.end(),c.begin()+t+1,c.end());rec(nc);}}
 Key run(const Gr&x){g=&x;have=false;best=Key{{0,0}};Cells c{(u32)((1ull<<x.n)-1)};rec(c);return best;}};
// eigenvalues, decreasing, of a symmetric matrix (Householder + implicit QL, no vectors)
inline void eigs(double a[MX][MX],int n,double*d){double e[MX];
 for(int i=n-1;i>0;i--){int l=i-1;double h=0,sc=0;if(l>0){for(int k=0;k<=l;k++)sc+=fabs(a[i][k]);if(sc==0)e[i]=a[i][l];else{for(int k=0;k<=l;k++){a[i][k]/=sc;h+=a[i][k]*a[i][k];}
   double f=a[i][l],g=f>=0?-sqrt(h):sqrt(h);e[i]=sc*g;h-=f*g;a[i][l]=f-g;f=0;for(int j=0;j<=l;j++){g=0;for(int k=0;k<=j;k++)g+=a[j][k]*a[i][k];for(int k=j+1;k<=l;k++)g+=a[k][j]*a[i][k];e[j]=g/h;f+=e[j]*a[i][j];}
   double hh=f/(h+h);for(int j=0;j<=l;j++){f=a[i][j];e[j]=g=e[j]-hh*f;for(int k=0;k<=j;k++)a[j][k]-=f*e[k]+g*a[i][k];}}}else e[i]=a[i][l];}
 e[0]=0;for(int i=0;i<n;i++)d[i]=a[i][i];
 for(int i=1;i<n;i++)e[i-1]=e[i];e[n-1]=0;
 for(int l=0;l<n;l++){int it=0,m;do{for(m=l;m<n-1;m++){double dd=fabs(d[m])+fabs(d[m+1]);if(fabs(e[m])<=1e-17*dd||fabs(e[m])<1e-18)break;}
  if(m!=l){if(it++==200){std::fputs("QL\n",stderr);std::exit(9);}double g=(d[l+1]-d[l])/(2*e[l]),r=std::hypot(g,1.0);g=d[m]-d[l]+e[l]/(g+(g>=0?fabs(r):-fabs(r)));double s=1,c=1,p=0;int i;
   for(i=m-1;i>=l;i--){double f=s*e[i],b=c*e[i];e[i+1]=r=std::hypot(f,g);if(r==0){d[i+1]-=p;e[m]=0;break;}s=f/r;c=g/r;g=d[i+1]-p;r=(d[i]-g)*s+2*c*b;p=s*r;d[i+1]=g+p;g=c*r-b;}
   if(r==0&&i>=l)continue;d[l]-=p;e[l]=g;e[m]=0;}}while(m!=l);}
 std::sort(d,d+n,std::greater<double>());}
inline bool is_split(const Gr&g){int c[MX+1]={0};for(int i=0;i<g.n;i++)c[__builtin_popcount(g.a[i])]++;int d[MX],p=0;for(int x=MX-1;x>=0;x--)for(int j=0;j<c[x];j++)d[p++]=x;
 int h=0;for(int i=1;i<=g.n;i++)if(d[i-1]>=i-1)h=i;int L=0,R=0;for(int i=0;i<g.n;i++)(i<h?L:R)+=d[i];return L==h*(h-1)+R;}
inline unsigned nth(){unsigned h=std::thread::hardware_concurrency();return h?h:1;}
template<class F>void par(size_t total,size_t block,F body){std::atomic<size_t>cur{0};auto next=[&](size_t&lo,size_t&hi){lo=cur.fetch_add(block);hi=std::min(total,lo+block);return lo<total;};
 vector<std::thread>th;for(unsigned t=0;t<nth();t++)th.emplace_back([&]{body(next);});for(auto&t:th)t.join();}
inline double excess(const Gr&g,int k){double a[MX][MX],d[MX];int m=0;for(int i=0;i<g.n;i++){int x=__builtin_popcount(g.a[i]);m+=x;for(int j=0;j<g.n;j++)a[i][j]=g.a[i]>>j&1?-1:0;a[i][i]=x;}eigs(a,g.n,d);double s=0;for(int i=0;i<k&&i<g.n;i++)s+=d[i];return s-m/2;}
