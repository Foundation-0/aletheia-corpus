// levels: graphs on j vertices with excess S_k - e >= theta_j; new vertex appended with any neighbourhood
#include "bfs.hpp"
#include <ctime>
int main(int c,char**v){int k=atoi(v[1]),N=atoi(v[2]);int maxdeg=c>3?atoi(v[3]):99;const double al=2-sqrt(2.),Es=k*(k+1)/2.-al;
 vector<Key>L{Key{{0,0}}};
 for(int n=2;n<=N;n++){double th=Es*n*(n-1)/(N*(N-1.))-1e-7;constexpr int SH=256;vector<vector<Key>>sh(SH);vector<std::mutex>mx(SH);std::atomic<long>ev{0};
  auto uniq=[](vector<Key>&x){std::sort(x.begin(),x.end());x.erase(std::unique(x.begin(),x.end()),x.end());};
  par(L.size(),16,[&](auto&next){vector<Key>loc;Canon cn;size_t lo,hi;long e=0;auto flush=[&]{uniq(loc);vector<vector<Key>>p(SH);for(auto&x:loc)p[(u64)((x.k[0]^(x.k[0]>>64)^x.k[1])*0x9E3779B97F4A7C15ull)>>56].push_back(x);for(int s=0;s<SH;s++)if(p[s].size()){std::lock_guard<std::mutex>g(mx[s]);sh[s].insert(sh[s].end(),p[s].begin(),p[s].end());if(sh[s].size()>2000000)uniq(sh[s]);}loc.clear();};
   while(next(lo,hi))for(size_t i=lo;i<hi;i++){Gr p=unpack(L[i],n-1);int m0=0;for(int x=0;x<n-1;x++)m0+=__builtin_popcount(p.a[x]);m0/=2;
     // twin pruning: among false/true twins use a prefix
     int tw[MX];for(int x=0;x<n-1;x++){tw[x]=-1;for(int y=0;y<x;y++)if(((p.a[x]^p.a[y])&~(1u<<x|1u<<y))==0)tw[x]=y;}
     for(u32 s=0;s<(1u<<(n-1));s++){bool ok=true;for(int x=0;x<n-1&&ok;x++)if((s>>x&1)&&tw[x]>=0&&!(s>>tw[x]&1))ok=false;if(!ok)continue;int d=__builtin_popcount(s);if(d>maxdeg)continue;int gm=std::min(d,k);
      for(int x=0;x<n-1;x++){int dx=__builtin_popcount(p.a[x])+(s>>x&1);if(dx>maxdeg)ok=false;gm+=std::min(dx,k);}if(!ok||gm-(m0+d)<th)continue;
      Gr g=p;g.n=n;g.a[n-1]=s;for(int x=0;x<n-1;x++)if(s>>x&1)g.a[x]|=1u<<(n-1);e++;if(excess(g,k)<th)continue;loc.push_back(cn.run(g));}
     if(loc.size()>200000)flush();}
   flush();ev+=e;});
  par(SH,1,[&](auto&next){size_t lo,hi;while(next(lo,hi))uniq(sh[lo]);});L.clear();for(auto&s:sh){L.insert(L.end(),s.begin(),s.end());vector<Key>().swap(s);}
  double mn=1e9;Key mk{};long cnt=0;std::mutex q;par(L.size(),256,[&](auto&next){size_t lo,hi;double m=1e9;Key b{};long c=0;while(next(lo,hi))for(size_t i=lo;i<hi;i++){Gr g=unpack(L[i],n);if(is_split(g))continue;c++;double x=k*(k+1)/2.-excess(g,k);if(x<m){m=x;b=L[i];}}std::lock_guard<std::mutex>l(q);cnt+=c;if(m<mn){mn=m;mk=b;}});
  printf("n=%d theta=%.3f level=%zu evals=%ld nonsplit=%ld min_gap=%.5f t=%.0f\n",n,th,L.size(),ev.load(),cnt,mn,clock()/1e6/nth());fflush(stdout);}
}
