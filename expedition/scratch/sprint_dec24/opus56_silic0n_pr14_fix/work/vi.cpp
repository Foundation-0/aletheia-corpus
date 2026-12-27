#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int main(int c,char**v){int n=atoi(v[1]),pos=atoi(v[2]);double lam=atof(v[3]);int m=n+1;u32 N=1u<<m;
 vector<float> h(N,0),g(N);u32 sb=1u<<pos;vector<u32> ms;for(u32 x=0;x<N;x++)if(x&sb)ms.push_back(x);
 double lo=0,hi=0;for(int it=0;it<40;it++){lo=1e9;hi=-1e9;
 #pragma omp parallel
 {vector<float> a(ms.size());
 #pragma omp for reduction(min:lo) reduction(max:hi)
 for(u32 u=0;u<N;u++){if(u&(1u<<(m-1)))continue;/*complement symmetry*/ for(size_t i=0;i<ms.size();i++){u32 k=ms[i],P=k&~u,Q=k&u;int w=__builtin_popcount(k);
  int s=__builtin_popcount(P&(P>>1))+__builtin_popcount(Q&(Q>>1)),o=__builtin_popcount(P&(Q>>1))+__builtin_popcount(Q&(P>>1));
  a[i]=w+lam*(2*w-2*s+2*o)+h[u^k];}
  nth_element(a.begin(),a.begin()+255,a.end());double t=0;for(int i=0;i<256;i++)t+=a[i];t/=256;g[u]=t;lo=min(lo,t-h[u]);hi=max(hi,t-h[u]);}}
 float z=1e9;for(u32 u=0;u<N/2;u++)z=min(z,g[u]);for(u32 u=0;u<N;u++)h[u]=g[u<N/2?u:(~u&(N-1))]-z;if(hi-lo<0.01)break;}
 printf("n=%d pos=%d lam=%g gain in [%.3f,%.3f] vs 3of14 %.1f\n",n,pos,lam,lo,hi,3*(1+2*lam));}
