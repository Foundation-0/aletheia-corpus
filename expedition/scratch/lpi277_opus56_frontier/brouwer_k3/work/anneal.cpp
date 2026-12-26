// EXPLORATION: annealing over twin-class blow-ups; classes independent(0)/clique(1), multiplicities up to 1e4; minimise gap_k over non-split
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
#include <algorithm>
#include <chrono>
using namespace std; const int C=9; typedef long double T;
struct S{int c; int adj[C][C]; int cl[C]; long m[C];};
static bool split(const S&s){ vector<pair<long,long>>d;long n=0;for(int i=0;i<s.c;i++){long x=s.cl[i]?s.m[i]-1:0;for(int j=0;j<s.c;j++)if(s.adj[i][j])x+=s.m[j];d.push_back({x,s.m[i]});n+=s.m[i];}
 sort(d.rbegin(),d.rend()); long pos=0,h=0; for(auto&p:d){ long lim=min(pos+p.second,p.first+1); if(lim>pos)h=lim; pos+=p.second;} long L=0,R=0;pos=0;for(auto&p:d){long a=max(0L,min(p.second,h-pos));L+=a*p.first;R+=(p.second-a)*p.first;pos+=p.second;} return L==h*(h-1)+R;}
static T gap(const S&s,int k){int c=s.c;T a[C][C];vector<T>w;long m2=0;for(int i=0;i<c;i++){long x=s.cl[i]?s.m[i]-1:0;for(int j=0;j<c;j++)if(s.adj[i][j])x+=s.m[j];m2+=x*s.m[i];
  a[i][i]=s.cl[i]?x-(s.m[i]-1):x; long r=min<long>(s.m[i]-1,k);for(long t=0;t<r;t++)w.push_back(s.cl[i]?x+1:x); for(int j=0;j<c;j++)if(j!=i)a[i][j]=s.adj[i][j]?-sqrtl((T)s.m[i]*s.m[j]):0;}
 for(int sw=0;sw<80;sw++){T off=0;for(int i=0;i<c;i++)for(int j=0;j<i;j++)off+=a[i][j]*a[i][j];if(off<1e-24)break;for(int p=0;p<c;p++)for(int q=p+1;q<c;q++){if(fabsl(a[p][q])<1e-18)continue;T th=(a[q][q]-a[p][p])/(2*a[p][q]),t=(th>=0?1:-1)/(fabsl(th)+sqrtl(th*th+1)),co=1/sqrtl(t*t+1),si=t*co;for(int z=0;z<c;z++){T x=a[z][p],y=a[z][q];a[z][p]=co*x-si*y;a[z][q]=si*x+co*y;}for(int z=0;z<c;z++){T x=a[p][z],y=a[q][z];a[p][z]=co*x-si*y;a[q][z]=si*x+co*y;}}}
 for(int i=0;i<c;i++)w.push_back(a[i][i]);sort(w.rbegin(),w.rend());T r=m2/2+k*(k+1)/2;for(int i=0;i<k&&i<(int)w.size();i++)r-=w[i];return r;}
int main(int ac,char**v){int k=atoi(v[1]),sec=atoi(v[2]);long cap=atol(v[3]);mt19937_64 g(atoi(v[4]));auto R=[&](long n){return (long)(g()%n);};auto t0=chrono::steady_clock::now();T best=99;S bs{};
 long runs=0;while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<sec){runs++;S s{};s.c=4+R(C-3);do{for(int i=0;i<s.c;i++){s.cl[i]=0;s.m[i]=1+R(3);for(int j=0;j<i;j++)s.adj[i][j]=s.adj[j][i]=R(2);}}while(split(s));T cur=gap(s,k);
  for(int it=0;it<6000;it++){T temp=0.3L*powl(1e-6L,it/6000.0L);S n=s;int q=R(4);int i=R(s.c),j=R(s.c);if(q==0){if(i==j)continue;n.adj[i][j]^=1;n.adj[j][i]=n.adj[i][j];}else if(q==1){double f=exp((R(2001)-1000)/500.0);n.m[i]=min(cap,max(1L,(long)llround(n.m[i]*f)));}else if(q==2){n.m[i]=min(cap,max(1L,n.m[i]+(R(2)?1:-1)));}else {if(R(4))continue;n.cl[i]^=1;}
   if(split(n))continue;T x=gap(n,k);if(x<cur||R(1000000)<1e6L*expl((cur-x)/temp)){s=n;cur=x;if(x<best-1e-12L){best=x;bs=s;}}}}
 printf("k=%d cap=%ld runs=%ld best=%.10Lf  (c=%.10Lf) mult:",k,cap,runs,best,2-sqrtl(2));for(int i=0;i<bs.c;i++)printf(" %s%ld",bs.cl[i]?"K":"",bs.m[i]);printf(" edges:");for(int i=0;i<bs.c;i++)for(int j=0;j<i;j++)if(bs.adj[i][j])printf(" %d%d",j,i);puts("");}
