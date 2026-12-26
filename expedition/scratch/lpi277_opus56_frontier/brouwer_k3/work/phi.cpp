// EXPLORATION: minimise Phi_l(H,Delta)= e(H)+l(l+1)/2 - S_l(L(H)-diag Delta), Delta in {0..D}^n, over (H,Delta) whose hub blow-up is non-split
#include "gen.hpp"
#include <cmath>
#include <cstdio>
#include <cstdlib>
using M = std::array<std::array<double,12>,12>;
static void eig(M a,int n,std::array<double,12>&w){ for(int sw=0;sw<60;sw++){double off=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)off+=a[i][j]*a[i][j]; if(off<1e-22)break;
 for(int p=0;p<n;p++)for(int q=p+1;q<n;q++){ if(std::fabs(a[p][q])<1e-15)continue; double th=(a[q][q]-a[p][p])/(2*a[p][q]),t=(th>=0?1:-1)/(std::fabs(th)+std::sqrt(th*th+1)),c=1/std::sqrt(t*t+1),s=t*c;
 for(int k=0;k<n;k++){double x=a[k][p],y=a[k][q];a[k][p]=c*x-s*y;a[k][q]=s*x+c*y;} for(int k=0;k<n;k++){double x=a[p][k],y=a[q][k];a[p][k]=c*x-s*y;a[q][k]=s*x+c*y;}}}
 for(int i=0;i<n;i++)w[i]=a[i][i]; std::sort(w.begin(),w.begin()+n,std::greater<double>());}
int main(int c,char**v){int N=atoi(v[1]),D=atoi(v[2]);std::vector<u64>L{0};
 for(int n=2;n<=N;n++){L=extend(L,n); struct R{double p;u64 g;long d;bool operator<(const R&o)const{return p<o.p;}}; std::array<std::vector<R>,12>best;
 #pragma omp parallel for schedule(dynamic,16)
 for(size_t i=0;i<L.size();i++){Gr g=unpack(L[i],n);int m=0;M a{};for(int x=0;x<n;x++){int d=__builtin_popcount(g.a[x]);m+=d;a[x][x]=d;for(int y=0;y<n;y++)if(g.a[x]>>y&1)a[x][y]=-1;}m/=2;
  std::vector<u32>Ks; for(u32 K=0;K<(1u<<n);K++){bool ok=true;for(int x=0;x<n&&ok;x++)ok=(K>>x&1)?((g.a[x]|1u<<x)&K)==K:(g.a[x]&~K)==0; if(ok)Ks.push_back(K);}
  long T=1;for(int x=0;x<n;x++)T*=D+1; for(long t=0;t<T;t++){u32 nz=0;M b=a;long q=t;for(int x=0;x<n;x++){int dl=q%(D+1);q/=D+1;if(dl)nz|=1u<<x;b[x][x]-=dl;} bool sp=false;for(u32 K:Ks)if(!(K&nz))sp=true; if(sp)continue;
   std::array<double,12>w;eig(b,n,w);double s=0;for(int l=0;l<=n;l++){if(l)s+=w[l-1];double p=m+l*(l+1)/2.0-s;
    if(best[l].size()<5||p<best[l].back().p-1e-9){
    #pragma omp critical
    {auto&B=best[l];bool dup=false;for(auto&r:B)if(std::fabs(r.p-p)<1e-9)dup=true;if(!dup){B.push_back({p,L[i],t});std::sort(B.begin(),B.end());if(B.size()>5)B.pop_back();}}}}}}
 printf("|H|=%d\n",n);for(int l=0;l<=n;l++){printf(" l=%d:",l);for(auto&r:best[l]){printf(" %.6f",r.p);} if(!best[l].empty()){auto r=best[l][0];Gr g=unpack(r.g,n);printf("  H:");for(int x=0;x<n;x++)for(int y=0;y<x;y++)if(g.a[x]>>y&1)printf("%d%d ",y,x);printf("D:");long q=r.d;for(int x=0;x<n;x++){printf("%ld",q%(D+1));q/=D+1;}}puts("");}fflush(stdout);}}
