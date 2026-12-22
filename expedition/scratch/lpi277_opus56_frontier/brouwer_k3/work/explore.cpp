// floating-point EXPLORATION ONLY: min gap_k over non-split graphs, all k, and min of limit functional Phi
#include "gen.hpp"
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <map>
using M = std::array<std::array<double,12>,12>;
static void eig(M a,int n,std::array<double,12>&w){ for(int sw=0;sw<60;sw++){double off=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)off+=a[i][j]*a[i][j]; if(off<1e-22)break;
 for(int p=0;p<n;p++)for(int q=p+1;q<n;q++){ if(std::fabs(a[p][q])<1e-15)continue; double th=(a[q][q]-a[p][p])/(2*a[p][q]),t=(th>=0?1:-1)/(std::fabs(th)+std::sqrt(th*th+1)),c=1/std::sqrt(t*t+1),s=t*c;
 for(int k=0;k<n;k++){double x=a[k][p],y=a[k][q];a[k][p]=c*x-s*y;a[k][q]=s*x+c*y;} for(int k=0;k<n;k++){double x=a[p][k],y=a[q][k];a[p][k]=c*x-s*y;a[q][k]=s*x+c*y;}}}
 for(int i=0;i<n;i++)w[i]=a[i][i]; std::sort(w.begin(),w.begin()+n,std::greater<double>());}
static void pr(const Gr&g){ for(int i=0;i<g.n;i++)for(int j=0;j<i;j++)if(g.a[i]>>j&1)printf("%d%d ",j,i);}
int main(int c,char**v){ int N=c>1?atoi(v[1]):8; std::vector<u64> L{0};
 for(int n=2;n<=N;n++){ L=extend(L,n); printf("n=%d graphs=%zu\n",n,L.size()); std::array<std::vector<std::pair<double,u64>>,12> best;
 #pragma omp parallel for schedule(dynamic,256)
 for(size_t i=0;i<L.size();i++){Gr g=unpack(L[i],n); if(is_split(g))continue; M a{}; int m=0; for(int x=0;x<n;x++){int d=__builtin_popcount(g.a[x]);m+=d;a[x][x]=d;for(int y=0;y<n;y++)if(g.a[x]>>y&1)a[x][y]=-1;} m/=2; std::array<double,12>w; eig(a,n,w);
  double s=0; for(int k=1;k<n;k++){s+=w[k-1]; double gp=m+k*(k+1)/2.0-s;
   #pragma omp critical
   {auto&b=best[k]; if(b.size()<4||gp<b.back().first-1e-12){b.push_back({gp,L[i]});std::sort(b.begin(),b.end()); if(b.size()>4)b.pop_back();}} } }
 for(int k=1;k<n;k++){printf(" k=%d:",k); for(auto&p:best[k]){printf(" %.6f[",p.first);if(&p-&best[k][0]<2)pr(unpack(p.second,n));printf("]");}puts("");} fflush(stdout);} }
