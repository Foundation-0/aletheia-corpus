// SA over (B,h,e): B simple graph on n verts, h(v) pendant leaves, e(v) exits into a K4-tree 4-regular environment (vacancy v0).
#include <bits/stdc++.h>
using namespace std;
static double v0; static const double L4=log(2.0)/4;
struct G{int n; unsigned adj[20]; int h[20],e[20];};
static double D,P; static double wA[20],wI[20]; static int cap_[20];
struct Ev{const G&g;double D=0,P=0;double wa[20],wi[20];int cap[20],deg[20];
 Ev(const G&g):g(g){double s=0;for(int v=0;v<g.n;v++){int d=__builtin_popcount(g.adj[v]);wa[v]=pow(v0,g.e[v]);wi[v]=wa[v]*pow(0.5,g.h[v]);cap[v]=d+g.h[v]+g.e[v]-4;deg[v]=0;}
  rec(0,0,1.0);reci(0,0,1.0);}
 void rec(int v,unsigned A,double w){if(v==g.n){D+=w;return;}rec(v+1,A,w);
  if(cap[v]<0)return;unsigned N=g.adj[v]&A;int d=__builtin_popcount(N);if(d>cap[v])return;
  for(unsigned m=N;m;m&=m-1){int u=__builtin_ctz(m);if(deg[u]+1>cap[u])return;}
  for(unsigned m=N;m;m&=m-1)deg[__builtin_ctz(m)]++;deg[v]=d;rec(v+1,A|1u<<v,w*wa[v]);
  for(unsigned m=N;m;m&=m-1)deg[__builtin_ctz(m)]--;}
 void reci(int v,unsigned A,double w){if(v==g.n){P+=w;return;}reci(v+1,A,w);if(!(g.adj[v]&A))reci(v+1,A|1u<<v,w*wi[v]);}
};
bool conn(const G&g){unsigned s=1,f=1;while(f){unsigned nf=0;for(unsigned m=f;m;m&=m-1)nf|=g.adj[__builtin_ctz(m)];f=nf&~s;s|=f;}return s==(1u<<g.n)-1;}
int nontriv(const G&g){int k=0;for(int v=0;v<g.n;v++){int d=__builtin_popcount(g.adj[v])+g.e[v]+g.h[v];if(g.h[v]||d!=4)k++;}return k;}
bool ok(const G&g){for(int v=0;v<g.n;v++){int d=__builtin_popcount(g.adj[v])+g.e[v]+g.h[v];if(d<4)return false;}return nontriv(g)&&conn(g);}
double f(const G&g){Ev E(g);double s=0;for(int v=0;v<g.n;v++)s+=__builtin_popcount(g.adj[v])+g.e[v]+2*g.h[v]-4;return log(E.D)-log(E.P)-s*L4;}
void pr(const G&g,double x){printf("f=%.6f n=%d ",x,g.n);for(int v=0;v<g.n;v++){printf("[%d:",v);for(int u=0;u<g.n;u++)if(g.adj[v]>>u&1&&u>v)printf("%d,",u);printf(" h%d e%d]",g.h[v],g.e[v]);}puts("");fflush(stdout);}
int main(int c,char**a){int seed=atoi(a[1]),n=atoi(a[2]);int mode=atoi(a[3]);double secs=atof(a[4]); // mode bit0: allow exits; bit1: exclude K6; 
 mt19937 r(seed);auto U=[&](){return r()/4294967296.0;};
 double v=.77;for(int i=0;i<200;i++)v=(1+3*v)/(2+3*v);v0=v;
 double best=-1e9;G bg;auto t0=chrono::steady_clock::now();
 auto el=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 while(el()<secs){G g;g.n=n;do{memset(g.adj,0,sizeof g.adj);double p=(2.5+2*U())/n;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(U()<p||j==i-1)g.adj[i]|=1u<<j,g.adj[j]|=1u<<i;for(int i=0;i<n;i++){g.h[i]=g.e[i]=0;int d=__builtin_popcount(g.adj[i]);while(d<4){if((mode&1)&&U()<.7)g.e[i]++;else g.h[i]++;d++;}}if(!nontriv(g))g.h[0]++;}while(!ok(g));
  double cur=f(g);int IT=n<=8?60000:n<=11?20000:6000;for(int it=0;it<IT&&el()<secs;it++){double T=.05*pow(.002,double(it)/IT);G q=g;int k=1+r()%3;while(k--){int m=r()%6;int i=r()%n,j=r()%n;if(m<=2){if(i==j)continue;q.adj[i]^=1u<<j;q.adj[j]^=1u<<i;if(q.adj[i]>>j&1){for(int x:{i,j})if(U()<.8){if(q.h[x]&&(U()<.5||!q.e[x]))q.h[x]--;else if(q.e[x])q.e[x]--;}}else for(int x:{i,j})if(U()<.8){if((mode&1)&&U()<.5)q.e[x]++;else if(q.h[x]<4)q.h[x]++;}}
   else if(m==3){if(q.h[i]&&U()<.5)q.h[i]--;else if(q.h[i]<4)q.h[i]++;}else if(m==4&&(mode&1)){if(q.e[i]&&U()<.5)q.e[i]--;else q.e[i]++;}else if(m==5&&(mode&1)){if(q.h[i]){q.h[i]--;q.e[i]++;}else if(q.e[i]){q.e[i]--;q.h[i]++;}}}
   if(!ok(q))continue;if(n==6){bool k6=true;for(int i=0;i<6;i++)if(__builtin_popcount(q.adj[i])!=5||q.h[i]||q.e[i])k6=false;if(k6)continue;}
   double x=f(q);if(x>=cur||U()<exp((x-cur)/T)){g=q;cur=x;if(cur>best+1e-9){best=cur;bg=g;}}}}
 pr(bg,best);}
