// SA over arbitrary connected graphs on n vertices with arbitrary degrees, exact D4,i in double; objective (ln D4 - ln i) - beta*S under S constraint
#include <bits/stdc++.h>
using namespace std;typedef unsigned U;static int n;static U adj[24];static int cap_[24],dg[24],e[24],KK=4;static double pw[12];static double DD;
static void rec(int v,U A,double w=1){if(v==n){DD+=w;return;}rec(v+1,A,w);if(cap_[v]<0)return;U N=adj[v]&A;int d=__builtin_popcount(N);if(d>cap_[v])return;for(U m=N;m;m&=m-1){int u=__builtin_ctz(m);if(dg[u]>=cap_[u])return;}
 for(U m=N;m;m&=m-1)dg[__builtin_ctz(m)]++;dg[v]=d;rec(v+1,A|1u<<v,w*pw[e[v]]);for(U m=N;m;m&=m-1)dg[__builtin_ctz(m)]--;}
static double Z(U S){if(!S)return 1;int v=__builtin_ctz(S);U R=S&(S-1);if(!(adj[v]&R))return (1+pw[e[v]])*Z(R);return Z(R)+pw[e[v]]*Z(R&~adj[v]);}
int main(int c,char**a){int seed=atoi(a[1]);n=atoi(a[2]);double beta=atof(a[3]);int mode=atoi(a[4]);double secs=atof(a[5]);int IT=atoi(a[6]);int ex=c>7?atoi(a[7]):0;if(c>8)KK=atoi(a[8]);pw[0]=1;for(int i=1;i<12;i++)pw[i]=pw[i-1]*.77123;
 // mode 0: S<=0 ; mode 1: S>0 excluding K6 ; mode -1: S<0 ; mode 7: S any, max degree >=7
 mt19937 r(seed*7919+n*131+mode);auto R=[&](){return r()/4294967296.0;};auto t0=chrono::steady_clock::now();auto el=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};int S;
 auto F=[&](){U s=1,f=1;while(f){U nf=0;for(U m=f;m;m&=m-1)nf|=adj[__builtin_ctz(m)];f=nf&~s;s|=f;}if(s!=(1u<<n)-1)return -1e9;S=0;int mx=0,ne=0;bool all4=true;for(int i=0;i<n;i++){int d=__builtin_popcount(adj[i])+e[i];ne+=e[i];if(d>11)return -1e9;S+=d-KK;cap_[i]=d-KK;mx=max(mx,d);if(d!=KK)all4=false;}
  if(all4)return -1e9;if(KK==4&&n==6&&S==6&&ne==0&&mx==5)return -1e9;if(mode==0&&S>0)return -1e9;if(mode==-1&&S>=0)return -1e9;if(mode==1&&S<=0)return -1e9;if(mode==7&&mx<7)return -1e9;if(mode==8&&(mx<7||S>0))return -1e9;DD=0;rec(0,0);return log(DD)-log(Z((1u<<n)-1))-beta*S;};
 double best=-1e8;string bs;while(el()<secs){double cur=-1e9;int tr=0;memset(e,0,sizeof e);while(cur<-1e8&&el()<secs){double p=min(1.,(2.5+3*R())/(n-1));memset(adj,0,sizeof adj);for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(R()<p)adj[i]|=1u<<j,adj[j]|=1u<<i;if(mode>=7){for(int j=1;j<n;j++)if(!(adj[0]>>j&1)&&__builtin_popcount(adj[0])<7)adj[0]|=1u<<j,adj[j]|=1;}cur=F();}
  for(int it=0;it<IT;it++){if((it&63)==0&&el()>secs)break;double T=.15*pow(.003,double(it)/IT);U sa[24];int se[24];memcpy(sa,adj,sizeof adj);memcpy(se,e,sizeof e);if(ex&&r()%3==0){int i=r()%n;if(e[i]&&r()%2)e[i]--;else e[i]++;}int k=1+r()%3;bool sw=r()%4==0;
   if(sw){int i=r()%n,j=r()%n;int x=r()%n;if(i!=j&&(adj[i]>>j&1)&&x!=i&&x!=j&&!(adj[i]>>x&1)){adj[i]^=1u<<j;adj[j]^=1u<<i;adj[i]^=1u<<x;adj[x]^=1u<<i;}}
   else while(k--){int i=r()%n,j=r()%n;if(i==j)continue;adj[i]^=1u<<j;adj[j]^=1u<<i;}
   double x=F();if(x>-1e8&&(x>=cur||R()<exp((x-cur)/T))){cur=x;if(cur>best+1e-10){best=cur;ostringstream o;o<<"S="<<S<<" ln="<<(cur+beta*S)<<" rate="<<(S?(cur+beta*S)/S:0)<<" ";for(int v=0;v<n;v++){o<<v<<":";for(int u=v+1;u<n;u++)if(adj[v]>>u&1)o<<u<<",";if(e[v])o<<"e"<<e[v];o<<" ";}bs=o.str();}}else{memcpy(adj,sa,sizeof adj);memcpy(e,se,sizeof e);}}}
 printf("mode=%d n=%d beta=%g obj=%.6f %s\n",mode,n,beta,best,bs.c_str());}
