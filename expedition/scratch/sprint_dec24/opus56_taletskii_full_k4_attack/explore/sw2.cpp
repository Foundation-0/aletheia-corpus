// class {1,4}: B with d_B+h+e=4 everywhere; D=weighted i. edge-switch SA. args seed n leaves exits secs
#include <bits/stdc++.h>
using namespace std;typedef unsigned U32;
static int n;static U32 adj[32];static int h[32],e[32];static double pw[5];
static double cntrec(U32 S,bool lam){ // weighted independent sets in S
 double mult=1;
 // pick max degree vertex
 int bv=-1,bd=0;for(U32 m=S;m;m&=m-1){int v=__builtin_ctz(m);int d=__builtin_popcount(adj[v]&S);if(d==0){mult*=1+pw[e[v]]*(lam?ldexp(1.0,-h[v]):1.0);S&=~(1u<<v);}else if(d>bd){bd=d;bv=v;}}
 if(bv<0)return mult;double w=pw[e[bv]]*(lam?ldexp(1.0,-h[bv]):1.0);
 return mult*(cntrec(S&~(1u<<bv),lam)+w*cntrec(S&~(1u<<bv)&~adj[bv],lam));}
static bool conn(){U32 s=1,f=1;while(f){U32 nf=0;for(U32 m=f;m;m&=m-1)nf|=adj[__builtin_ctz(m)];f=nf&~s;s|=f;}return s==(n==32?~0u:(1u<<n)-1);}
int main(int c,char**a){int seed=atoi(a[1]);n=atoi(a[2]);int L=atoi(a[3]),E=atoi(a[4]);double secs=atof(a[5]);mt19937 r(seed);auto U=[&](){return r()/4294967296.0;};
 double v=.77;for(int i=0;i<200;i++)v=(1+3*v)/(2+3*v);if(c>6)v=atof(a[6]);pw[0]=1;for(int i=1;i<5;i++)pw[i]=pw[i-1]*v;
 if((4*n-L-E)%2){puts("parity");return 0;}
 auto t0=chrono::steady_clock::now();auto el=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 double L4=log(2.0)/4;U32 full=(n==32?~0u:(1u<<n)-1);
 int obj=c>7?atoi(a[7]):0;auto F=[&](){if(obj==1){int w=0;while(!h[w])w++;double z=cntrec(full,false);return cntrec(full&~(1u<<w),false)/z-0.76759187;}if(obj==2){for(int w=0;w<n;w++)if(h[w]==1)return -1.0;}return log(cntrec(full,false))-log(cntrec(full,true))-L*L4;};
 // stub owners: edges list of (x,y) where y>=0 vertex, y=-1 leaf, y=-2 exit
 double best=-1e9;string bs;
 while(el()<secs){vector<int>st;vector<pair<int,int>>ed;
  for(int tries=0;;tries++){st.clear();for(int i=0;i<n;i++)for(int k=0;k<4;k++)st.push_back(i);for(int i=0;i<L;i++)st.push_back(-1);for(int i=0;i<E;i++)st.push_back(-2);
   // sequential random matching w/ retries
   memset(adj,0,sizeof adj);memset(h,0,sizeof h);memset(e,0,sizeof e);ed.clear();shuffle(st.begin(),st.end(),r);bool good=true;
   // put specials first
   stable_sort(st.begin(),st.end(),[](int x,int y){return (x<0)>(y<0);});
   while(!st.empty()&&good){int x=st.front();st.erase(st.begin());bool f=false;for(int t=0;t<60&&!f;t++){if(st.empty())break;int j=r()%st.size();int y=st[j];if(y<0)continue;if(x>=0&&(y==x||(adj[x]>>y&1)))continue;f=true;st.erase(st.begin()+j);if(x==-1)h[y]++;else if(x==-2)e[y]++;else adj[x]|=1u<<y,adj[y]|=1u<<x;ed.push_back({y,x});}good=f;}
   if(good&&conn())break;}
  double cur=F();int IT=n<=12?40000:n<=18?30000:30000;double T0=.004;
  for(int it=0;it<IT&&el()<secs;it++){double T=T0*pow(.003,double(it)/IT);
   int i=r()%ed.size(),j=r()%ed.size();if(i==j)continue;auto p=ed[i],q=ed[j];
   if(r()&1&&p.second>=0)swap(p.first,p.second);if(r()&1&&q.second>=0)swap(q.first,q.second);
   // new pairs (p.first,q.second),(q.first,p.second)
   pair<int,int>np={p.first,q.second},nq={q.first,p.second};
   auto apply=[&](pair<int,int>z,int s){int x=z.first,y=z.second;if(y==-1)h[x]+=s;else if(y==-2)e[x]+=s;else{if(s>0){adj[x]|=1u<<y;adj[y]|=1u<<x;}else{adj[x]&=~(1u<<y);adj[y]&=~(1u<<x);}}};
   apply(p,-1);apply(q,-1);auto valid=[&](pair<int,int>z){return z.second<0||(z.first!=z.second&&!(adj[z.first]>>z.second&1));};
   bool okk=false;if(valid(np)){apply(np,1);if(valid(nq)){apply(nq,1);okk=true;if(conn()){double x=F();if(x>=cur||U()<exp((x-cur)/T)){cur=x;ed[i]=np;ed[j]=nq;if(cur>best+1e-10){best=cur;ostringstream o;for(int v=0;v<n;v++){o<<"["<<v<<":";for(int u=v+1;u<n;u++)if(adj[v]>>u&1)o<<u<<",";if(h[v])o<<" h"<<h[v];if(e[v])o<<" e"<<e[v];o<<"]";}bs=o.str();}continue;}}apply(nq,-1);}apply(np,-1);}
   apply(p,1);apply(q,1);}}
 printf("n=%d L=%d E=%d f=%.7f %s\n",n,L,E,best,bs.c_str());}
