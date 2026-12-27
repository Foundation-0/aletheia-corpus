// maximize r=P(N(u) vacant) in 4-regular env around u=0 with k neighbours; exits with vacancy v. disconnected parts allowed.
#include <bits/stdc++.h>
using namespace std;typedef unsigned U32;static int n;static U32 adj[32];static int e[32];static double pw[5];
static double Z(U32 S){double mult=1;int bv=-1,bd=0;for(U32 m=S;m;m&=m-1){int v=__builtin_ctz(m);U32 N=adj[v]&S;int d=__builtin_popcount(N);
  if(d==0){mult*=1+pw[e[v]];S&=~(1u<<v);}else if(d>bd){bd=d;bv=v;}}
 if(bv<0)return mult;U32 R=S&~(1u<<bv);return mult*(Z(R)+pw[e[bv]]*Z(R&~adj[bv]));}
static U32 comp(U32 s){U32 f=s;while(f){U32 nf=0;for(U32 m=f;m;m&=m-1)nf|=adj[__builtin_ctz(m)];nf&=~1u;f=nf&~s;s|=f;}return s;}
int main(int c,char**a){int seed=atoi(a[1]);n=atoi(a[2]);int k=atoi(a[3]);double v=atof(a[4]),secs=atof(a[5]);int IT=atoi(a[6]);double T0=atof(a[7]);mt19937 r(seed*7919+n);auto U=[&](){return r()/4294967296.0;};
 pw[0]=1;for(int i=1;i<5;i++)pw[i]=pw[i-1]*v;auto t0=chrono::steady_clock::now();auto el=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 auto F=[&](){U32 S=comp(adj[0]);return Z(S&~adj[0])/Z(S);};
 vector<pair<int,int>>warm;if(c>8){ifstream f(a[8]);string all((istreambuf_iterator<char>(f)),{});size_t i=0;while((i=all.find('[',i))!=string::npos){size_t j=all.find(']',i);string t=all.substr(i+1,j-i-1);int v=atoi(t.c_str());size_t q=t.find(':')+1;while(q<t.size()&&isdigit(t[q])){size_t z;int u=stoi(t.substr(q),&z);warm.push_back({v,u});q+=z+1;}i=j;}}
 double best=-1;string bs;vector<double>finals;long ev=0;
 while(el()<secs){memset(adj,0,sizeof adj);for(int i=1;i<n;i++)e[i]=4;e[0]=0;for(int i=1;i<=k;i++){adj[0]|=1u<<i;adj[i]|=1;e[i]--;}
  auto add=[&](int x,int y){adj[x]|=1u<<y;adj[y]|=1u<<x;e[x]--;e[y]--;};auto del=[&](int x,int y){adj[x]&=~(1u<<y);adj[y]&=~(1u<<x);e[x]++;e[y]++;};
  for(int t=0;t<20*n;t++){int x=1+r()%(n-1),y=1+r()%(n-1);if(x!=y&&e[x]&&e[y]&&!(adj[x]>>y&1))add(x,y);}
  if(warm.size()){memset(adj,0,sizeof adj);for(int i=1;i<n;i++)e[i]=4;e[0]=0;for(auto&p:warm){adj[p.first]|=1u<<p.second;adj[p.second]|=1u<<p.first;if(p.first)e[p.first]--;e[p.second]--;}}
  double cur=F();for(int it=0;it<IT;it++){if((it&255)==0&&el()>secs)break;double T=T0*pow(.003,double(it)/IT);U32 sa[32];int se[32];memcpy(sa,adj,sizeof adj);memcpy(se,e,sizeof e);
   int mv=r()%10;bool okk=false;
   auto rn=[&](){return 1+r()%(n-1);};auto nb=[&](int x){U32 m=adj[x]&~1u;if(!m)return -1;int t=r()%__builtin_popcount(m);while(t--)m&=m-1;return __builtin_ctz(m);};
   if(mv<6){int x=rn(),y=nb(x),p=rn();if(y>0&&p!=x&&p!=y){int q=nb(p);if(q>0&&q!=x&&q!=y&&!(adj[x]>>p&1)&&!(adj[y]>>q&1)){del(x,y);del(p,q);add(x,p);add(y,q);okk=true;}}}
   else if(mv==6){int x=rn(),y=nb(x);if(y>0){del(x,y);okk=true;}}
   else if(mv<=8){int x=rn(),y=rn();if(x!=y&&e[x]&&e[y]&&!(adj[x]>>y&1)){add(x,y);okk=true;}}
   else {int x=rn(),y=nb(x),z=rn();if(y>0&&z!=x&&z!=y&&e[z]&&!(adj[x]>>z&1)){del(x,y);add(x,z);okk=true;}}
   if(!okk)continue;double x=F();ev++;if(x>=cur||U()<exp((x-cur)/T)){cur=x;if(cur>best+1e-12){best=cur;ostringstream o;U32 S=comp(adj[0])|1;for(int v=0;v<n;v++)if(S>>v&1){o<<"["<<v<<":";for(int u=v+1;u<n;u++)if(adj[v]>>u&1)o<<u<<",";if(e[v])o<<" e"<<e[v];o<<"]";}bs=o.str();}}else{memcpy(adj,sa,sizeof adj);memcpy(e,se,sizeof e);}}
  finals.push_back(cur);}
 sort(finals.rbegin(),finals.rend());double L4=log(2.0)/4;
 printf("r=%.8f f1=%.7f f2=%.7f vac=%.7f n=%d k=%d ev=%.1fM runs=%zu 2nd=%.6f %s\n",best,log((1+best)/(1+best/2))-L4,log((1+best)/(1+best/4))-2*L4,1/(1+best),n,k,ev/1e6,finals.size(),finals.size()>1?finals[1]:0,bs.c_str());}
