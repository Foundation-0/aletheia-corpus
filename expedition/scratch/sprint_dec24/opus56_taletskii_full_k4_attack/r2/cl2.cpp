// SA over closed graphs with super-vertices. type 0:O 4 ports act1 size1; 1:W 2 ports act 4/9 size 8; 2:U leaf 3 ports size 2; 3: U2 two leaves 2 ports size 3
#include <bits/stdc++.h>
using namespace std;typedef unsigned U32;static int n;static U32 adj[32];static int ty[32],e[32];
static const int port[4]={4,2,3,2},sz[4]={1,8,2,7};static const double aD[4]={1,4./9,1,5./11},aP[4]={1,4./9,.5,5./11},ld[4]={0,0,1,0};
static const double*A;
static double Z(U32 S){double mult=1;int bv=-1,bd=0;for(U32 m=S;m;m&=m-1){int v=__builtin_ctz(m);int d=__builtin_popcount(adj[v]&S);if(d==0){mult*=1+A[ty[v]];S&=~(1u<<v);}else if(d>bd){bd=d;bv=v;}}
 if(bv<0)return mult;U32 R=S&~(1u<<bv);return mult*(Z(R)+A[ty[bv]]*Z(R&~adj[bv]));}
int main(int c,char**a){int seed=atoi(a[1]);n=atoi(a[2]);double pen=atof(a[3]),secs=atof(a[4]);int IT=atoi(a[5]);double T0=atof(a[6]);int U2=c>7?atoi(a[7]):0;mt19937 r(seed*7919+n);auto U=[&](){return r()/4294967296.0;};
 auto t0=chrono::steady_clock::now();auto el=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};double L4=log(2.0)/4;
 double f=0;int size=0;auto F=[&](){U32 s=1;U32 fr=1;while(fr){U32 nf=0;for(U32 m=fr;m;m&=m-1)nf|=adj[__builtin_ctz(m)];fr=nf&~s;s|=fr;}
   if(s!=(n==32?~0u:(1u<<n)-1))return -1e9;double L=0;size=0;int def=0;for(int i=0;i<n;i++){L+=ld[ty[i]];size+=sz[ty[i]];def+=e[i];}
   if(L==0||def)return -1e9;A=aD;double d=Z(s);A=aP;double p=Z(s);f=log(d/p)-L*L4;return min(f/ (1),1e-5)-pen*size;};
 double best=-1e8,bf=0;int bz=0;string bs;double bestf=-1;
 while(el()<secs){vector<pair<int,int>>ed;for(;;){memset(adj,0,sizeof adj);int tot=0;int nu=0;for(int i=0;i<n;i++){double x=U();ty[i]=i<2?2:x<.25?1:0;}
   vector<int>st;for(int i=0;i<n;i++){e[i]=0;for(int k=0;k<port[ty[i]];k++)st.push_back(i);}if(st.size()&1)continue;shuffle(st.begin(),st.end(),r);bool ok=true;ed.clear();
   for(size_t i=0;i<st.size()&&ok;i+=2){int x=st[i],y=st[i+1];size_t t=0;while((x==y||(adj[x]>>y&1))&&t<50){size_t j=i+1+r()%(st.size()-i-1);swap(st[i+1],st[j]);y=st[i+1];t++;}if(x==y||(adj[x]>>y&1))ok=false;else{adj[x]|=1u<<y;adj[y]|=1u<<x;ed.push_back({x,y});}}
   if(ok&&F()>-1e8)break;}
  double cur=F();for(int it=0;it<IT;it++){if((it&255)==0&&el()>secs)break;double T=T0*pow(.002,double(it)/IT);U32 sa[32];int st[32];memcpy(sa,adj,sizeof adj);memcpy(st,ty,sizeof ty);auto se=ed;
   auto rem=[&](int i){auto p=ed[i];adj[p.first]&=~(1u<<p.second);adj[p.second]&=~(1u<<p.first);ed[i]=ed.back();ed.pop_back();return p;};
   auto add=[&](int x,int y){if(x==y||(adj[x]>>y&1))return false;adj[x]|=1u<<y;adj[y]|=1u<<x;ed.push_back({x,y});return true;};
   bool ok=true;int mv=r()%12;if(mv>=10){int v=r()%n;if(ty[v]==1)ty[v]=3;else if(ty[v]==3)ty[v]=1;else ok=false;}else if(mv<8){auto p=rem(r()%ed.size());auto q=rem(r()%ed.size());if(r()&1)swap(q.first,q.second);ok=add(p.first,q.first)&&add(p.second,q.second);}
   else if(mv==8){// O<->W swap types between: O gets W: drop two edges & join
     int v=r()%n;if(ty[v]==0){vector<int>nb;for(U32 m=adj[v];m;m&=m-1)nb.push_back(__builtin_ctz(m));shuffle(nb.begin(),nb.end(),r);for(int k=0;k<2;k++){for(size_t i=0;i<ed.size();i++)if((ed[i].first==v&&ed[i].second==nb[k])||(ed[i].second==v&&ed[i].first==nb[k])){rem(i);break;}}ok=add(nb[0],nb[1]);ty[v]=1;}
     else if(ty[v]==1||ty[v]==3){int i=r()%ed.size();if(ed[i].first==v||ed[i].second==v)ok=false;else{auto p=rem(i);ok=add(p.first,v)&&add(p.second,v);ty[v]=0;}}else ok=false;}
   else {int v=r()%n,w=r()%n;if(ty[v]==ty[w])ok=false;else{ // relabel swap via type exchange when ports equal, else exchange positions partially
      if(port[ty[v]]==port[ty[w]])swap(ty[v],ty[w]);else{int hi=port[ty[v]]>port[ty[w]]?v:w,lo=hi==v?w:v;int d=port[ty[hi]]-port[ty[lo]];for(int k=0;k<d&&ok;k++){int cnt=0,ii=-1;for(size_t i=0;i<ed.size();i++){int x=ed[i].first==hi?ed[i].second:ed[i].second==hi?ed[i].first:-1;if(x>=0&&x!=lo&&!(adj[lo]>>x&1)&&(int)(r()%(++cnt))==0)ii=i;}if(ii<0)ok=false;else{int x=ed[ii].first==hi?ed[ii].second:ed[ii].first;rem(ii);ok=add(lo,x);}}swap(ty[hi],ty[lo]);}}}
   double x=ok?F():-1e9;if(x>-1e8&&(x>=cur||U()<exp((x-cur)/T))){cur=x;if(f>bestf)bestf=f;if(cur>best+1e-12){best=cur;bf=f;bz=size;ostringstream o;for(int v=0;v<n;v++){o<<"["<<v<<"OWUX"[ty[v]]<<":";for(int u=v+1;u<n;u++)if(adj[v]>>u&1)o<<u<<",";o<<"]";}bs=o.str();}}
   else{memcpy(adj,sa,sizeof adj);memcpy(ty,st,sizeof ty);ed=se;}}}
 printf("size=%d f=%.7f maxf=%.7f n=%d %s\n",bz,bf,bestf,n,bs.c_str());}
