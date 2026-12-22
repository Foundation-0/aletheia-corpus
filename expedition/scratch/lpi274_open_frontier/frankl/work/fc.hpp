// Exact FC-family decision (Poonen criterion) by LP cutting planes + branch and min-cut.
#pragma once
#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
typedef unsigned long long u64; typedef long long ll;
#ifndef NW
#define NW 2
#endif
#define MX (64*NW)
struct BS{u64 a[NW];BS(){for(int i=0;i<NW;i++)a[i]=0;}
 bool get(int i)const{return a[i>>6]>>(i&63)&1;} void set(int i){a[i>>6]|=1ULL<<(i&63);}
 BS operator&(const BS&o)const{BS r;for(int i=0;i<NW;i++)r.a[i]=a[i]&o.a[i];return r;}
 BS operator|(const BS&o)const{BS r;for(int i=0;i<NW;i++)r.a[i]=a[i]|o.a[i];return r;}
 BS minus(const BS&o)const{BS r;for(int i=0;i<NW;i++)r.a[i]=a[i]&~o.a[i];return r;}
 bool any()const{for(int i=0;i<NW;i++)if(a[i])return true;return false;} int cnt()const{int r=0;for(int i=0;i<NW;i++)r+=__builtin_popcountll(a[i]);return r;}
 bool operator==(const BS&o)const{for(int i=0;i<NW;i++)if(a[i]!=o.a[i])return false;return true;}
 bool operator<(const BS&o)const{for(int i=NW-1;i>=0;i--)if(a[i]!=o.a[i])return a[i]<o.a[i];return false;}};
#define FORB(i,b) for(int _w=0;_w<NW;_w++)for(u64 _x=(b).a[_w];_x;_x&=_x-1)if(int i=_w*64+__builtin_ctzll(_x);1)
inline BS addgen(const BS&K,int g){ // K union-closed; return closure of K with g (K should contain 0 to include g)
 BS r=K;FORB(k,K)r.set(k|g);return r;}
struct Solver{
 int m,N;vector<int>G;BS K0;ll c[MX];ll nodes=0;ll limit=0;
 Solver(int m,vector<int>g):m(m),N(1<<m),G(g){K0=BS();K0.set(0);for(int s:G)K0=addgen(K0,s);}
 bool compat(const BS&A){FORB(t,A)for(int g:G)if(!A.get(t|g))return false;return true;}
 BS close(BS A){// union closure with G absorption
  BS R;vector<int>gens;FORB(t,A)gens.push_back(t);
  sort(gens.begin(),gens.end(),[](int x,int y){return __builtin_popcount(x)<__builtin_popcount(y);});
  for(int t:gens){if(R.get(t))continue;BS n=R;FORB(r,R)n.set(r|t);FORB(k,K0)n.set(k|t);R=n;}
  return R;}
 ll cost(const BS&A){ll s=0;FORB(t,A)s+=c[t];return s;}
 // min-cut; returns value and closure (min side)
 ll mincut(const vector<int>&neg,const vector<BS>&reach,const BS&pos,BS&sel){
  int n=neg.size();static thread_local ll f[MX][MX];static thread_local ll rs[MX],rp[MX];
  ll tot=0,flow=0;for(int i=0;i<n;i++){rs[i]=-c[neg[i]];tot+=rs[i];memset(f[i],0,sizeof(ll)*N);}
  FORB(p,pos)rp[p]=c[p];
  // greedy
  for(int i=0;i<n;i++){BS r=reach[i]&pos;FORB(p,r){if(!rs[i])break;ll d=min(rs[i],rp[p]);if(d){rs[i]-=d;rp[p]-=d;f[i][p]+=d;flow+=d;}}}
  while(true){ // BFS augment
   static thread_local int prevP[MX],prevN[MX];vector<int>q;vector<char>seen(n,0);BS sp;
   for(int i=0;i<n;i++)if(rs[i]>0){q.push_back(i);seen[i]=1;prevN[i]=-1;}
   int end=-1;
   for(size_t h=0;h<q.size()&&end<0;h++){int i=q[h];BS r=(reach[i]&pos).minus(sp);
    FORB(p,r){if(end>=0)break;sp.set(p);prevP[p]=i;if(rp[p]>0){end=p;break;}
     for(int j=0;j<n;j++)if(!seen[j]&&f[j][p]>0){seen[j]=1;prevN[j]=p;q.push_back(j);}}}
   if(end<0){sel=BS();for(int i=0;i<n;i++)if(seen[i]){sel.set(neg[i]);}sel=sel|sp;break;}
   ll d=rp[end];int p=end;while(true){int i=prevP[p];if(prevN[i]<0){d=min(d,rs[i]);break;}p=prevN[i];d=min(d,f[i][p]);}
   rp[end]-=d;p=end;while(true){int i=prevP[p];f[i][p]+=d;if(prevN[i]<0){rs[i]-=d;break;}p=prevN[i];f[i][p]-=d;}
   flow+=d;}
  return flow-tot;}
 ll best;BS bestA;bool deep; // find violated: cost<0

 vector<vector<int>> autos; // permutations acting on subsets (tables of size N), including identity; must preserve c and G
 int strong=6;
 struct Ev{bool inf;ll v;BS full;};
 // lower bound for the state: I included (closed), K absorbing family, X excluded
 Ev eval(const BS&I,const BS&K,const BS&X){
  nodes++;if(limit&&nodes>limit)throw 1;Ev e;e.inf=false;
  if((I&X).any()){e.inf=true;e.v=LLONG_MAX;return e;}
  vector<int>neg;vector<BS>reach;BS pos;ll base=cost(I);
  for(int t=0;t<N;t++){if(I.get(t))continue;if(c[t]>0){pos.set(t);continue;}if(c[t]==0)continue;
   BS r;FORB(k,K)r.set(t|k);if((r&X).any())continue;neg.push_back(t);reach.push_back(r);}
  pos=pos.minus(X);BS sel;e.v=base+mincut(neg,reach,pos,sel);
  e.full=I;for(size_t i=0;i<neg.size();i++)if(sel.get(neg[i]))e.full=e.full|reach[i];
  return e;}
 bool rec(const BS&I,const BS&K,const BS&X,const Ev&e,const vector<int>&H){
  if(e.inf||e.v>=best)return false;
  BS cl=close(e.full);ll cc=(cl&X).any()?LLONG_MAX:cost(cl);
  if(cc<best){best=cc;bestA=cl;if(!deep)return true;}
  if(cc==e.v)return false;
  vector<pair<ll,int>>cand;
  FORB(s,e.full)if(!I.get(s)){ll n=0;FORB(t,e.full)if(!e.full.get(s|t))n+=1+(c[s|t]>0?c[s|t]:0);if(n)cand.push_back({-n,s});}
  sort(cand.begin(),cand.end());if((int)cand.size()>strong)cand.resize(strong);
  bool have=false;double bsc=0;int bs=-1;Ev b1,b2;BS bI,bK,bX;
  for(auto&pr:cand){int s=pr.second;BS I2=I;FORB(k,K)I2.set(s|k);FORB(i,I)I2.set(s|i);BS K2=addgen(K,s);BS I3=I2;FORB(i,I2)FORB(k,K2)I3.set(i|k);
   Ev e1=eval(I3,K2,X);BS X2=X;X2.set(s);for(int h:H)X2.set(autos[h][s]);Ev e2=eval(I,K,X2);
   double g1=(e1.v>=best?(double)(best-e.v):(double)(e1.v-e.v)),g2=(e2.v>=best?(double)(best-e.v):(double)(e2.v-e.v));
   double sc=(g1+0.01)*(g2+0.01);
   if(!have||sc>bsc){have=true;bsc=sc;bs=s;b1=e1;b2=e2;bI=I3;bK=K2;bX=X2;}
   if(e1.v>=best&&e2.v>=best)return false;}
  if(!have)return false;
  vector<int>H1;for(int h:H)if(autos[h][bs]==bs)H1.push_back(h);
  if(rec(bI,bK,X,b1,H1))return true;
  if(b2.v>=best)return false;
  return rec(I,K,bX,b2,H);}
 // returns true if violated found
 bool oracle(const vector<ll>&w,BS&A,bool dp=false){ll W=0;for(ll x:w)W+=x;for(int s=0;s<N;s++){c[s]=-W;for(int i=0;i<m;i++)if(s>>i&1)c[s]+=2*w[i];}
  best=0;deep=dp;vector<int>H(autos.size());iota(H.begin(),H.end(),0);Ev e=eval(BS(),K0,BS());rec(BS(),K0,BS(),e,H);if(best<0){A=bestA;return true;}return false;}
};
struct LPRes{mpq_class t;vector<mpq_class>w,lam;};
// maximize t: sum_i w_i a[j][i] >= t, w in simplex
inline LPRes game(const vector<vector<ll>>&a,int m){
 int n=a.size();ll K=0;for(auto&r:a)for(ll x:r)K=max(K,-x);K+=1;
 vector<vector<mpq_class>>T(m,vector<mpq_class>(n+m+1));vector<mpq_class>z(n+m+1);vector<int>B(m);
 for(int i=0;i<m;i++){for(int j=0;j<n;j++)T[i][j]=mpq_class((long)(a[j][i]+K));T[i][n+i]=1;T[i][n+m]=1;B[i]=n+i;}
 for(int j=0;j<n;j++)z[j]=-1;
 int it=0;
 while(true){int e=-1;if(it++<200){for(int j=0;j<n+m;j++)if(z[j]<0&&(e<0||z[j]<z[e]))e=j;}else for(int j=0;j<n+m;j++)if(z[j]<0){e=j;break;}
  if(e<0)break;int l=-1;mpq_class br;for(int i=0;i<m;i++)if(T[i][e]>0){mpq_class r=T[i][n+m]/T[i][e];if(l<0||r<br||(r==br&&B[i]<B[l])){l=i;br=r;}}
  mpq_class pv=T[l][e];for(auto&x:T[l])if(x!=0)x/=pv;
  for(int i=0;i<m;i++)if(i!=l&&T[i][e]!=0){mpq_class q=T[i][e];for(int j=0;j<=n+m;j++)if(T[l][j]!=0)T[i][j]-=q*T[l][j];}
  {mpq_class q=z[e];for(int j=0;j<=n+m;j++)if(T[l][j]!=0)z[j]-=q*T[l][j];}B[l]=e;}
 LPRes R;mpq_class v=z[n+m];R.t=1/v-mpq_class((long)K);R.w.resize(m);R.lam.assign(n,0);for(int i=0;i<m;i++)R.w[i]=z[n+i]/v;for(int i=0;i<m;i++)if(B[i]<n)R.lam[B[i]]=T[i][n+m]/v;return R;}
struct FCRes{bool fc;vector<ll>w;vector<BS>fam;vector<ll>lam;ll nodes;int iters;};
inline vector<ll>vec(const BS&A,int m){vector<ll>r(m,0);ll n=A.cnt();for(int i=0;i<m;i++)r[i]=-n;FORB(t,A)for(int i=0;i<m;i++)if(t>>i&1)r[i]+=2;return r;}
inline int permset(int s,const int*p,int m){int r=0;for(int i=0;i<m;i++)if(s>>i&1)r|=1<<p[i];return r;}
inline FCRes decide(int m,const vector<int>&G,const vector<BS>&warm,ll limit=0){
 Solver S(m,G);S.limit=limit;
 vector<vector<int>>aut;{vector<int>p(m);iota(p.begin(),p.end(),0);set<int>gs(G.begin(),G.end());do{bool ok=true;for(int g:G)if(!gs.count(permset(g,p.data(),m))){ok=false;break;}if(ok)aut.push_back(p);}while(next_permutation(p.begin(),p.end()));}
 for(auto&p:aut){vector<int>t(1<<m);for(int s=0;s<1<<m;s++)t[s]=permset(s,p.data(),m);S.autos.push_back(t);}
 vector<vector<ll>>a;vector<BS>fam;set<vector<ll>>seen;
 auto add=[&](const BS&A){for(auto&p:aut){BS B;FORB(t,A)B.set(permset(t,p.data(),m));auto v=vec(B,m);if(seen.insert(v).second){a.push_back(v);fam.push_back(B);}}};
 for(auto&A:warm)if(S.compat(A))add(A);
 if(a.empty()){BS A;A.set((1<<m)-1);add(A);} FCRes R;R.iters=0;
 while(true){R.iters++;LPRes L=game(a,m);
  if(L.t<0){R.fc=false;mpz_class d=1;for(auto&x:L.lam)d=lcm(d,x.get_den());for(size_t j=0;j<a.size();j++)if(L.lam[j]!=0){R.fam.push_back(fam[j]);mpq_class y=L.lam[j]*d;R.lam.push_back(y.get_num().get_si());}R.nodes=S.nodes;return R;}
  // average w over aut
  vector<mpq_class>w(m);for(auto&p:aut)for(int i=0;i<m;i++)w[p[i]]+=L.w[i];
  mpz_class d=1;for(auto&x:w){x.canonicalize();d=lcm(d,x.get_den());}vector<ll>wi(m);ll g=0;for(int i=0;i<m;i++){mpq_class y=w[i]*d;wi[i]=y.get_num().get_si();g=__gcd(g,wi[i]);}for(auto&x:wi)x/=g;
  BS A;if(!S.oracle(wi,A)){R.fc=true;R.w=wi;R.nodes=S.nodes;return R;}
  add(A);}
}
