// Moment-matrix builder (floating/search side, not trusted).
// reads problem on stdin, writes binary-ish text files with prefix argv[1]. U=argv[2]
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <map>
#include <unordered_map>
#include <algorithm>
#include <thread>
#include <mutex>
#include <atomic>
#include <string>
#include <cmath>
#include <array>
using namespace std;
typedef uint16_t M; // mode: x(7) y(7) s(1), offset 32
static inline M md(int x,int y,int s){return (M)((((x+48)<<7|(y+48))<<1)|s);}
static inline int X(M m){return (m>>8)-48;} static inline int Y(M m){return ((m>>1)&127)-48;} static inline int S(M m){return m&1;}
const int MX=10;
struct Mono{ uint8_t nc,na; M c[MX],a[MX]; Mono(){memset(this,0,sizeof *this);} 
 bool operator<(const Mono&o)const{if(nc!=o.nc)return nc<o.nc;if(na!=o.na)return na<o.na;for(int i=0;i<nc;i++)if(c[i]!=o.c[i])return c[i]<o.c[i];for(int i=0;i<na;i++)if(a[i]!=o.a[i])return a[i]<o.a[i];return false;} bool operator==(const Mono&o)const{return !memcmp(this,&o,sizeof *this);} };
struct H{size_t operator()(const Mono&m)const{const uint64_t*p=(const uint64_t*)&m;uint64_t h=1469598103934665603ULL;for(size_t i=0;i<sizeof(Mono)/8;i++){h^=p[i];h*=0x9E3779B97F4A7C15ULL;h^=h>>29;}uint16_t t;memcpy(&t,(const char*)&m+sizeof(Mono)-2,2);return h^(t*1099511628211ULL);}};
static int srt(M*t,int n){int s=1;for(int i=1;i<n;i++){int j=i;M v=t[i];while(j&&t[j-1]>v){t[j]=t[j-1];s=-s;j--;}t[j]=v;if(j&&t[j-1]==v)return 0;}return s;}
typedef vector<pair<Mono,double>> Poly;
template<class F> static void mul(const Mono&p,const Mono&q,F f){ // c+_A c_B c+_C c_D
  int com[MX],cj[MX],n=0;for(int i=0;i<p.na;i++)for(int j=0;j<q.nc;j++)if(p.a[i]==q.c[j]){com[n]=i;cj[n]=j;n++;}
  for(int S_=0;S_<(1<<n);S_++){ M B[MX],C[MX];int nb=p.na,nc=q.nc,sg=1;memcpy(B,p.a,sizeof B);memcpy(C,q.c,sizeof C);
    for(int t=0;t<n;t++)if(S_>>t&1){int i=0;while(B[i]!=p.a[com[t]])i++;int j=0;while(C[j]!=q.c[cj[t]])j++;
      if((nb-1-i+j)&1)sg=-sg;for(int k=i;k+1<nb;k++)B[k]=B[k+1];nb--;for(int k=j;k+1<nc;k++)C[k]=C[k+1];nc--;}
    if((nb*nc)&1)sg=-sg;
    if(p.nc+nc>MX||nb+q.na>MX){fprintf(stderr,"overflow\n");exit(1);}
    Mono r;r.nc=p.nc+nc;memcpy(r.c,p.c,p.nc*sizeof(M));memcpy(r.c+p.nc,C,nc*sizeof(M));int s1=srt(r.c,r.nc);if(!s1)continue;
    r.na=nb+q.na;memcpy(r.a,B,nb*sizeof(M));memcpy(r.a+nb,q.a,q.na*sizeof(M));int s2=srt(r.a,r.na);if(!s2)continue;
    f(r,sg*s1*s2);} }
static int dag(const Mono&p,Mono&r){r=Mono();r.nc=p.na;r.na=p.nc;memcpy(r.c,p.a,sizeof r.c);memcpy(r.a,p.c,sizeof r.a);return ((p.nc*(p.nc-1)/2+p.na*(p.na-1)/2)&1)?-1:1;}
static const int G4[8][4]={{1,0,0,1},{0,-1,1,0},{-1,0,0,-1},{0,1,-1,0},{-1,0,0,1},{1,0,0,-1},{0,1,1,0},{0,-1,-1,0}};
static int canon(const Mono&p,Mono&best){ if(!p.nc&&!p.na){best=p;return 1;}
  bool have=false;int bs=0;Mono d;int sd=dag(p,d);
  for(int h=0;h<2;h++){const Mono&q=h?d:p;int s0=h?sd:1;
   for(int g=0;g<8;g++){const int*R=G4[g];int xx[2*MX],yy[2*MX],mx=999,my=999,n=q.nc+q.na;
     for(int i=0;i<n;i++){M m=i<q.nc?q.c[i]:q.a[i-q.nc];int x=X(m),y=Y(m);xx[i]=R[0]*x+R[1]*y;yy[i]=R[2]*x+R[3]*y;mx=min(mx,xx[i]);my=min(my,yy[i]);}
     for(int f=0;f<2;f++){Mono r;r.nc=q.nc;r.na=q.na;for(int i=0;i<n;i++){M m=i<q.nc?q.c[i]:q.a[i-q.nc];M z=md(xx[i]-mx,yy[i]-my,S(m)^f);if(i<q.nc)r.c[i]=z;else r.a[i-q.nc]=z;}
       int s=s0*srt(r.c,r.nc)*srt(r.a,r.na);
       if(!have||r<best){best=r;bs=s;have=true;}else if(r==best&&s!=bs)bs=0; else if(r==best&&bs==0)bs=0;}}}
  return bs;}
// careful: sign conflict must persist for the final best only
static int canon2(const Mono&p,Mono&best){ if(!p.nc&&!p.na){best=p;return 1;}
  bool have=false;int pos=0,neg=0;Mono d;int sd=dag(p,d);
  for(int h=0;h<2;h++){const Mono&q=h?d:p;int s0=h?sd:1;
   for(int g=0;g<8;g++){const int*R=G4[g];int xx[2*MX],yy[2*MX],mx=999,my=999,n=q.nc+q.na;
     for(int i=0;i<n;i++){M m=i<q.nc?q.c[i]:q.a[i-q.nc];int x=X(m),y=Y(m);xx[i]=R[0]*x+R[1]*y;yy[i]=R[2]*x+R[3]*y;mx=min(mx,xx[i]);my=min(my,yy[i]);}
     for(int f=0;f<2;f++){Mono r;r.nc=q.nc;r.na=q.na;for(int i=0;i<n;i++){M m=i<q.nc?q.c[i]:q.a[i-q.nc];M z=md(xx[i]-mx,yy[i]-my,S(m)^f);if(i<q.nc)r.c[i]=z;else r.a[i-q.nc]=z;}
       int s=s0*srt(r.c,r.nc)*srt(r.a,r.na);
       if(!have||r<best){best=r;have=true;pos=s>0;neg=s<0;}else if(r==best){if(s>0)pos=1;else neg=1;}}}}
  return (pos&&neg)?0:(pos?1:-1);}
typedef unordered_map<Mono,double,H> Acc;
static void addc(Acc&A,const Mono&m,double v){Mono b;int s=canon2(m,b);if(s)A[b]+=s*v;}
static double U=8;
static Poly comm(const Mono&x,bool withH,double qmu){ // [H,x]; hopping -1, U
  map<Mono,double> out;vector<pair<int,int>> st;for(int i=0;i<x.nc;i++)st.push_back({X(x.c[i]),Y(x.c[i])});for(int i=0;i<x.na;i++)st.push_back({X(x.a[i]),Y(x.a[i])});
  sort(st.begin(),st.end());st.erase(unique(st.begin(),st.end()),st.end());
  auto term=[&](const Mono&t,double v){mul(t,x,[&](const Mono&r,int s){out[r]+=s*v;});mul(x,t,[&](const Mono&r,int s){out[r]-=s*v;});};
  vector<array<int,4>> bd;
  for(auto&p:st){Mono t;t.nc=t.na=2;t.c[0]=t.a[0]=md(p.first,p.second,0);t.c[1]=t.a[1]=md(p.first,p.second,1);term(t,-U);
    int dx[4]={1,-1,0,0},dy[4]={0,0,1,-1};for(int k=0;k<4;k++){pair<int,int> q={p.first+dx[k],p.second+dy[k]};auto a=min(p,q),b=max(p,q);bd.push_back({a.first,a.second,b.first,b.second});}}
  sort(bd.begin(),bd.end());bd.erase(unique(bd.begin(),bd.end()),bd.end());
  for(auto&b:bd)for(int s=0;s<2;s++)for(int o=0;o<2;o++){Mono t;t.nc=t.na=1;t.c[0]=md(b[o?2:0],b[o?3:1],s);t.a[0]=md(b[o?0:2],b[o?1:3],s);term(t,-1.);}
  Poly P;for(auto&k:out)if(k.second)P.push_back(k);return P;}
static Poly raise_(const Mono&x){map<Mono,double> o;
  for(int i=0;i<x.nc;i++)if(S(x.c[i])){Mono r=x;r.c[i]^=1;int s=srt(r.c,r.nc);if(s)o[r]+=s;}
  for(int i=0;i<x.na;i++)if(!S(x.a[i])){Mono r=x;r.a[i]^=1;int s=srt(r.a,r.na);if(s)o[r]-=s;}
  Poly P;for(auto&k:o)if(k.second)P.push_back(k);return P;}
static vector<Mono> lowpre(const Mono&x){vector<Mono> o;
  for(int i=0;i<x.nc;i++)if(!S(x.c[i])){Mono r=x;r.c[i]^=1;if(srt(r.c,r.nc))o.push_back(r);}
  for(int i=0;i<x.na;i++)if(S(x.a[i])){Mono r=x;r.a[i]^=1;if(srt(r.a,r.na))o.push_back(r);}
  return o;}
template<class F> static void par(int n,int T,F f){atomic<int> nx(0);vector<thread> th;for(int t=0;t<T;t++)th.emplace_back([&,t]{for(int i;(i=nx++)<n;)f(i,t);});for(auto&t:th)t.join();}
static void wr(FILE*f,const Mono&m){fprintf(f,"%d %d",m.nc,m.na);for(int i=0;i<m.nc;i++)fprintf(f," %d %d %d",X(m.c[i]),Y(m.c[i]),S(m.c[i]));for(int i=0;i<m.na;i++)fprintf(f," %d %d %d",X(m.a[i]),Y(m.a[i]),S(m.a[i]));fprintf(f,"\n");}
int main(int ac,char**av){ string pre=av[1];U=atof(av[2]);int T=ac>3?atoi(av[3]):8;int maxeom=ac>4?atoi(av[4]):99;
  int nm;if(scanf("%d",&nm)!=1)return 1;vector<Mono> mo(nm);
  for(auto&m:mo){int c,a;if(scanf("%d%d",&c,&a)!=2)return 1;m.nc=c;m.na=a;for(int i=0;i<c+a;i++){int x,y,s;if(scanf("%d%d%d",&x,&y,&s)!=3)return 1;if(i<c)m.c[i]=md(x,y,s);else m.a[i-c]=md(x,y,s);}
    if(!srt(m.c,c)||!srt(m.a,a))return 2;}
  struct Col{vector<pair<int,double>> s,v;};struct Blk{int kind,h,k;vector<Col> c;};
  int nb;if(scanf("%d",&nb)!=1)return 1;vector<Blk> bl(nb);
  for(auto&b:bl){if(scanf("%d%d%d",&b.kind,&b.h,&b.k)!=3)return 1;b.c.resize(b.k);for(auto&c:b.c){for(int w=0;w<2;w++){int n;if(scanf("%d",&n)!=1)return 1;auto&L=w?c.v:c.s;L.resize(n);for(auto&p:L)if(scanf("%d%lf",&p.first,&p.second)!=2)return 1;}}}
  // commutators for G columns
  vector<Poly> K(nm);vector<char> need(nm,0);for(auto&b:bl)if(b.kind)for(auto&c:b.c)for(auto&p:c.v)need[p.first]=1;
  par(nm,T,[&](int i,int){if(need[i])K[i]=comm(mo[i],true,0);});
  struct Ent{int b,i,j;vector<pair<Mono,pair<double,double>>> e;};
  vector<array<int,2>> jobs;for(int b=0;b<nb;b++)for(int j=0;j<bl[b].k;j++)jobs.push_back({b,j});
  vector<vector<Ent>> res(jobs.size());
  par(jobs.size(),T,[&](int q,int){int b=jobs[q][0],j=jobs[q][1];Blk&B=bl[b];auto&R=res[q];
    // image of V_j
    if(!B.kind){ for(int i=0;i<=j;i++){Acc A;for(auto&p:B.c[i].s){Mono d;int sd=dag(mo[p.first],d);for(auto&r:B.c[j].v)mul(d,mo[r.first],[&](const Mono&m,int s){addc(A,m,sd*s*p.second*r.second*B.h);});}
        Ent e;e.b=b;e.i=i;e.j=j;for(auto&k:A)if(fabs(k.second)>1e-12)e.e.push_back({k.first,{k.second,0.}});if(e.e.size())R.push_back(e);} }
    else { // KV_j , entry (i,j) for all i ; symmetrised later
      map<Mono,double> kv;for(auto&r:B.c[j].v)for(auto&t:K[r.first])kv[t.first]+=t.second*r.second;
      for(int i=0;i<B.k;i++){Acc A,A1;for(auto&p:B.c[i].s){Mono d;int sd=dag(mo[p.first],d);
          for(auto&t:kv)if(t.second)mul(d,t.first,[&](const Mono&m,int s){addc(A,m,sd*s*p.second*t.second*B.h);});
          for(auto&r:B.c[j].v){int ch=mo[r.first].nc-mo[r.first].na;if(ch)mul(d,mo[r.first],[&](const Mono&m,int s){addc(A1,m,-ch*sd*s*p.second*r.second*B.h);});}}
        map<Mono,pair<double,double>> z;for(auto&k:A)if(fabs(k.second)>1e-12)z[k.first].first+=k.second;for(auto&k:A1)if(fabs(k.second)>1e-12)z[k.first].second+=k.second;
        Ent e;e.b=b;e.i=min(i,j);e.j=max(i,j);double w=i==j?1.:.5;for(auto&k:z)e.e.push_back({k.first,{k.second.first*w,k.second.second*w}});if(e.e.size())R.push_back(e);} }
  });
  map<Mono,int> ix;ix[Mono()]=0;for(auto&R:res)for(auto&e:R)for(auto&k:e.e)ix.emplace(k.first,0);
  {Mono t;t.nc=t.na=1;t.c[0]=md(0,0,0);t.a[0]=md(1,0,0);Mono b;canon2(t,b);ix.emplace(b,0);t.a[0]=md(0,0,0);canon2(t,b);ix.emplace(b,0);t.nc=t.na=2;t.c[1]=t.a[1]=md(0,0,1);canon2(t,b);ix.emplace(b,0);}
  size_t base=ix.size();
  // SU(2) closure
  struct Row{char t;Mono x;vector<pair<Mono,double>> e;};vector<Row> rows;
  {vector<Mono> fr;for(auto&k:ix)fr.push_back(k.first);unordered_map<Mono,char,H> seenX;
   while(fr.size()){vector<Mono> cand;for(auto&k:fr)for(auto&x:lowpre(k))if(seenX.emplace(x,1).second)cand.push_back(x);
     vector<Row> rr(cand.size());par(cand.size(),T,[&](int i,int){Acc A;for(auto&t:raise_(cand[i]))addc(A,t.first,t.second);rr[i].t='S';rr[i].x=cand[i];for(auto&k:A)if(fabs(k.second)>1e-12)rr[i].e.push_back(k);
        sort(rr[i].e.begin(),rr[i].e.end());});
     fr.clear();for(auto&r:rr)if(r.e.size()){for(auto&k:r.e)if(ix.emplace(k.first,0).second)fr.push_back(k.first);rows.push_back(r);}}}
  size_t clos=ix.size(),nS=rows.size();
  {vector<Mono> cl;for(auto&k:ix)if(k.first.nc<=maxeom)cl.push_back(k.first);vector<Row> rr(cl.size());
   par(cl.size(),T,[&](int i,int){if(!cl[i].nc)return;Acc A;for(auto&t:comm(cl[i],true,0)){Mono b;int s=canon2(t.first,b);if(!s)continue;if(!ix.count(b))return;A[b]+=s*t.second;}
     rr[i].t='H';rr[i].x=cl[i];for(auto&k:A)if(fabs(k.second)>1e-12)rr[i].e.push_back(k);sort(rr[i].e.begin(),rr[i].e.end());});
   for(auto&r:rr)if(r.e.size())rows.push_back(r);}
  int n=0;for(auto&k:ix)k.second=n++;
  // dedupe rows
  {map<vector<pair<int,double>>,int> seen;vector<Row> r2;for(auto&r:rows){vector<pair<int,double>> v;double l=0;for(auto&k:r.e)v.push_back({ix[k.first],k.second});sort(v.begin(),v.end());l=v[0].second;for(auto&k:v)k.second/=l;if(seen.emplace(v,1).second)r2.push_back(r);}
   rows.swap(r2);}
  fprintf(stderr,"classes: products %zu, SU2-closed %zu; rows S %zu total %zu\n",base,clos,nS,rows.size());
  FILE*f=fopen((pre+".cls").c_str(),"w");for(auto&k:ix)wr(f,k.first);fclose(f);
  f=fopen((pre+".ent").c_str(),"wb");for(auto&R:res)for(auto&e:R)for(auto&k:e.e){int32_t h[4]={e.b,e.i,e.j,ix[k.first]};double v[2]={k.second.first,k.second.second};fwrite(h,4,4,f);fwrite(v,8,2,f);}fclose(f);
  f=fopen((pre+".row").c_str(),"w");for(auto&r:rows){fprintf(f,"%c %zu",r.t,r.e.size());for(auto&k:r.e)fprintf(f," %d %.17g",ix[k.first],k.second);fprintf(f," ");wr(f,r.x);}fclose(f);
}
