// Structures on n points: pair colours 0..NC-1 with forbidden triples, optional vertex label (cut side) modulo global flip.
// Emits rooted tables for flag SDP. Discovery only (floating point / hashing); final verification is separate.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef unsigned long long u64; typedef unsigned __int128 u128;
static int NC,LB; static bool bad[10][10][10];
struct G{signed char a[7][7];signed char l[7];};
static u64 code(const G&g,const int*p,int n){u64 c=0;if(LB){int f=g.l[p[0]];for(int j=1;j<n;j++)c=c*2+(g.l[p[j]]^f);}for(int j=1;j<n;j++)for(int i=0;i<j;i++)c=c*NC+g.a[p[i]][p[j]];return c;}
static u64 canon(const G&g,int n){
  array<u64,7>k;u64 d[7];for(int i=0;i<n;i++){int cnt[2][10]={};for(int j=0;j<n;j++)if(i!=j)cnt[LB?(g.l[i]^g.l[j]):0][(int)g.a[i][j]]++;d[i]=0;for(int s=0;s<=LB;s++)for(int c=0;c<NC;c++)d[i]=d[i]*8+cnt[s][c];d[i]*=0x9E3779B97F4A7C15ull;d[i]^=d[i]>>31;}
  for(int i=0;i<n;i++){u64 s=0;for(int j=0;j<n;j++)if(i!=j){u64 z=d[j]*1000003ull+(g.a[i][j]*2+(LB?(g.l[i]^g.l[j]):0))*7919ull+17;z^=z>>13;z*=0x9E3779B97F4A7C15ull;z^=z>>29;s+=z;}k[i]=s*31+d[i];}
  int p[7];for(int i=0;i<n;i++)p[i]=i;sort(p,p+n,[&](int x,int y){return k[x]<k[y];});u64 best=0;
  function<void(int)>rec=[&](int i){if(i==n){best=max(best,code(g,p,n)+1);return;}for(int j=i;j<n&&k[p[j]]==k[p[i]];j++){swap(p[i],p[j]);rec(i+1);swap(p[i],p[j]);}};
  rec(0);return best;}
static vector<vector<G>> lev; static vector<unordered_map<u64,int>> ids;
extern "C" int build(int n,int nc,int lb,const int*fb,int nf){NC=nc;LB=lb;memset(bad,0,sizeof bad);for(int i=0;i<nf;i++){int q[3]={fb[3*i],fb[3*i+1],fb[3*i+2]};sort(q,q+3);do bad[q[0]][q[1]][q[2]]=1;while(next_permutation(q,q+3));}
  lev.assign(n+1,{});ids.assign(n+1,{});G g{};lev[1].push_back(g);ids[1][canon(g,1)]=0;
  for(int m=1;m<n;m++){for(size_t hh=0;hh<lev[m].size();hh++){G h=lev[m][hh];int r[7]={0};G q=h;for(int lab=0;lab<=LB;lab++){q.l[m]=lab;function<void(int)>rec=[&](int i){if(i==m){u64 c=canon(q,m+1);if(ids[m+1].emplace(c,(int)lev[m+1].size()).second)lev[m+1].push_back(q);return;}
      for(int c=0;c<NC;c++){bool ok=1;for(int j=0;j<i&&ok;j++)if(bad[(int)h.a[i][j]][c][r[j]])ok=0;if(!ok)continue;r[i]=c;q.a[i][m]=q.a[m][i]=c;rec(i+1);}};rec(0);}}
    fprintf(stderr,"level %d: %zu\n",m+1,lev[m+1].size());}
  return lev[n].size();}
extern "C" int count(int n){return lev[n].size();}
extern "C" void get(int n,int i,int*out,int*lab){for(int a=0;a<n;a++){lab[a]=lev[n][i].l[a];for(int b=0;b<n;b++)out[a*n+b]=lev[n][i].a[a][b];}}
extern "C" int idof(int n,const int*in,const int*lab){G g{};for(int a=0;a<n;a++){g.l[a]=LB?lab[a]:0;for(int b=0;b<n;b++)g.a[a][b]=in[a*n+b];}auto it=ids[n].find(canon(g,n));return it==ids[n].end()?-1:it->second;}
extern "C" void idofs(int n,long cnt,const int*in,const int*lab,int*out){
  #pragma omp parallel for schedule(static)
  for(long t=0;t<cnt;t++)out[t]=idof(n,in+t*n*n,lab+t*n);}
// local search for a cut: W symmetric edge masses (ordered), minimise sum W_ij (s_i s_j+(q-s_i)(q-s_j))/q^2
extern "C" double sep(int n,const double*W,int q,int tries,unsigned seed,int*best,double*all,int*alls,const int*init,int ninit){
  double bv=1e18;
  #pragma omp parallel for schedule(dynamic)
  for(int tr=0;tr<tries;tr++){mt19937 r(seed*7919u+tr);vector<double>s(n);int md=tr%3;for(auto&x:s)x=md==0?(r()%2):md==1?(r()%3)/2.0:(r()%(q+1))/(double)q;
    if(tr<ninit)for(int i=0;i<n;i++)s[i]=init[tr*n+i]/(double)q;
    vector<double>L(n);for(int i=0;i<n;i++){L[i]=0;for(int j=0;j<n;j++)if(j!=i)L[i]+=W[i*n+j]*(2*s[j]-1);}
    for(int it=0;it<200;it++){bool ch=0;for(int ii=0;ii<n;ii++){int i=r()%n;if(it>50)i=ii;
        double b=s[i],bc=2*L[i]*b+W[i*n+i]*2*b*(b-1);for(int z=0;z<=q;z++){double x=(double)z/q,c=2*L[i]*x+W[i*n+i]*2*x*(x-1);if(c<bc-1e-15){bc=c;b=x;}}
        if(b!=s[i]){double d=2*(b-s[i]);for(int j=0;j<n;j++)if(j!=i)L[j]+=W[i*n+j]*d;s[i]=b;ch=1;}}if(!ch&&it>50)break;}
    double v=0;for(int i=0;i<n;i++)for(int j=0;j<n;j++)v+=W[i*n+j]*(s[i]*s[j]+(1-s[i])*(1-s[j]));
    all[tr]=v;for(int i=0;i<n;i++)alls[tr*n+i]=(int)lround(s[i]*q);
  }
  for(int t=0;t<tries;t++)if(all[t]<bv){bv=all[t];memcpy(best,alls+t*n,n*sizeof(int));}
  return bv;}
// ---- blocks
struct Blk{int s,e,type;vector<u64> flags;unordered_map<u64,int> id;};
static vector<Blk> B; static vector<array<int,5>> coo; static vector<array<int,5>> ecoo; static vector<array<int,3>> ind;
// flag code: labels of ext relative to flip f, colours to roots and between ext; minimal over ext permutations
static u64 fcode(const G&g,const int*r,int s,const int*x,int e,int f){
  int q[7];for(int i=0;i<s;i++)q[i]=r[i];int p[4];for(int i=0;i<e;i++)p[i]=i;u64 best=~0ull;
  do{for(int i=0;i<e;i++)q[s+i]=x[p[i]];u64 c=0;if(LB)for(int j=s;j<s+e;j++)c=c*2+(g.l[q[j]]^f);for(int j=s;j<s+e;j++)for(int i=0;i<j;i++)c=c*NC+g.a[q[i]][q[j]];best=min(best,c);}while(next_permutation(p,p+e));return best;}
extern "C" int blocks(int n,int smin){B.clear();coo.clear();ecoo.clear();ind.clear();map<pair<int,u64>,int> bid;int idp[7]={0,1,2,3,4,5,6};
  for(int s=n-2;s>=smin;s-=2){int c=s==0?1:(int)lev[s].size();for(int t=0;t<c;t++){Blk b;b.s=s;b.e=(n-s)/2;b.type=t;bid[{s,s==0?0:code(lev[s][t],idp,s)}]=B.size();B.push_back(b);}}
  for(auto&b:B){G g{};if(b.s>=1)g=lev[b.s][b.type];int s=b.s,e=b.e;int f=s?g.l[0]:0;set<u64> S;
    function<void(int,int)> rec=[&](int v,int i){if(v==s+e){int x[4];for(int k=0;k<e;k++)x[k]=s+k;S.insert(fcode(g,idp,s,x,e,f));return;}
      if(i==0)for(int lab=0;lab<=LB;lab++){g.l[v]=lab;if(v==0){rec(v+1,0);continue;}
        for(int c=0;c<NC;c++){g.a[0][v]=g.a[v][0]=c;rec(v,1);}}
      else if(i==v){rec(v+1,0);}
      else for(int c=0;c<NC;c++){bool ok=1;for(int j=0;j<i&&ok;j++)if(bad[(int)g.a[i][j]][c][(int)g.a[v][j]])ok=0;if(!ok)continue;g.a[i][v]=g.a[v][i]=c;rec(v,i+1);}};
    rec(s,0);for(u64 c:S){b.id[c]=b.flags.size();b.flags.push_back(c);}}
  int H=lev[n].size();
  #pragma omp parallel
  {vector<array<int,5>> lc,le;vector<array<int,3>> li;
  #pragma omp for schedule(dynamic,16)
  for(int h=0;h<H;h++){const G&g=lev[n][h];int p[7];for(int i=0;i<n;i++)p[i]=i;map<array<int,3>,int> A,E;map<int,int> I;
    do{for(int s=n-2;s>=smin;s-=2){int e=(n-s)/2;auto it=bid.find({s,s==0?0:code(g,p,s)});if(it==bid.end())continue;
        bool srt=1;for(int i=1;i<e;i++)if(p[s+i]<p[s+i-1]||p[s+e+i]<p[s+e+i-1])srt=0;if(!srt)continue;int w=e==1?1:e==2?4:36;
        Blk&b=B[it->second];for(int f=(s?g.l[p[0]]:0);f<=(s?g.l[p[0]]:LB);f++){int i=b.id.at(fcode(g,p,s,p+s,e,f)),j=b.id.at(fcode(g,p,s,p+s+e,e,f));A[{it->second,i,j}]+=w;
        if(e==1){I[it->second]++;if(g.a[p[s]][p[s+1]]==1)E[{it->second,i,j}]+=1;}}}
    }while(next_permutation(p,p+n));
    for(auto&x:A)lc.push_back({x.first[0],h,x.first[1],x.first[2],x.second});for(auto&x:E)le.push_back({x.first[0],h,x.first[1],x.first[2],x.second});for(auto&x:I)li.push_back({x.first,h,x.second});}
  #pragma omp critical
  {coo.insert(coo.end(),lc.begin(),lc.end());ecoo.insert(ecoo.end(),le.begin(),le.end());ind.insert(ind.end(),li.begin(),li.end());}}
  sort(coo.begin(),coo.end());sort(ecoo.begin(),ecoo.end());sort(ind.begin(),ind.end());return B.size();}
extern "C" void binfo(int b,int*o){o[0]=B[b].s;o[1]=B[b].e;o[2]=B[b].type;o[3]=B[b].flags.size();}
extern "C" void bflags(int b,u64*o){for(size_t i=0;i<B[b].flags.size();i++)o[i]=B[b].flags[i];}
extern "C" long ncoo(int w){return w==0?coo.size():w==1?ecoo.size():ind.size();}
extern "C" void gcoo(int w,int*o){if(w==0)memcpy(o,coo.data(),coo.size()*20);else if(w==1)memcpy(o,ecoo.data(),ecoo.size()*20);else memcpy(o,ind.data(),ind.size()*12);}
// Stationarity tables. For every orbit h and ordering p: marked root p[0], further points p[1..m-1], label-free type of (p0;p1..p_{m-1}) up to permuting p1..; y=p[m].
// key = label-free canonical code of the marked m-point structure. value A: count; B: count with p0-y a monochromatic edge.
static vector<array<int,4>> st; static map<u64,int> stid;
static u64 mcode(const G&g,const int*p,int m){int q[7];for(int i=0;i<m;i++)q[i]=i;u64 best=0;do{u64 c=0;for(int j=1;j<m;j++)for(int i=0;i<j;i++)c=c*NC+g.a[p[q[i]]][p[q[j]]];best=max(best,c);}while(next_permutation(q+1,q+m));return best;}
extern "C" int stat(int n,int m){st.clear();stid.clear();int H=lev[n].size();
  vector<map<u64,array<int,2>>> loc(H);
  #pragma omp parallel for schedule(dynamic,16)
  for(int h=0;h<H;h++){const G&g=lev[n][h];int p[7];for(int i=0;i<n;i++)p[i]=i;do{u64 c=mcode(g,p,m);auto&z=loc[h][c];z[0]++;if(g.a[p[0]][p[m]]==1&&g.l[p[0]]==g.l[p[m]])z[1]++;}while(next_permutation(p,p+n));}
  for(int h=0;h<H;h++)for(auto&x:loc[h])stid.emplace(x.first,0);int c=0;for(auto&x:stid)x.second=c++;
  for(int h=0;h<H;h++)for(auto&x:loc[h])st.push_back({stid[x.first],h,x.second[0],x.second[1]});return c;}
extern "C" long nstat(){return st.size();}
extern "C" void gstat(int*o,u64*keys){memcpy(o,st.data(),st.size()*16);int i=0;for(auto&x:stid)keys[i++]=x.first;}
// number of ordered pairs (p,q) that are monochromatic edges
extern "C" void monoe(int n,int*o){for(size_t h=0;h<lev[n].size();h++){const G&g=lev[n][h];int c=0;for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j&&g.a[i][j]==1&&g.l[i]==g.l[j])c++;o[h]=c;}}
// Schur complement helper: S_{hg} += tr(M_h X M_g Z) with M symmetric sparse given as coo sorted by h
extern "C" void schur(int H,int n,long nnz,const int*hh,const int*ii,const int*jj,const double*vv,const double*X,const double*Z,double*S){
  vector<long> st;vector<int> hs;for(long t=0;t<nnz;t++)if(t==0||hh[t]!=hh[t-1]){st.push_back(t);hs.push_back(hh[t]);}st.push_back(nnz);int K=hs.size();
  #pragma omp parallel
  {vector<double> U(n*n);
  #pragma omp for schedule(dynamic,8)
  for(int a=0;a<K;a++){fill(U.begin(),U.end(),0.0);
    for(long t=st[a];t<st[a+1];t++){const double*x=X+(long)ii[t]*n,*z=Z+(long)jj[t]*n;double v=vv[t];for(int r=0;r<n;r++){double w=v*x[r];double*u=&U[r*n];for(int c=0;c<n;c++)u[c]+=w*z[c];}}
    double*row=S+(long)hs[a]*H;
    for(int b=a;b<K;b++){double s=0;for(long t=st[b];t<st[b+1];t++)s+=vv[t]*U[(long)ii[t]*n+jj[t]];row[hs[b]]+=s;}}}}
