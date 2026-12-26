// label-cone classification: patterns on n points with at most m nonzero values
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef vector<int> Row;
int m;
static void prim(Row&r){int g=0;for(int x:r)g=__gcd(g,abs(x));if(!g)return;for(int x:r)if(x){if(x<0)g=-g;break;}for(int&x:r)x/=g;}
vector<Row> sorted_rays(int k){ // strictly increasing positive primitive solutions
  vector<Row> rows;
  for(int c=0;c<k;c++)for(int a=0;a<c;a++)for(int b=a;b<c;b++){Row r(k,0);r[a]++;r[b]++;r[c]--;prim(r);rows.push_back(r);}
  typedef vector<Row> F; set<F> lev; lev.insert(F());
  auto piv=[&](const Row&r){int i=0;while(!r[i])i++;return i;};
  for(int s=0;s<k-1;s++){set<F> nx;for(auto&f:lev)for(auto r:rows){
     for(auto&b:f){int p=piv(b);if(r[p]){int x=r[p],y=b[p];for(int i=0;i<k;i++)r[i]=r[i]*y-b[i]*x;prim(r);}}
     bool z=true;for(int x:r)if(x)z=false;if(z)continue;int p=piv(r);
     F g=f;for(auto&b:g)if(b[p]){int x=b[p],y=r[p];for(int i=0;i<k;i++)b[i]=b[i]*y-r[i]*x;prim(b);}
     g.push_back(r);bool ok=true;
     // in gap coordinates (x_i = g_0+..+g_i, g>0) each row needs both signs
     for(auto&b:g){bool P=0,N=0;int t=0;for(int i=k-1;i>=0;i--){t+=b[i];P|=t>0;N|=t<0;}if(!P||!N)ok=false;}
     if(!ok)continue;sort(g.begin(),g.end());nx.insert(g);}
   lev.swap(nx);}
  set<Row> out;for(auto&f:lev){vector<char> isp(k,0);for(auto&b:f)isp[piv(b)]=1;int fr=0;while(fr<k&&isp[fr])fr++;
    ll l=1;for(auto&b:f){ll y=b[piv(b)];l=l/__gcd(l,y)*y;}Row v(k);v[fr]=l;bool ok=true;
    for(auto&b:f){int p=piv(b);v[p]=-b[fr]*l/b[p];}for(int i=0;i<k;i++)if(v[i]<=(i?v[i-1]:0))ok=false;if(ok){prim(v);out.insert(v);}}
  return vector<Row>(out.begin(),out.end());}
typedef array<unsigned char,8> Vec;
vector<Vec> V; atomic<long> nodes{0};
typedef vector<unsigned char> Pat; // n*n labels
struct St{int n;Pat c;};
Pat canon(int n,const Pat&c){
  vector<int> cnt(m+1,0);for(auto x:c)cnt[x]++;
  vector<vector<int>> inv(n);for(int i=0;i<n;i++){for(int j=0;j<n;j++)if(j!=i)inv[i].push_back(cnt[c[i*n+j]]*1000+cnt[c[j*n+i]]*2+(c[i*n+j]==0)*100000+(c[j*n+i]==0)*200000);sort(inv[i].begin(),inv[i].end());}
  for(int rep=0;rep<2;rep++){map<vector<int>,int> id;for(auto&x:inv)id[x];int t=0;for(auto&x:id)x.second=t++;vector<vector<int>> n2(n);
   for(int i=0;i<n;i++){n2[i].push_back(id[inv[i]]);vector<int> w;for(int j=0;j<n;j++)if(j!=i)w.push_back(id[inv[j]]*1000000+cnt[c[i*n+j]]*1000+cnt[c[j*n+i]]*2+(c[i*n+j]==0)+500*(c[j*n+i]==0));sort(w.begin(),w.end());n2[i].insert(n2[i].end(),w.begin(),w.end());}inv=n2;}
  vector<int> p(n);iota(p.begin(),p.end(),0);stable_sort(p.begin(),p.end(),[&](int a,int b){return inv[a]<inv[b];});
  vector<int> cls(n);for(int i=1;i<n;i++)cls[i]=cls[i-1]+(inv[p[i]]!=inv[p[i-1]]);
  Pat best;vector<int> q(n);vector<char> us(n,0);
  // dfs; order entries by shells so prefix comparable
  vector<unsigned char> cur;cur.reserve(n*n);
  function<void(int,vector<int>,int)> go=[&](int k,vector<int> mp,int nl){
    if(k==n){if(best.empty()||cur<best)best=cur;return;}
    for(int t=0;t<n;t++)if(!us[t]&&cls[t]==cls[k]){us[t]=1;q[k]=p[t];auto mq=mp;int l=nl;size_t sz=cur.size();
      for(int i=0;i<k;i++)for(int d=0;d<2;d++){int x=d?c[q[i]*n+q[k]]:c[q[k]*n+q[i]];if(mq[x]<0)mq[x]=l++;cur.push_back(mq[x]);}
      bool bad=false;if(!best.empty()){int cmp=memcmp(cur.data(),best.data(),cur.size());bad=cmp>0;}
      if(!bad)go(k+1,mq,l);cur.resize(sz);us[t]=0;}};
  vector<int> mp(m+1,-1);mp[0]=0;go(0,mp,1);
  Pat o(n*n,0);size_t z=0;for(int k=0;k<n;k++)for(int i=0;i<k;i++){o[k*n+i]=best[z++];o[i*n+k]=best[z++];}
  return o;}
bool sep(const vector<int>&L){ // all labels nonzero, distinct
  unsigned long long need=0;int t=0;static thread_local int id[10][10];static thread_local int lm=0;if(lm!=m){lm=m;t=0;for(int a=0;a<=m;a++)for(int b=a+1;b<=m;b++)id[a][b]=t++;}
  int tot=m*(m+1)/2;unsigned long long full=(1ULL<<tot)-1;
  for(int x:L){auto&v=V[x];for(int a=0;a<=m;a++)for(int b=a+1;b<=m;b++)if(v[a]!=v[b])need|=1ULL<<id[a][b];if(need==full)return true;}return false;}
int main(int ac,char**av){m=atoi(av[1]);int nmax=atoi(av[2]);
  auto t0=chrono::steady_clock::now();
  for(int k=1;k<=m;k++){auto R=sorted_rays(k);printf("k=%d sorted rays %zu t=%.1f\n",k,R.size(),chrono::duration<double>(chrono::steady_clock::now()-t0).count());fflush(stdout);
    // all maps labels -> {0..k} onto {1..k}
    long tot=1;for(int i=0;i<m;i++)tot*=k+1;
    #pragma omp parallel
    {vector<Vec> W;
    #pragma omp for schedule(static) nowait
    for(long t=0;t<tot;t++){int f[8]={0};long u=t;int seen=0;for(int i=1;i<=m;i++){f[i]=u%(k+1);u/=k+1;seen|=1<<f[i];}
      if((seen|1)!=(1<<(k+1))-1)continue;for(auto&r:R){Vec v{};for(int i=1;i<=m;i++)v[i]=f[i]?r[f[i]-1]:0;W.push_back(v);}}
    #pragma omp critical
    V.insert(V.end(),W.begin(),W.end());}}
  printf("V=%zu\n",V.size());fflush(stdout);
  typedef map<Pat,pair<Pat,vector<int>>> MP; MP cur;{vector<int> all(V.size());iota(all.begin(),all.end(),0);cur[Pat(1,0)]={Pat(1,0),all};}
  for(int n=1;n<nmax;n++){MP nx;
    vector<pair<Pat,vector<int>>*> cv;for(auto&x:cur)cv.push_back(&x.second);
    #pragma omp parallel for schedule(dynamic,1)
    for(size_t zt=0;zt<cv.size()*(m+1);zt++){size_t zz=zt/(m+1);int a0=zt%(m+1);const Pat&c=cv[zz]->first;const vector<int>&L=cv[zz]->second;MP loc;
      // live & positions
      int um=0;for(auto x:c)um=max(um,(int)x);
      vector<pair<int,int>> lab(n);
      function<void(int,const vector<int>&,int)> go=[&](int i,const vector<int>&LL,int u){
        if(i==n){int N=n+1;Pat o(N*N,0);for(int a=0;a<n;a++)for(int b=0;b<n;b++)o[a*N+b]=c[a*n+b];
          for(int a=0;a<n;a++){o[n*N+a]=lab[a].first;o[a*N+n]=lab[a].second;}Pat q=canon(N,o);if(!loc.count(q))loc[q]={o,LL};return;}
        for(int a=0;a<=min(m,u+1);a++){if(i==0&&a!=a0)continue;int u1=max(u,a);for(int b=0;b<=min(m,u1+1);b++)if(a!=b){
          vector<int> M;for(int x:LL){auto&v=V[x];int y;if(i==0){if(v[a]&&v[b])continue;}else{y=v[lab[0].first]-v[lab[0].second]-(v[c[i*n]]-v[c[i]]);if(max(y,0)!=v[a]||max(-y,0)!=v[b])continue;}M.push_back(x);}
          nodes++;if(!sep(M))continue;lab[i]={a,b};go(i+1,M,max(u1,b));}}};
      go(0,L,um);
      #pragma omp critical
      {for(auto&x:loc)if(!nx.count(x.first))nx[x.first]=move(x.second);loc.clear();}}
    cur.swap(nx);map<int,int> h;for(auto&c:cur)h[*max_element(c.first.begin(),c.first.end())+1]++;
    printf("n=%d patterns %zu :",n+1,cur.size());for(auto&x:h)printf(" |D|=%d:%d",x.first,x.second);
    printf(" nodes=%ld",nodes.load());printf("  t=%.1f\n",chrono::duration<double>(chrono::steady_clock::now()-t0).count());fflush(stdout);
    if(cur.empty())break;
    if(cur.size()<=12)for(auto&cc:cur){auto&c=cc.first;int N=n+1;for(int i=0;i<N;i++){for(int j=0;j<N;j++)printf("%d",c[i*N+j]);printf(" ");}puts("");}
  }}
