// enumerate K_{w+1}-free graphs up to iso (vertex extension + canonical form). argv: w nmaxAll nMaximal
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef vector<int> G;
static bool clq(const int*a,int c,int s){if(!s)return true;while(c){int v=__builtin_ctz(c);c&=c-1;if(clq(a,c&a[v],s-1))return true;}return false;}
struct Canon{int n;const int*a;u64 best;
 void refine(int*c){for(;;){vector<pair<vector<int>,int>>k(n);for(int i=0;i<n;i++){vector<int>s;for(int j=0;j<n;j++)if(a[i]>>j&1)s.push_back(c[j]);sort(s.begin(),s.end());s.insert(s.begin(),c[i]);k[i]={s,i};}
   sort(k.begin(),k.end());int nc[16],ch=0;for(int i=0;i<n;i++)nc[k[i].second]=(i&&k[i].first==k[i-1].first)?nc[k[i-1].second]:i;for(int i=0;i<n;i++)if(nc[i]!=c[i])ch=1;memcpy(c,nc,sizeof(int)*n);if(!ch)return;}}
 void rec(int*c0){int c[16];memcpy(c,c0,sizeof(int)*n);refine(c);int cnt[17]={0};for(int i=0;i<n;i++)cnt[c[i]]++;int t=-1;for(int i=0;i<n;i++)if(cnt[i]>1){t=i;break;}
  if(t<0){int p[16];for(int i=0;i<n;i++)p[c[i]]=i;u64 r=0;for(int i=1;i<n;i++)for(int j=0;j<i;j++)r=r<<1|(a[p[i]]>>p[j]&1);best=min(best,r);return;}
  int m=0;for(int i=0;i<n;i++)if(c[i]==t)m|=1<<i;int f=__builtin_ctz(m);bool tw=true;for(int i=0;i<n;i++)if(m>>i&1&&i!=f){int q=(1<<i)|(1<<f);if((a[i]&~q)!=(a[f]&~q))tw=false;}
  for(int i=0;i<n;i++)if(m>>i&1){if(tw&&i!=f)break;int d[16];memcpy(d,c,sizeof(int)*n);for(int j=0;j<n;j++)if((m>>j&1)&&j!=i)d[j]=t+1;rec(d);}}
 u64 run(int N,const int*A){n=N;a=A;best=~0ull;int c[16]={0};rec(c);return best;}};
static void dec(u64 r,int n,int*a){memset(a,0,64);for(int i=n-1;i>0;i--)for(int j=i-1;j>=0;j--){if(r&1){a[i]|=1<<j;a[j]|=1<<i;}r>>=1;}}
int main(int ac,char**v){int w=atoi(v[1]),na=atoi(v[2]),nm=atoi(v[3]);vector<u64>cur={0};
 for(int n=2;n<=nm;n++){bool mx=n>na;int T=16;vector<unordered_set<u64>>S(T*64);vector<mutex>mu(64);vector<unordered_set<u64>>out(64);vector<thread>th;atomic<size_t>ix(0);
  for(int t=0;t<T;t++)th.emplace_back([&]{Canon C;for(;;){size_t i=ix++;if(i>=cur.size())break;int a[16];dec(cur[i],n-1,a);
    vector<int>ok;for(int N=0;N<1<<(n-1);N++)if(!clq(a,N,w))ok.push_back(N);
    for(int N:ok){int b[16];memcpy(b,a,64);if(mx){bool m=true;for(int j=0;j<n-1&&m;j++)if(!(N>>j&1)&&!clq(a,N|1<<j,w))m=false;if(!m)continue;}
     b[n-1]=N;for(int j=0;j<n-1;j++)if(N>>j&1)b[j]|=1<<(n-1);
     if(mx){bool m=true;for(int x=0;x<n&&m;x++)for(int y=0;y<x&&m;y++)if(!(b[x]>>y&1)&&!clq(b,b[x]&b[y],w-1))m=false;if(!m)continue;}
     u64 k=C.run(n,b);int h=(k*0x9E3779B97F4A7C15ull)>>58;lock_guard<mutex>g(mu[h]);out[h].insert(k);}}});
  for(auto&t:th)t.join();vector<u64>nx;for(auto&s:out)nx.insert(nx.end(),s.begin(),s.end());sort(nx.begin(),nx.end());
  char f[99];sprintf(f,"%s_w%d_n%d.txt",mx?"max":"all",w,n);FILE*o=fopen(f,"w");long nmx=0;for(u64 k:nx){int a[16];dec(k,n,a);bool m=true;for(int x=0;x<n&&m;x++)for(int y=0;y<x&&m;y++)if(!(a[x]>>y&1)&&!clq(a,a[x]&a[y],w-1))m=false;nmx+=m;
    fprintf(o,"%d %d",n,(int)m);for(int i=0;i<n;i++)fprintf(o," %d",a[i]);fputs("\n",o);}fclose(o);
  printf("w=%d n=%d %s=%zu maximal=%ld\n",w,n,mx?"maximal-only":"all",nx.size(),nmx);fflush(stdout);if(!mx)cur=nx;else break;}}
