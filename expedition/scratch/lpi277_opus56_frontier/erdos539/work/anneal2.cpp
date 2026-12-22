// Integer-only local search minimizing |(S-S)_+| for S in [0,L)^d, |S| = n.
// Acceptance uses integer thresholds only (no floating point anywhere).
#include <bits/stdc++.h>
using namespace std;
typedef long long ll; typedef unsigned long long ull;
int d, L, n;
static inline ull enc(const int* w){ ull r=0; for(int i=0;i<d;i++) r=r*(ull)(L+1)+(ull)w[i]; return r; }
int countD(const vector<vector<int>>& S){
  static vector<ull> buf; buf.clear(); int w[16];
  for(auto&x:S) for(auto&y:S){ for(int i=0;i<d;i++) w[i]=max(0,x[i]-y[i]); buf.push_back(enc(w)); }
  sort(buf.begin(),buf.end()); return (int)(unique(buf.begin(),buf.end())-buf.begin());
}
int main(int argc,char**argv){
  d=atoi(argv[1]); L=atoi(argv[2]); n=atoi(argv[3]); long iters=atol(argv[4]); unsigned seed=atoi(argv[5]); int restarts=argc>6?atoi(argv[6]):1;
  mt19937_64 rng(seed); int gbest=INT_MAX; vector<vector<int>> gS;
  for(int rs=0;rs<restarts;rs++){
  set<vector<int>> cur;
  while((int)cur.size()<n){ vector<int> p(d); for(auto&c:p) c=rng()%L; cur.insert(p); }
  vector<vector<int>> S(cur.begin(),cur.end());
  int c=countD(S), best=c; auto bestS=S;
  for(long it=0;it<iters;it++){
    // temperature in units of 1/1000: accept worsening by delta with prob ~ T/(T+1000*delta)
    ll T = 3000LL*(iters-it)/iters + 30;
    int k=rng()%n; vector<int> p=S[k];
    if(rng()%2){ for(auto&cc:p) cc=rng()%L; } else { int i=rng()%d; p[i]+= (rng()%2)?1:-1; if(p[i]<0||p[i]>=L) continue; }
    if(cur.count(p)) continue;
    auto old=S[k]; S[k]=p; int c2=countD(S);
    bool acc = c2<=c || (ll)(rng()%1000000) * (T + 1000LL*(c2-c)) < 1000000LL*T/ (1LL<<(2*(c2-c)>20?20:2*(c2-c)));
    if(acc){ cur.erase(old); cur.insert(p); c=c2; if(c<best){best=c;bestS=S;} }
    else S[k]=old;
  }
  if(best<gbest){gbest=best;gS=bestS;}
  }
  printf("d=%d L=%d n=%d best|D|=%d\n",d,L,n,gbest);
  sort(gS.begin(),gS.end());
  for(auto&x:gS){printf("(");for(int i=0;i<d;i++)printf("%d%s",x[i],i+1<d?",":"");printf(") ");} puts("");
}
