// Local search minimizing |(S-S)_+| for S in [0,L)^d, |S| = n. Exact integer arithmetic only.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int d, L, n;
static inline ll enc(const vector<int>& v){ ll r=0; for(int i=0;i<d;i++) r=r*(2*L+1)+v[i]; return r; }
int countD(const vector<vector<int>>& S){
  unordered_set<ll> D; D.reserve(S.size()*S.size()*2);
  vector<int> w(d);
  for(auto&x:S) for(auto&y:S){ for(int i=0;i<d;i++) w[i]=max(0,x[i]-y[i]); D.insert(enc(w)); }
  return (int)D.size();
}
int main(int argc,char**argv){
  d=atoi(argv[1]); L=atoi(argv[2]); n=atoi(argv[3]); long iters=atol(argv[4]); unsigned seed=atoi(argv[5]);
  mt19937_64 rng(seed);
  long total=1; for(int i=0;i<d;i++) total*=L; if(total<n){puts("too small");return 0;}
  set<vector<int>> cur;
  while((int)cur.size()<n){ vector<int> p(d); for(auto&c:p) c=rng()%L; cur.insert(p); }
  vector<vector<int>> S(cur.begin(),cur.end());
  int c=countD(S), best=c; auto bestS=S;
  for(long it=0;it<iters;it++){
    double T = 2.0*(1.0-(double)it/iters)+0.05; // annealing schedule (heuristic only; results are re-verified exactly)
    int k=rng()%n; vector<int> p(d); for(auto&cc:p) cc=rng()%L;
    if(cur.count(p)) continue;
    auto old=S[k]; S[k]=p; int c2=countD(S);
    if(c2<=c || (double)(rng()%1000000)/1e6 < exp(-(c2-c)/T)){ cur.erase(old); cur.insert(p); c=c2; if(c<best){best=c;bestS=S;} }
    else S[k]=old;
  }
  printf("d=%d L=%d n=%d best|D|=%d\n",d,L,n,best);
  sort(bestS.begin(),bestS.end());
  for(auto&x:bestS){printf("(");for(int i=0;i<d;i++)printf("%d%s",x[i],i+1<d?",":"");printf(") ");} puts("");
}
