// level search over prefix-count multisets
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64; typedef array<u64,4> B256;
unordered_map<string,int> L; // key: membership mask string -> bound
int E[8]; // basis order
int par(int x){return __builtin_parity(x);}
// constraints per level: list of (mask over prefixes p in F2^d that are NOT perp to W) and bound
vector<vector<pair<vector<int>,int>>> cons(9);
long long nodes[9];
int D;
vector<vector<int>> frontier[9];
bool ok(int d,const vector<int>&N){
  for(auto&[ps,b]:cons[d]){int k=0;for(int p:ps)k+=N[p];if(k<b)return false;}return true;}
void rec(int d,const vector<int>&N){
  nodes[d]++; if(d==D) return;
  // children: split each N[p] into N'[2p? ] -- new bit is bit d (prefix p uses bits 0..d-1, new p' = p | bit<<d)
  int sz=1<<d; vector<int> C(2*sz,0);
  function<void(int)> go=[&](int p){
    if(p==sz){ if(ok(d+1,C)) rec(d+1,C); return;}
    for(int c=0;c<=N[p];c++){C[p]=N[p]-c;C[p|sz]=c;go(p+1);} C[p]=0;C[p|sz]=0;};
  go(0);
}
int main(int argc,char**argv){
  // read sub file: d rb rc avg basis...
  ifstream f(argv[1]); D=atoi(argv[2]); for(int i=0;i<8;i++)E[i]=atoi(argv[3+i]);
  string line; int cnt=0;
  // map original-coord subspace -> bound via membership
  map<B256,int> bound;
  while(getline(f,line)){istringstream is(line);int d,rb,rc,avg;is>>d>>rb>>rc>>avg;vector<int>b;int x;while(is>>x)b.push_back(x);
    B256 m={1,0,0,0};for(int y:b){B256 nm=m;for(int e=0;e<256;e++)if(m[e>>6]>>(e&63)&1){int g=e^y;nm[g>>6]|=1ULL<<(g&63);}m=nm;}
    int l=max(rb,rc); bound[m]=l; cnt++;}
  fprintf(stderr,"read %d\n",cnt);
  // for each d, enumerate subspaces of F2^d (mu coords) not contained in F2^{d-1}
  for(int d=1;d<=8;d++){
    // all subspaces of F2^d via membership masks over 2^d elements -> map to original coords
    set<vector<int>> seen; // sorted elements
    vector<vector<int>> cur={{0}};
    set<vector<int>> all;
    // BFS
    vector<vector<int>> lvl={{0}};
    for(int k=1;k<=d;k++){set<vector<int>> nx;for(auto&W:lvl){set<int> s(W.begin(),W.end());for(int y=1;y<(1<<d);y++)if(!s.count(y)){set<int> t=s;for(int e:W)t.insert(e^y);nx.insert(vector<int>(t.begin(),t.end()));}}
      lvl.assign(nx.begin(),nx.end());
      for(auto&W:lvl){bool top=false;for(int e:W)if(e>>(d-1)&1)top=true; if(!top)continue;
        B256 m={0,0,0,0};for(int mu:W){int x=0;for(int i=0;i<d;i++)if(mu>>i&1)x^=E[i];m[x>>6]|=1ULL<<(x&63);}
        int b=bound[m]; vector<int> ps;for(int p=0;p<(1<<d);p++){bool np=false;for(int mu:W)if(par(p&mu))np=true; if(np)ps.push_back(p);}
        cons[d].push_back({ps,b});}}
    fprintf(stderr,"level %d constraints %zu\n",d,cons[d].size());
  }
  vector<int> N0={16}; rec(0,N0);
  for(int d=0;d<=D;d++)printf("%lld ",nodes[d]);printf("\n");
}
