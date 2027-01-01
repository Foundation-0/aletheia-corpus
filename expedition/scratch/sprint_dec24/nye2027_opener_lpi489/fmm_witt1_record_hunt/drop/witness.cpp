// Minimal dependent sets for support-only lifts, including diagonal variables.
#include <bits/stdc++.h>
#include <cassert>
using namespace std;
using V=bitset<1800>;
using T=array<unsigned,3>;
struct Row{V x;int b;int cell;};
static V provenance[1800],base[1800];
static int ids[1800],rhs[1800];
int main(int argc,char**argv){
  assert(argc==3);ifstream f(argv[1]);int n,t;f>>n>>t>>t>>t;assert(f&&n<=96);
  vector<T>X(n);int idx[96][3][25],cols=0;
  for(int i=0;i<n;i++)for(int t=0;t<3;t++){
     f>>X[i][t];assert(f);
     for(int b=0;b<25;b++)if((X[i][t]>>b)&1)idx[i][t][b]=cols++;
  }
  assert(cols<1800);
  vector<Row> rows;
  for(int i=0;i<25;i++)for(int j=0;j<25;j++)for(int k=0;k<25;k++){
    V x;int c=0;
    for(int a=0;a<n;a++)if((X[a][0]>>i)&(X[a][1]>>j)&(X[a][2]>>k)&1){
      x.set(idx[a][0][i]);x.set(idx[a][1][j]);x.set(idx[a][2][k]);c++;
    }
    assert((c&1)==(i%5==j/5&&k==5*(i/5)+j%5));
    if(c)rows.push_back({x,c/2%2,(i*25+j)*25+k});
  }
  int rank=0;vector<int> best;int witnesses=0;
  for(int h=0;h<(int)rows.size();h++){
    auto [x,b,cell]=rows[h];V comb;
    while(x.any()){
      auto i=x._Find_first();
      if(base[i].none()){base[i]=x;rhs[i]=b;ids[rank]=h;comb.set(rank++);provenance[i]=comb;break;}
      x^=base[i];b^=rhs[i];comb^=provenance[i];
    }
    if(x.none()&&b){
      witnesses++;
      if(best.empty()||comb.count()+1<best.size()){
        best={h};for(int k=0;k<rank;k++)if(comb[k])best.push_back(ids[k]);
      }
    }
  }
  assert(!best.empty());V sum;int b=0;
  for(int i:best){sum^=rows[i].x;b+=rows[i].b;}assert(sum.none()&&(b&1));
  ofstream g(argv[2]);assert(g);
  g<<"{\"source\":\""<<argv[1]<<"\",\"scope\":\"support-only, all terms independent including diagonals\",\"rank\":"<<n<<",\"jacobian_rank\":"<<rank<<",\"variables\":"<<cols<<",\"augmented_rank\":"<<rank+1<<",\"circuit_size\":"<<best.size()<<",\"odd_rhs_sum\":"<<b<<",\"fundamental_contradictions\":"<<witnesses<<",\"cells\":[";
  bool comma=false;for(int i:best){if(comma)g<<",";comma=true;g<<rows[i].cell;}g<<"]}\n";
  cout<<argv[1]<<" support-only rank="<<rank<<" columns="<<cols<<" weight="<<best.size()<<" odd_rhs_sum="<<b<<endl;
}
