// Re-evaluate the first filter by batching equal support restrictions.
// Input E7 is in the displayed order of the regular rows.
// This program uses no intrinsics and no cone software.
#include <bits/stdc++.h>
using namespace std;
using X=array<uint16_t,21>;
struct H { array<short,21> c; };
constexpr unsigned D=1<<21;
static int first[D];
struct RowSet {
 vector<H> rows;
 vector<int> maxdot;
 vector<array<uint64_t,21>> forbid;
};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 array<RowSet,21> jobs;
 const int edges[6][2]={{0,2},{1,3},{2,3},{3,4},{4,5},{5,6}};
 ifstream in("E7");
 H h;
 for(int row=0;row<396120;row++){
   for(auto &c:h.c){in>>c;assert(in && abs(c)<=24);}
   auto p=h.c;
   for(auto &v:p)v*=2;
   for(int s:{0,7,14})for(auto &e:edges){
      p[e[0]+s]-=h.c[e[1]+s];p[e[1]+s]-=h.c[e[0]+s];
   }
   for(int j=0;j<21;j++){
      int t=h.c[(j+7)%21]+h.c[(j+14)%21];
      assert(t>=0 && !(t&1));
      if(t<=2)continue;
      auto &z=jobs[j];int m=z.rows.size();
      if(!(m%64))z.forbid.push_back({});
      for(int i=0;i<21;i++)if(p[i]>0)z.forbid.back()[i]|=uint64_t(1)<<(m%64);
      z.rows.push_back(h);z.maxdot.push_back(t);
   }
 }
 static_assert(sizeof(X)==42);
 vector<X> v(1000000);
 int all=0,kept=0;fill(first,first+D,-1);
 do {
  cin.read((char*)v.data(),42*v.size()); assert(cin.gcount()%42==0);
  int count=cin.gcount()/42;
  if(!count)break;
  vector<unsigned> S(count),singles(count);
  vector<bool> ok(count,true);
  vector<int> next(count);
  for(int i=0;i<count;i++){
    int par=0;
    for(int t=0;t<21;t++){
      if(v[i][t])S[i]|=1u<<t;
      if(v[i][t]==1)singles[i]|=1u<<t;
      if(t%7==1||t%7==4||t%7==6)par+=v[i][t];
    }
    assert(!(par&1));
  }
  for(int j=0;j<21;j++){
    auto &z=jobs[j];
    unsigned pair=(1u<<((j+7)%21))|(1u<<((j+14)%21));
    vector<unsigned> active;
    for(int i=0;i<count;i++)if(ok[i]&&(S[i]&pair)==pair){
      unsigned b=S[i]&~(singles[i]&pair);
      if(first[b]==-1)active.push_back(b);
      next[i]=first[b];first[b]=i;
    }
    vector<int> rows;
    for(unsigned b:active){
      rows.clear();
      for(int a=0;a<(int)z.forbid.size();a++){
        uint64_t allow=~uint64_t(0);
        for(unsigned k=b;k && allow;k&=k-1)allow&=~z.forbid[a][__builtin_ctz(k)];
        for(;allow;allow&=allow-1){
          int index=64*a+__builtin_ctzll(allow);
          if(index<(int)z.rows.size())rows.push_back(index);
        }
      }
      for(int i=first[b];i!=-1;i=next[i]){
        ok[i]=false;
        for(auto r:rows){
          int dot=inner_product(v[i].begin(),v[i].end(),z.rows[r].c.begin(),0);
          assert(dot>=0 && !(dot&1));
          if(dot<z.maxdot[r]){ok[i]=dot>0;break;}
        }
      }
      first[b]=-1;
    }
  }
  all+=count;
  for(int i=0;i<count;i++)if(ok[i]){
    cout.write((char*)v[i].data(),42);kept++;
  }
 }while(cin);
 assert(cin.eof()&&cout);
 cerr<<all<<" "<<kept<<endl;
}
