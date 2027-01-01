#include <bits/stdc++.h>
#include <cassert>
using namespace std;
using U=unsigned;
using T=array<U,3>;
using State=vector<T>;
using Factors=array<set<U>,3>;
struct StateHash{
 size_t operator()(const State&s)const noexcept{
  size_t v=0;for(auto x:s)for(auto a:x)v=(v^a)*0x9e3779b97f4a7c15ULL;
  return v;
 }
};
int rankof(const vector<U>&v){
 U piv[32]={};int rank=0;
 for(U x:v)while(x){int i=31-__builtin_clz(x);if(!piv[i]){piv[i]=x;rank++;break;}x^=piv[i];}
 return rank;
}
struct Group{
 vector<int> rows;
 Factors fs;
 uint64_t vertices=0,arcs=0,dep=0;
 map<int,int> degrees;
 Group(int i,const T&x){rows.push_back(i);for(int t=0;t<3;t++)fs[t].insert(x[t]);vertices=1;degrees[0]=1;}
 bool adjacent(const Group&b)const{
  for(int t=0;t<3;t++)for(U a:fs[t])if(b.fs[t].count(a))return true;
  return false;
 }
 void explore(const State&input){
  fs={};vertices=arcs=dep=0;degrees.clear();
  State start;for(int i:rows)start.push_back(input[i]);
  sort(start.begin(),start.end());
  unordered_set<State,StateHash> seen;
  vector<const State*> queue;
  auto add=[&](const State&q){auto [it,ok]=seen.insert(q);if(ok)queue.push_back(&*it);};
  add(start);
  for(size_t a=0;a<queue.size();a++){
   if(queue.size()>=1500000)throw logic_error("capacity");
   State s=*queue[a];vertices++;int degree=0;bool hasdep=false;
   for(int t=0;t<3;t++){
    int b=(t+1)%3,c=(t+2)%3;
    map<U,vector<int>> pairs;
    for(int i=0;i<(int)s.size();i++){
     fs[t].insert(s[i][t]);pairs[s[i][t]].push_back(i);
    }
    for(auto &[x,I]:pairs)if(I.size()>1){
     for(int w:{b,c}){
      vector<U> v;for(int i:I)v.push_back(s[i][w]);if(rankof(v)<(int)I.size())hasdep=true;
     }
     for(int i:I)for(int j:I)if(i!=j){
      State q=s;q[i][b]^=q[j][b];q[j][c]^=q[i][c];
      if(!q[i][b]||!q[j][c])throw logic_error("reduction");
      sort(q.begin(),q.end());add(q);arcs++;degree++;
     }
    }
   }
   dep+=hasdep;degrees[degree]++;
  }
 }
};
int main(int argc,char**argv){
 for(int a=1;a<argc;a++){
  const char*path=argv[a];ifstream in(path);
  int R,m,n,p;in>>R>>m>>n>>p;State start(R);vector<Group> gs;
  for(int h=0;h<R;h++){auto&x=start[h];in>>x[0]>>x[1]>>x[2];gs.emplace_back(h,x);}
  assert(in);cout<<path<<endl;
  for(;;){
   int u=-1,v=-1,small=INT_MAX;
   for(int i=0;i<(int)gs.size();i++)for(int j=0;j<i;j++){
    int s=gs[i].rows.size()+gs[j].rows.size();
    if(s<small&&gs[i].adjacent(gs[j]))small=s,u=i,v=j;
   }
   if(u<0)break;
   gs[v].rows.insert(gs[v].rows.end(),gs[u].rows.begin(),gs[u].rows.end());
   gs.erase(gs.begin()+u);gs[v].explore(start);
   cout<<"merge "<<small<<" vertices "<<gs[v].vertices<<" arcs "<<gs[v].arcs<<endl;
  }
  ofstream out(string(path)+".component.json");
  out<<"{\"shape\":["<<m<<","<<n<<","<<p<<"],\"rank\":"<<R<<",\"blocks\":[";
  uint64_t V=1,E=0;bool first=true;
  for(auto&g:gs){
   assert(g.dep==0);E=E*g.vertices+V*g.arcs;V*=g.vertices;
   if(!first)out<<",";
   first=false;
   out<<"{\"rows\":[";bool fst=true;for(int i:g.rows){if(!fst)out<<",";fst=false;out<<i;}
   out<<"],\"vertices\":"<<g.vertices<<",\"oriented_flips\":"<<g.arcs<<",\"dependent_states\":"<<g.dep<<",\"degree_hist\":{";
   fst=true;for(auto [d,k]:g.degrees){if(!fst)out<<",";fst=false;out<<"\""<<d<<"\":"<<k;}
   out<<"},\"attained_masks\":[";
   for(int t=0;t<3;t++){if(t)out<<",";out<<"[";fst=true;for(U x:g.fs[t]){if(!fst)out<<",";fst=false;out<<x;}out<<"]";}
   out<<"]}";
  }
  out<<"],\"vertices\":"<<V<<",\"oriented_flips\":"<<E<<"}\n";
  cout<<"total "<<V<<" oriented "<<E<<" blocks "<<gs.size()<<endl;
 }
 return 0;
}
