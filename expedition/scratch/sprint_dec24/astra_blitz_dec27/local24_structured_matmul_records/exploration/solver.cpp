#include <bits/stdc++.h>
using namespace std;
using V=array<int,9>;using VS=vector<int>;using M=uint64_t;
int id(V a){int t=0;for(int x:a)t=t*3+x;return abs(t);}
V vec(int a){
 V x{};for(int i=8;i>=0;i--){x[i]=(a+1)%3-1;a=(a-x[i])/3;}return x;
}
int add(int a,int b,int k){
 V x=vec(a),y=vec(b);
 for(int i=0;i<9;i++)x[i]=(x[i]+k*y[i]+4)%3-1;
 return id(x);
}
int unit(int i){V x{};x[8-i]=1;return id(x);}
mt19937_64 gen(412);int pick(int n){return gen()%n;}
struct Problem{
 int d;
 VS nodes;
 int pos[10000]={};
 int want;
 vector<array<int,3>> rels;
 int put(int v){
  if(!pos[v]){nodes.push_back(v);pos[v]=nodes.size();}
  return pos[v]-1;
 }
 Problem(int dim,VS t):d(dim){
  for(int i=0;i<d;i++)put(unit(i));
  for(int x:t)put(x);
  want=nodes.size();
 }
 VS solve(int trials){
  VS best;
  for(int rep=0;rep<trials;rep++){
   VS temp;int sz=want;
   while(true){
    for(int i=sz;i<(int)nodes.size();i++)pos[nodes[i]]=0;
    nodes.resize(sz);
    rels.clear();
    for(int i=1;i<sz;i++)for(int j=0;j<i;j++)for(int k:{1,-1}){
     int z=put(add(nodes[i],nodes[j],k));
     if(z>i)rels.push_back({j,i,z});
    }
    M mask=(M(1)<<d)-1,full=(M(1)<<sz)-1;
    for(int i=want;i<sz;i++)mask|=M(1)<<i;
    M prev;
    do{
     prev=mask;
     for(auto [x,y,z]:rels)if(z<sz){
      M m=(M(1)<<x)|(M(1)<<y)|(M(1)<<z);
      if(__builtin_popcountll(m&mask)>=2)mask|=m;
     }
    }while(prev!=mask);
    if(mask==full){if(rep==0||temp.size()<best.size())best=temp;break;}
    if(rep&&temp.size()+1>=best.size())break;
    vector<int> scores(nodes.size());vector<bool> can(nodes.size());
    for(auto [x,y,z]:rels)if(z>=sz){
     int c=int((mask>>x)&1)+int((mask>>y)&1);
     if(c==2)can[z]=true;
     else scores[z]+=c?5:1;
    }
    int top=-1;VS choices;
    for(int i=sz;i<(int)nodes.size();i++)if(can[i]){
     int sc=scores[i]+(rep<4?0:pick(9));
     if(sc>top)choices.clear(),top=sc;
     if(sc==top)choices.push_back(nodes[i]);
    }
    if(choices.empty()||sz>=40){if(!rep)best.resize(100);break;}
    int a=choices[pick(choices.size())];
    for(int i=sz;i<(int)nodes.size();i++)pos[nodes[i]]=0;
    nodes.resize(sz);put(a);sz++;temp.push_back(a);
   }
   for(int i=want;i<(int)nodes.size();i++)pos[nodes[i]]=0;
   nodes.resize(want);
   if(best.empty())break;
  }
  return best;
 }
};
int main(int,char**argv){
 int i;
 while(cin>>i){
  int x;for(int j=0;j<9;j++)cin>>x;
  string k;int n,r;cin>>k>>n>>r;
  VS t[3];int sz=0;
  for(int l=0;l<r;l++)for(int s=0;s<3;s++){
   int d=s==2?9:6;V a{};for(int j=0;j<d;j++)cin>>a[9-d+j],sz+=a[9-d+j]!=0;
   t[s].push_back(id(a));
  }
  int cost=5;ostringstream log;
  for(int s=0;s<3;s++){
   Problem p(s==2?9:6,t[s]);
   auto h=p.solve(atoi(argv[1]));cost+=p.want-p.d+h.size();
   log<<p.want-p.d<<"+"<<h.size()<<" [";for(int v:h)log<<v<<" ";log<<"] ";
  }
  cout<<cost<<" "<<sz<<" "<<i<<" "<<log.str()<<endl;
 }
}
