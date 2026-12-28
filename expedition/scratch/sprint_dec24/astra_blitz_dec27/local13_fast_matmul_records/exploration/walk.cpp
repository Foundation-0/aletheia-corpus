#include <bits/stdc++.h>
using namespace std;
using F=uint64_t;
using V=vector<F>;
F neg(F x){return (x<<32)|(x>>32);}
F norm(F x){return min(x,neg(x));}
F signF(F x,int s){return s>0?x:neg(x);}
F sumF(F x,F y){return x&y?0:(x|y)&~neg(x&neg(y)|neg(x)&y);}
int weight(F x){return __builtin_popcountll(x);}
F atom(int i){return F(1)<<i;}
int coef(F x,int i){return bool(x&atom(i))-bool(x&neg(atom(i)));}
string show(F x,int n){string o;for(int i=0;i<n;i++)o+="-0+"[coef(x,i)+1];return o;}
mt19937_64 gen;
int pick(int n){return gen()%n;}
template<class T> void mix(vector<T>& a){for(int i=int(a.size());i>1;i--)swap(a[i-1],a[pick(i)]);}
struct Map {
 int n;
 V t,h;
 int cost() const {return h.size()+nt();}
 int nt()const {V a;for(F x:t)if(weight(x)>1)a.push_back(norm(x));sort(a.begin(),a.end());return unique(a.begin(),a.end())-a.begin();}
};
struct Sch{
 int d[3],r;
 Map b[3];
 int cost()const{return b[0].cost()+b[1].cost()+b[2].cost()+r-b[2].n;}
 int raw()const{int v=0;for(auto &m:b)for(auto x:m.t)v+=weight(x);return v-2*r-b[2].n;}
 void read(istream &in){
  in>>d[0]>>d[1]>>d[2]>>r;
  for(int s=0;s<3;s++){
   Map &m=b[s];m.n=d[s]*d[(s+1)%3];int e;in>>e;
   for(int i=0;i<r+e;i++){
    string a;in>>a;F x=0;
    for(int j=0;j<m.n;j++)if(a[j]!='0')x|=signF(atom(j),a[j]=='+'?1:-1);
    if(!x||a.size()!=unsigned(m.n)||m.n>32)throw runtime_error("bad input");
    (i<r?m.t:m.h).push_back(x);
   }
  }
 }
 void dump(ostream &out)const{
  out<<d[0]<<" "<<d[1]<<" "<<d[2]<<" "<<r<<"\n";
  for(auto&m:b){out<<m.h.size()<<"\n";for(F x:m.t)out<<show(x,m.n)<<"\n";for(F x:m.h)out<<show(x,m.n)<<"\n";}
 }
};
struct Edge{int a,b,c;};
using Mask=__uint128_t;
Mask bit(int i){return Mask(1)<<i;}
struct Graph {
 F nodes[127];
 int n=0,b,h,tab[512]={};
 vector<Edge> edges;
 int pos(F x)const{
  auto i=(x*0x9e3779b97f4a7c15ULL)>>55;
  while(tab[i]&&nodes[tab[i]-1]!=x)i=(i+1)&511;
  return i;
 }
 int find(F x)const{return tab[pos(norm(x))]-1;}
 void insert(F x){
  if(!x)return;
  x=norm(x);int p=pos(x);
  if(!tab[p]){if(n==127)throw runtime_error("capacity");nodes[n]=x;tab[p]=++n;}
 }
 Graph(const Map &m){
  b=m.n;
  for(int i=0;i<b;i++)insert(atom(i));
  for(F x:m.t)insert(x);
  h=n;
  for(F x:m.h)insert(x);
  edges.reserve(2*n);
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){
   F x=nodes[i],y=nodes[j];
   if(F z=sumF(x,y)){int k=find(z);if(k>j)edges.push_back({i,j,k});}
   if(F z=sumF(x,neg(y))){int k=find(z);if(k>j)edges.push_back({i,j,k});}
  }
 }
 Mask closure(Mask block,vector<Edge>* order=nullptr)const{
  Mask seen=bit(b)-1,old;
  do{
   old=seen;
   for(auto [a,v,c]:edges){
    if((seen>>a)&1){
     if((seen>>v)&1)swap(a,c);
     else if((seen>>c)&1)swap(a,v);
     else continue;
    }else if(!((seen>>v)&(seen>>c)&1))continue;
    if(((seen|block)>>a)&1)continue;
    seen|=bit(a);if(order)order->push_back({a,v,c});
   }
  }while(old!=seen);
  return seen;
 }
 bool prune(Map &m)const{
  Mask keep=bit(h)-1,block=0;
  vector<int> idx;for(int i=h;i<n;i++)idx.push_back(i);
  mix(idx);
  for(int i:idx)if((closure(block|bit(i))&keep)==keep)block|=bit(i);
  if((closure(block)&keep)!=keep)return false;
  m.h.clear();for(int i=h;i<n;i++)if(!(block&bit(i)))m.h.push_back(nodes[i]);
  return true;
 }
};
struct Move{int a,i,j,s;};
vector<Move> flips(const Sch &a){
 vector<Move> v;
 for(int l=0;l<3;l++){
  auto &m=a.b[l];for(int i=0;i<a.r;i++)for(int j=0;j<a.r;j++)if(i!=j&&norm(m.t[i])==norm(m.t[j]))
  for(int s:{-1,1})v.push_back({l,i,j,s});
 }
 return v;
}
bool flip(Sch &a,Move f){
 auto [l,i,j,s]=f;
 Map &v=a.b[(l+1)%3],&w=a.b[(l+2)%3];
 F x=v.t[i],y=w.t[j];
 F u=sumF(x,signF(v.t[j],s)),z=sumF(y,signF(w.t[i],a.b[l].t[i]==a.b[l].t[j]?-s:s));
 if(!u||!z)return false;
 v.t[i]=u;w.t[j]=z;v.h.push_back(x);w.h.push_back(y);
 return Graph(v).prune(v)&&Graph(w).prune(w);
}
bool shear(Sch &a,int s,int i,int j,int k){
 for(int l:{s,(s+2)%3}){
  Map &m=a.b[l];
  int c=a.d[(l+1)%3];
  for(int t=0;t<(l==s?c:a.d[l]);t++){
   int u=l==s?i*c+t:t*c+j,v=l==s?j*c+t:t*c+i;
   int sign=l==s?k:-k;
   m.h.push_back(atom(u));
   for(auto vs:{&m.t,&m.h})for(F &x:*vs)if(int z=coef(x,u)){
    x=sumF(x,signF(atom(v),z*sign));
    if(!x)return false;
   }
  }
  if(!Graph(m).prune(m))return false;
 }
 return true;
}
bool hobby(Map &m){
 if(m.h.empty())return false;
 Graph g(m);
 F x=norm(m.h[pick(m.h.size())]);
 V alts;
 for(int i=0;i<g.n;i++)for(F a:{g.nodes[i],neg(g.nodes[i])}){
  F b=sumF(x,neg(a));if(b&&g.find(b)>=0)alts.push_back(a);
 }
 mix(alts);
 for(F a:alts)for(F b:alts)if(a!=b){
  F c=sumF(a,neg(b));
  if(!c||g.find(c)>=0)continue;
  Map tmp=m;tmp.h.push_back(c);
  if(Graph(tmp).prune(tmp)&&tmp.h.size()<=m.h.size()&&tmp.h!=m.h){m=move(tmp);return true;}
 }
 return false;
}
int main(int argc,char**argv){
 Sch base;base.read(cin);gen.seed(atoi(argv[1]));
 for(auto &m:base.b)if(!Graph(m).prune(m))throw runtime_error("invalid");
 int lo=base.cost(),raw=base.raw();
 Sch best=base,cur=base;
 cerr<<"base "<<lo<<" "<<raw<<" moves "<<flips(base).size()<<"\n";
 int maxn=atoi(argv[2]);
 auto moves=flips(cur);
 for(int it=1;it<=maxn;it++){
  if(it%4000==0){cur=pick(2)?best:base;moves=flips(cur);}
  Sch a=cur;
  int kind=pick(100);
  if(kind<12||moves.empty()){
   int s=pick(3),n=a.d[s],i=pick(n),j=pick(n);if(i==j||!shear(a,s,i,j,pick(2)?1:-1))continue;
  }else if(kind<30){if(!hobby(a.b[pick(3)]))continue;}
  else if(!flip(a,moves[pick(moves.size())]))continue;
  int ca=a.cost(),ra=a.raw();
  if(ca<lo||(ca==lo&&ra<raw)){
   lo=ca;raw=ra;best=a;
   cerr<<it<<" new "<<lo<<" "<<raw<<"\n";
   ofstream out(argv[3]);a.dump(out);
  }
  int diff=(ca-cur.cost())*8+(ra-cur.raw());
  if(ca<=lo+4 && (diff<=0 || pick(10000)<10000*exp(-diff/(1.2+((it/4000)%5)*0.6)))){
   cur=move(a);if(kind>=30||kind<12)moves=flips(cur);
  }
 }
}
