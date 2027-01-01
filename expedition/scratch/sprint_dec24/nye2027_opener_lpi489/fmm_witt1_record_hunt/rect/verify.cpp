#include <bits/stdc++.h>
#include <cassert>
#include <json-c/json.h>
#include <zlib.h>
using namespace std;
using J=json_object*;
using W=uint64_t;
using U=unsigned;
using Trip=array<U,3>;
using State=vector<Trip>;
using Z=vector<array<vector<int>,3>>;
J get(J a,const char*k){J o=nullptr;assert(json_object_object_get_ex(a,k,&o));return o;}
int val(J a){assert(json_object_is_type(a,json_type_int));return json_object_get_int(a);}
int len(J a){return json_object_array_length(a);}
J at(J a,int i){assert(i>=0&&i<len(a));return json_object_array_get_idx(a,i);}
bool has(J a,const char*k){J o;return json_object_object_get_ex(a,k,&o);}
int m,n,p,d[3],R,N,L;
void init(J a){
 auto s=get(a,"shape");m=val(at(s,0));n=val(at(s,1));p=val(at(s,2));
 R=val(get(a,"rank"));d[0]=m*n;d[1]=n*p;d[2]=m*p;
 N=d[0]*d[1]*d[2];L=d[0]+d[1]+d[2];assert(N<=10000&&L*R<5000);
}
vector<int> target(){
 vector<int> q(N,0);
 for(int i=0;i<m;i++)for(int j=0;j<n;j++)for(int k=0;k<p;k++)q[((i*n+j)*d[1]+j*p+k)*d[2]+i*p+k]=1;
 return q;
}
Z parsez(J a){
 Z s(len(a));
 for(int i=0;i<len(a);i++)for(int t=0;t<3;t++){
  J v=at(at(a,i),t);assert(len(v)==d[t]);for(int k=0;k<d[t];k++){
   int x=val(at(v,k));assert(abs(x)<128);s[i][t].push_back(x);
  }
 }
 return s;
}
State parity(const Z&s){
 State q(s.size());for(size_t h=0;h<s.size();h++)for(int t=0;t<3;t++)for(int i=0;i<d[t];i++)q[h][t]|=U(s[h][t][i]&1)<<i;
 return q;
}
vector<int> tensor(const Z&s){
 vector<int> q(N,0);
 for(const auto&x:s)for(int a=0;a<d[0];a++)if(x[0][a])for(int b=0;b<d[1];b++)if(x[1][b])for(int c=0;c<d[2];c++)q[(a*d[1]+b)*d[2]+c]+=x[0][a]*x[1][b]*x[2][c];
 return q;
}
State input(const string&path){
 ifstream in(path);int r,a,b,c;in>>r>>a>>b>>c;State q(r);for(auto&x:q)in>>x[0]>>x[1]>>x[2];assert(in);return q;
}
vector<State> moves(const State&s){
 vector<State> out;
 for(int i=0;i<(int)s.size();i++)for(int j=0;j<i;j++)for(int t=0;t<3;t++)if(s[i][t]==s[j][t]){
  for(int w:{1,2}){
   int b=(t+w)%3,c=(t+3-w)%3;State r=s;
   r[i][b]^=r[j][b];r[j][c]^=r[i][c];
   assert(r[i][b]&&r[j][c]);sort(r.begin(),r.end());out.push_back(r);
  }
 }
 sort(out.begin(),out.end());assert(unique(out.begin(),out.end())==out.end());return out;
}
void blocks(const string&code){
 J a=json_object_from_file((code+".blocks.json").c_str());assert(a);init(a);
 Z seed=parsez(get(a,"seed_integer_terms"));assert((int)seed.size()==R&&parity(seed)==input(code+".in")&&tensor(seed)==target());
 auto b=get(a,"blocks");
 vector<int>chosen(R,-1);map<pair<int,U>,int> owner;
 auto claim=[&](const State&s,int idx){for(auto x:s)for(int t=0;t<3;t++){auto [it,isnew]=owner.emplace(make_pair(t,x[t]),idx);assert(isnew||it->second==idx);}};
 uint64_t total=1,edges=0,certs=0;
 for(int i=0;i<len(b);i++){
  auto g=at(b,i);auto rows=get(g,"rows");Z local;
  for(int h=0;h<len(rows);h++){int r=val(at(rows,h));assert(r>=0&&r<R&&chosen[r]<0);chosen[r]=i;local.push_back(seed[r]);}
  auto target_block=tensor(local);auto variants=get(g,"integer_blocks");
  set<State> valid;
  for(int h=0;h<len(variants);h++){
   Z z=parsez(at(variants,h));assert(z.size()==local.size()&&tensor(z)==target_block);
   for(auto &x:z)for(auto &v:x)for(int u:v)assert(abs(u)<=1);
   auto q=parity(z);sort(q.begin(),q.end());claim(q,i);assert(valid.insert(q).second);certs++;
  }
  State start=parity(local);sort(start.begin(),start.end());set<State> seen;seen.insert(start);vector<State> active={start};uint64_t arcs=0;
  while(!active.empty()){
   auto q=active.back();active.pop_back();assert(valid.count(q));
   for(auto &x:moves(q)){arcs++;if(seen.insert(x).second)active.push_back(x);}
  }
  assert(valid==seen);edges=edges*seen.size()+arcs*total;total*=seen.size();
 }
 for(int i=0;i<R;i++)if(chosen[i]<0)claim(parity(Z{seed[i]}),len(b)+i);
 cout<<code<<" certified integer block substitutions "<<certs<<" states "<<total<<" oriented flips "<<edges<<" cells per tensor "<<N<<endl;
 json_object_put(a);
}
alignas(64) W rows[10000][80];
int piv[5000];
void circuit(const State&s,const vector<int>&res,J a){
 J cells=get(a,"farkas_cells");int k=len(cells);
 assert(k&&k==val(get(a,"witness_weight"))&&k<=N);
 int total=0,rk=0,w=(R*L+63)/64;
 fill(piv,piv+R*L,-1);
 W sum[80]={};
 int last=-1;
 for(int h=0;h<k;h++){
  int u=val(at(cells,h));assert(u>last&&u<N);last=u;
  total+=res[u]/2;
  int v[3]={u/d[2]/d[1],(u/d[2])%d[1],u%d[2]};
  auto z=rows[h];memset(z,0,w*sizeof(W));
  auto mark=[&](int j){z[j/64]|=W(1)<<(j%64);};
  for(int i=0;i<R;i++){
   auto x=s[i];
   U a=(x[0]>>v[0])&1,b=(x[1]>>v[1])&1,c=(x[2]>>v[2])&1;
   if(b&c)mark(i*L+v[0]);
   if(a&c)mark(i*L+d[0]+v[1]);
   if(a&b)mark(i*L+d[0]+d[1]+v[2]);
  }
  for(int j=0;j<w;j++)sum[j]^=z[j];
  for(int j=w-1;j>=0;j--)while(z[j]){
   int i=j*64+63-__builtin_clzll(z[j]);
   if(piv[i]<0){piv[i]=h;rk++;goto nxt;}
   auto r=rows[piv[i]];for(int t=0;t<=j;t++)z[t]^=r[t];
  }
  nxt:;
 }
 assert((total&1)&&total==val(get(a,"carry_sum"))&&rk+1==k);for(int j=0;j<w;j++)assert(!sum[j]);
}
map<State,bool> status;
int verified=0,obstructed=0,min_weight=INT_MAX,max_weight=0;
void verify(J a,bool census){
 init(a);J mask=get(a,"terms_bitmasks");assert(len(mask)==R);
 State s(R);Z z(R);
 for(int h=0;h<R;h++)for(int t=0;t<3;t++){
  U x=val(at(at(mask,h),t));assert(x&&x<(1U<<d[t]));s[h][t]=x;
  for(int i=0;i<d[t];i++)z[h][t].push_back((x>>i)&1);
 }
 auto goal=target(),res=tensor(z);for(int i=0;i<N;i++){res[i]-=goal[i];assert(!(res[i]&1));}
 bool neg=has(a,"farkas_cells");
 if(neg){
  assert(val(get(a,"verified_modulus"))==2);
  circuit(s,res,a);obstructed++;
  int wt=val(get(a,"witness_weight"));min_weight=min(min_weight,wt);max_weight=max(max_weight,wt);
 }else{
  auto q=parsez(get(a,"lift_terms_row_major"));assert(parity(q)==s&&tensor(q)==goal);verified++;
 }
 if(census){
  sort(s.begin(),s.end());assert(status.emplace(s,!neg).second);
 }
}
void gzipfile(const char*path,bool census){
 gzFile f=gzopen(path,"rb");assert(f);char line[65536];int n=0;
 while(gzgets(f,line,sizeof line)){
  J a=json_tokener_parse(line);assert(a);verify(a,census);json_object_put(a);n++;
 }
 assert(gzeof(f));gzclose(f);assert(n==(census?4032:5000));cout<<path<<" checked "<<n<<endl;
}
void geometry(){
 vector<State> q;map<State,int> index;
 for(auto &[s,l]:status){index.emplace(s,q.size());q.push_back(s);}
 vector<vector<int>> adj(q.size());
 int cut=0,ee=0,oo=0;
 for(size_t i=0;i<q.size();i++)for(auto&s:moves(q[i])){
  assert(index.count(s));int j=index.at(s);adj[i].push_back(j);
  if(status.at(s)!=status.at(q[i]))cut++;else if(status.at(s))ee++;else oo++;
 }
 vector<int> dist(q.size(),-1);queue<int> todo;for(int i=0;i<(int)q.size();i++)if(status.at(q[i])){dist[i]=0;todo.push(i);}
 while(!todo.empty()){
  int h=todo.front();todo.pop();for(int v:adj[h])if(dist[v]<0){dist[v]=dist[h]+1;todo.push(v);}
 }
 map<int,int> ds;for(int d:dist)ds[d]++;
 cout<<"345 oriented flips "<<cut+ee+oo<<", unordered edges LL "<<ee/2<<" LO "<<cut/2<<" OO "<<oo/2<<", nearest exact distances";
 for(auto [d,k]:ds)cout<<" d"<<d<<"="<<k;
 cout<<endl;
 for(int pass=0;pass<3;pass++){
  fill(dist.begin(),dist.end(),-1);map<int,int>cc;
  for(int i=0;i<(int)q.size();i++)if(dist[i]<0&&(pass==2||pass==status.at(q[i]))){
   int size=0;todo.push(i);dist[i]=0;
   while(!todo.empty()){
    int h=todo.front();todo.pop();size++;for(int v:adj[h])if(dist[v]<0&&(pass==2||pass==status.at(q[v]))){dist[v]=0;todo.push(v);}
   }
   cc[size]++;
  }
  cout<<"345 "<<(pass==0?"obstructed":pass==1?"integer":"full")<<" component multiplicities";for(auto [k,c]:cc)cout<<" "<<k<<"x"<<c;
  cout<<endl;if(pass==2)assert(cc.size()==1&&cc[4032]==1);
 }
 auto seed=input("345.in");sort(seed.begin(),seed.end());assert(status.count(seed));
}
int main(int argc,char**argv){
 if(argc==1){
  blocks("355");blocks("455");gzipfile("345.class.jsonl.gz",true);geometry();
 }else for(int a=1;a<argc;a++){
  string p=argv[a];
  if(p.substr(p.size()-3)==".gz")gzipfile(argv[a],false);else{
   J o=json_object_from_file(argv[a]);assert(o);verify(o,false);json_object_put(o);
  }
 }
 cout<<"exact full integer "<<verified<<" minimal obstruction circuits "<<obstructed<<" weights "<<min_weight<<".."<<max_weight<<endl;
}
