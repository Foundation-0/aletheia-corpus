#define main component_main
#include "component.cpp"
#undef main
using Vec=array<int,25>;
using F=array<Vec,3>;
using Zstate=vector<F>;
int D[3];
Vec linear(const Vec&a,const Vec&b,int sign){
 Vec c=a;for(int i=0;i<25;i++)c[i]+=sign*b[i];return c;
}
Vec negate_vec(const Vec&a){Vec z={};return linear(z,a,-1);}
T bits(const F&x){
 T t={};for(int w=0;w<3;w++)for(int i=0;i<D[w];i++)t[w]|=unsigned(x[w][i]&1)<<i;
 return t;
}
State binary(const Zstate&s){
 State q;for(const auto&x:s)q.push_back(bits(x));sort(q.begin(),q.end());return q;
}
void norm(Zstate&s){
 for(auto&x:s)for(int w:{0,1})for(int i=0;i<D[w];i++)if(x[w][i]){
  if(x[w][i]<0){x[w]=negate_vec(x[w]);x[2]=negate_vec(x[2]);}
  break;
 }
 sort(s.begin(),s.end());
}
vector<int> contraction(const Zstate&s){
 vector<int>v(D[0]*D[1]*D[2]);
 for(auto &x:s)for(int i=0;i<D[0];i++)if(x[0][i])for(int j=0;j<D[1];j++)if(x[1][j])for(int k=0;k<D[2];k++)v[(i*D[1]+j)*D[2]+k]+=x[0][i]*x[1][j]*x[2][k];
 return v;
}
void write_state(ostream&o,const Zstate&s){
 o<<"[";bool f=true;
 for(auto&x:s){
  if(!f)o<<",";
  f=false;o<<"[";
  for(int t=0;t<3;t++){if(t)o<<",";o<<"[";for(int i=0;i<D[t];i++){if(i)o<<",";o<<x[t][i];}o<<"]";}
  o<<"]";
 }
 o<<"]";
}
void cover(ostream&o,const Group&g,const Zstate&root,int bound){
 Zstate zs;for(int i:g.rows)zs.push_back(root[i]);
 vector<int>base=contraction(zs);
 norm(zs);
 map<State,Zstate>res;set<Zstate>seen;vector<const Zstate*>store;
 auto push=[&](const Zstate&s){
  auto [it,ok]=seen.insert(s);if(!ok)return;
  store.push_back(&*it);res.emplace(binary(s),s);
 };
 push(zs);
 for(size_t a=0;a<store.size()&&res.size()<g.vertices&&a<100000;a++){
  const auto&s=*store[a];
  for(int i=0;i<(int)s.size();i++)for(int j=0;j<(int)s.size();j++)if(i!=j)for(int t=0;t<3;t++){
   int b=(t+1)%3,c=(t+2)%3;
   int z=s[i][t]==s[j][t]?1:s[i][t]==negate_vec(s[j][t])?-1:0;if(!z)continue;
   for(int q:{1,-1}){
    Zstate r=s;r[i][b]=linear(s[i][b],s[j][b],q);r[j][c]=linear(s[j][c],s[i][c],-z*q);
    bool ok=true;for(int a:r[i][b])if(abs(a)>bound)ok=false;for(int a:r[j][c])if(abs(a)>bound)ok=false;
    if(!ok)continue;
    norm(r);push(r);
   }
  }
 }
 o<<"{\"rows\":[";
 for(size_t i=0;i<g.rows.size();i++){if(i)o<<",";o<<g.rows[i];}
 o<<"],\"binary_states\":"<<g.vertices<<",\"covered\":"<<res.size()<<",\"integer_blocks\":[";
 bool first=true;
 for(auto&[u,s]:res){assert(contraction(s)==base);if(!first)o<<",";first=false;write_state(o,s);}
 o<<"]}";
 cout<<"block "<<g.rows[0]<<" covered "<<res.size()<<"/"<<g.vertices<<" explored "<<seen.size()<<endl;
}
int main(int argc,char**argv){
 int bound=stoi(argv[1]);
 for(int a=2;a<argc;a++){
  string code=argv[a];ifstream in(code+".sign.z");
  int R,m,n,p;in>>R>>m>>n>>p;D[0]=m*n;D[1]=n*p;D[2]=m*p;
  Zstate z(R);State start;vector<Group> gs;
  for(int h=0;h<R;h++){
   for(int t=0;t<3;t++)for(int i=0;i<D[t];i++)in>>z[h][t][i];
   start.push_back(bits(z[h]));gs.emplace_back(h,start[h]);
  }
  assert(in);
  vector<int> target=contraction(z);
  for(int i=0;i<m;i++)for(int j=0;j<n;j++)for(int k=0;k<p;k++)target[((i*n+j)*D[1]+j*p+k)*D[2]+i*p+k]--;
  assert(count(target.begin(),target.end(),0)==(int)target.size());
  cout<<code<<" exact "<<target.size()<<" cells"<<endl;
  for(;;){
   int u=-1,v=-1,small=INT_MAX;
   for(int i=0;i<(int)gs.size();i++)for(int j=0;j<i;j++){
    int s=gs[i].rows.size()+gs[j].rows.size();
    if(s<small&&gs[i].adjacent(gs[j]))small=s,u=i,v=j;
   }
   if(u<0)break;
   gs[v].rows.insert(gs[v].rows.end(),gs[u].rows.begin(),gs[u].rows.end());
   gs.erase(gs.begin()+u);gs[v].explore(start);
  }
  ofstream out(code+".blocks.json");
  out<<"{\"shape\":["<<m<<","<<n<<","<<p<<"],\"rank\":"<<R<<",\"seed_integer_terms\":";write_state(out,z);
  out<<",\"blocks\":[";
  bool first=true;
  for(auto&g:gs)if(g.rows.size()>1){if(!first)out<<",";first=false;cover(out,g,z,bound);}
  out<<"]}\n";
 }
}
