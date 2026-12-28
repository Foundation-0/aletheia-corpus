// A wire is a signed one-based index. Only binary additions allocate wires.
using RowVec=vector<int>;
using Rows=vector<RowVec>;
using Gate=pair<int,int>;
struct Circuit{
 int inputs;
 vector<Gate> gates;
 RowVec outputs;
 int emit(int x,int y){gates.emplace_back(x,y);return inputs+int(gates.size());}
};
int sign(int x){return x>0?1:-1;}
RowVec canonical(RowVec x){
 for(int v:x)if(v){if(v<0)for(int &u:x)u=-u;break;}
 return x;
}
RowVec unit(int dim,int i){RowVec a(dim);a[i]=1;return a;}
RowVec sum(const RowVec &x,const RowVec &y,int s){
 RowVec a=x;for(size_t i=0;i<a.size();i++)a[i]+=s*y[i];return a;
}
Rows factors(const Signed &x,int s){
 Rows rows;
 for(int l=0;l<r;l++)rows.emplace_back(x.v[l][s],x.v[l][s]+d[s]);
 return rows;
}
// Common subexpressions are chosen by frequency, with random ties.
// Each expression here has disjoint support in the original input coordinates.
Rows helpers(const Rows &targets){
 int dim=targets.front().size();
 Rows pool,work;
 for(int i=0;i<dim;i++)pool.push_back(unit(dim,i));
 for(auto &x:targets){
  RowVec a;
  for(int i=0;i<dim;i++)if(x[i])a.push_back((i+1)*x[i]);
  if(a.size()>1)work.push_back(a);
 }
 while(!work.empty()){
  map<Gate,int> count;
  int best=0;
  vector<Gate> choices;
  for(auto &a:work)for(size_t i=0;i<a.size();i++)for(size_t j=i+1;j<a.size();j++){
   Gate ab{abs(a[i]),sign(a[i])*a[j]};
   int v=++count[ab];
   if(v>best){choices.clear();best=v;}
   if(v==best)choices.push_back(ab);
  }
  auto [x,y]=choices[pick(choices.size())];
  pool.push_back(sum(pool[x-1],pool[abs(y)-1],sign(y)));
  for(auto &a:work)for(int s:{1,-1}){
   auto p=find(a.begin(),a.end(),s*x),q=find(a.begin(),a.end(),s*y);
   if(p!=a.end()&&q!=a.end()){
    require(p<q,"wire order");
    a.erase(q);a.erase(p);a.push_back(s*int(pool.size()));
   }
  }
  work.erase(remove_if(work.begin(),work.end(),[](const RowVec &a){return a.size()<2;}),work.end());
 }
 return pool;
}
// Exact reachability for a fixed set of available forms, modulo sign.
// Prefer targets, then allow a helper. A failed pass is a fixed point.
Circuit close_forms(const Rows &targets,const Rows &extra){
 Circuit c{int(targets.front().size()),{},{}};
 Rows nodes;
 map<RowVec,int> ids;
 auto add=[&](const RowVec &x){
  auto y=canonical(x);
  if(!ids.count(y)){ids[y]=int(nodes.size());nodes.push_back(y);}
 };
 for(int j=0;j<c.inputs;j++)add(unit(c.inputs,j));
 for(auto &a:targets)add(a);
 int required=nodes.size();
 for(auto &a:extra)add(a);
 int size=nodes.size();
 vector<vector<Gate>> pairs(size);
 for(int i=0;i<size;i++)for(int j=0;j<i;j++)for(int s:{1,-1}){
  auto z=sum(nodes[i],nodes[j],s),key=canonical(z);
  auto it=ids.find(key);
  if(it!=ids.end()){
   int t=z==key?1:-1;
   pairs[it->second].emplace_back(t*(i+1),s*t*(j+1));
  }
 }
 RowVec wires(size);
 for(int j=0;j<c.inputs;j++)wires[j]=j+1;
 int left=required-c.inputs;
 auto ref=[&](int i){return sign(i)*wires[abs(i)-1];};
 while(left){
  bool found=false;
  for(int j=c.inputs;j<size&&!found;j++)if(!wires[j]){
   for(auto [a,b]:pairs[j])if(ref(a)&&ref(b)){
    wires[j]=c.emit(ref(a),ref(b));found=true;left-=int(j<required);break;
   }
  }
  if(!found)return Circuit{0,{},{}};
 }
 for(auto &a:targets){
  auto key=canonical(a);
  c.outputs.push_back((key==a?1:-1)*wires[ids.at(key)]);
 }
 return c;
}
Circuit synthesize(const Rows &targets){
 Circuit best=close_forms(targets,{});
 if(best.inputs)return best;
 for(int trial=0;trial<64;trial++){
  auto h=helpers(targets);
  for(int i=int(h.size());i>1;i--)swap(h[i-1],h[pick(i)]);
  for(int i=int(h.size())-1;i>=0;i--){
   auto x=h[i];h.erase(h.begin()+i);
   if(!close_forms(targets,h).inputs)h.insert(h.begin()+i,x);
  }
  auto c=close_forms(targets,h);
  require(c.inputs,"unreachable targets");
  if(!best.inputs||c.gates.size()<best.gates.size())best=c;
 }
 return best;
}
// Reverse the linear circuit and sum incoming contributions explicitly.
Circuit transpose(const Circuit &c){
 Circuit t{int(c.outputs.size()),{},{}};
 Rows terms(c.inputs+c.gates.size()+1);
 auto send=[&](int to,int val){terms[abs(to)].push_back(sign(to)*val);};
 for(int i=0;i<t.inputs;i++)send(c.outputs[i],i+1);
 t.outputs.resize(c.inputs);
 for(int i=int(terms.size())-1;i>0;i--){
  auto &a=terms[i];
  require(!a.empty(),"unused wire");
  int x=a.front();
  for(size_t j=1;j<a.size();j++)x=t.emit(x,a[j]);
  if(i>c.inputs){
   auto [u,v]=c.gates[i-c.inputs-1];send(u,x);send(v,x);
  }else t.outputs[i-1]=x;
 }
 return t;
}
using Program=array<Circuit,3>;
Program optimize(const Signed &x){
 gen.seed(21);
 auto a=synthesize(factors(x,0)),b=synthesize(factors(x,1)),w=synthesize(factors(x,2));
 return {a,b,transpose(w)};
}
void save(const Program &p,ostream &os){
 for(auto &c:p){
  os<<c.inputs<<" "<<c.gates.size()<<" "<<c.outputs.size()<<"\n";
  for(auto [a,b]:c.gates)os<<a<<" "<<b<<"\n";
  for(size_t i=0;i<c.outputs.size();i++)os<<(i?" ":"")<<c.outputs[i];
  os<<"\n";
 }
}
void lean_data(const Program &p,ostream &os){
 int s=0;
 for(auto &c:p){
  os<<"def "<<("uvw"[s++])<<" : Stage := ⟨[";
  for(size_t i=0;i<c.gates.size();i++){
   auto [a,b]=c.gates[i];os<<(i?", ":"")<<"("<<a<<", "<<b<<")";
   if(i%6==5&&i+1<c.gates.size())os<<"\n  ";
  }
  os<<"],\n  [";
  for(size_t i=0;i<c.outputs.size();i++)os<<(i?", ":"")<<c.outputs[i];
  os<<"]⟩\n";
 }
}
