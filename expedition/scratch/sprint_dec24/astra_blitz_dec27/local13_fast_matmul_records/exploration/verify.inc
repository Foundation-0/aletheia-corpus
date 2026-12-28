bool tensor(const Signed &x){
 for(int i=0;i<6;i++)for(int j=0;j<6;j++)for(int k=0;k<16;k++){
  int a=0;
  for(int l=0;l<r;l++)a+=x.v[l][0][i]*x.v[l][1][j]*x.v[l][2][k];
  if(a!=T[i][j][k])return false;
 }
 return true;
}
pair<int,int> stats(const Signed &x){
 int count=0,height=0;
 for(int l=0;l<r;l++)for(int s=0;s<3;s++)for(int i=0;i<d[s];i++){
  int z=x.v[l][s][i];count+=int(z!=0);height=max(height,abs(z));
 }
 return {count,height};
}
// Check all 24 signed elementary changes over Z. For the linear forms
// substitute G A G^T and G^-T B G^-1. Each output block becomes G^-1 W G.
Signed change(const Signed &x,int a,int b,int t){
 Signed y{};
 for(int l=0;l<r;l++){
  for(int s=0;s<2;s++){
   int p=s==0?a:b,q=s==0?b:a,k=s==0?t:-t;
   for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int z=0;z<6;z++){
    int m=entry(i,j,z);
    if(i==p)m+=k*entry(q,j,z);
    if(j==p)m+=k*entry(i,q,z);
    y.v[l][s][z]+=x.v[l][s][pairID(i,j)]*m;
   }
  }
  auto w=x.v[l][2];
  for(int i=0;i<4;i++)for(int j=0;j<4;j++){
   int v=w[i*4+j];
   if(i==a)v-=t*w[b*4+j];
   if(j==b)v+=t*w[i*4+a];
   if(i==a&&j==b)v-=t*t*w[b*4+a];
   y.v[l][2][i*4+j]=v;
  }
 }
 return y;
}
void test_changes(const Signed &x){
 int fewest=1000,count=0,best=1000;
 for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j)for(int t:{-1,1}){
  auto y=change(x,i,j,t);
  require(tensor(y),"basis change");
  auto [size,height]=stats(y);
  fewest=min(fewest,size);
  if(height==1){
   count++;
   auto p=optimize(y);
   int cost=0;for(auto &c:p)cost+=int(c.gates.size());
   best=min(best,cost);
  }
 }
 cout<<"24 integral shears, min nnz "<<fewest<<", ternary "<<count;
 if(count)cout<<", best additions found "<<best;
 cout<<"\n";
}
RowVec run(const Circuit &c,RowVec values){
 require(int(values.size())==c.inputs,"input length");
 auto get=[&](int idx){return sign(idx)*values.at(abs(idx)-1);};
 for(auto [i,j]:c.gates)values.push_back(get(i)+get(j));
 RowVec ans;for(auto o:c.outputs)ans.push_back(get(o));return ans;
}
Matrix skew(const RowVec &x){
 Matrix a{};
 for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
  a[i][j]=x[pairID(i,j)];a[j][i]=-a[i][j];
 }
 return a;
}
void validate(const Signed &x,const Program &p){
 require(tensor(x)&&stats(x)==make_pair(140,1),"integer tensor");
 auto bad=x;bad.v[0][0][2]*=-1;require(!tensor(bad),"tamper accepted");
 int costs[]={12,12,30};
 for(int s=0;s<3;s++){
  auto &c=p[s];require(int(c.gates.size())==costs[s],"cost");
  for(int j=0;j<c.inputs;j++){
   auto v=run(c,unit(c.inputs,j));
   require(v.size()==(s==2?16:22),"output length");
   for(int i=0;i<int(v.size());i++)require(v[i]==(s==2?x.v[j][2][i]:x.v[i][s][j]),"stage");
  }
 }
 // Exact signed 32-bit arithmetic. Each input entry has magnitude at most
 // 100. Even the bound 22 * (6*100)^2 on a sum of products fits.
 gen.seed(20261227);
 for(int t=0;t<10036;t++){
  RowVec a(6),b(6);
  if(t<36){a[t/6]=1;b[t%6]=1;}
  else {for(int &v:a)v=pick(201)-100;for(int &v:b)v=pick(201)-100;}
  auto u=run(p[0],a),v=run(p[1],b);
  for(int i=0;i<r;i++)u[i]*=v[i];
  auto z=run(p[2],u);
  auto A=skew(a),D=skew(b);
  for(int i=0;i<4;i++)for(int j=0;j<4;j++){
   int want=0;for(int k=0;k<4;k++)want+=A[i][k]*D[k][j];
   require(z[4*i+j]==want,"matrix mismatch");
  }
 }
 cout<<"22 products, additions 12 + 12 + 30 = 54, 576 coordinates, 10000 random pairs, tamper rejected\n";
}
// Read the published seed on standard input. Write generated artifacts
// only to paths supplied by the caller.
int main(int argc,char **argv)try{
 require(argc==4,"expected paths for factors, program and proof data");
 init();
 auto ref=read_seed();
 require(tensor(ref)&&stats(ref)==make_pair(255,2),"reference");
 test_changes(ref);
 auto x=walk(walk(walk(ref,94,200000),38,90000),19,80000);
 auto p=optimize(x);
 validate(x,p);
 test_changes(x);
 ofstream f(argv[1]),g(argv[2]),h(argv[3]);
 dump(x,f);save(p,g);lean_data(p,h);
 require(f.flush()&&g.flush()&&h.flush(),"write");
 return 0;
}catch(const exception &e){
 cerr<<e.what()<<"\n";return 1;
}
