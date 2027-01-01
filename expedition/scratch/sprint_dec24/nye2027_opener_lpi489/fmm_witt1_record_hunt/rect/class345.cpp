#include <cassert>
#include <bits/stdc++.h>
using namespace std;
using U=unsigned;
using W=uint64_t;
using T=array<U,3>;
constexpr int MAXL=5000, MAXN=10000, WW=(MAXL+64)/64;
constexpr int WN=(MAXN+63)/64;
alignas(64) W mat[MAXN][WW],dep[MAXN][WN];
int R,m,n,p,D[3],M[3],L,N;
T masks[80];
int A[MAXL],B[MAXN],F[MAXN];
int sol[MAXL],pii[MAXL];
int var(int h,int t,int v){return h*L+(t==0?0:t==1?D[0]:D[0]+D[1])+v+1;}
#define BITS(i,x) for (unsigned _##i=(x),i; _##i&&((i=__builtin_ctz(_##i)),1); _##i&=_##i-1)
#define bit(v,i) (((v)[(i)>>6]>>((i)&63))&1)
#define mark(v,i) ((v)[(i)>>6]|=1ULL<<((i)&63))
void init(const char*file){
 ifstream in(file);
 in>>R>>m>>n>>p;
 D[0]=m*n;D[1]=n*p;D[2]=m*p;
 M[0]=D[1]*D[2];M[1]=D[2];M[2]=1;
 L=D[0]+D[1]+D[2];N=M[0]*D[0];
 assert(R*L<MAXL&&N<=MAXN);
 memset(B,0,sizeof B);memset(A,0,sizeof A);
 for(int i=0;i<m;i++)for(int j=0;j<n;j++)for(int k=0;k<p;k++)B[(i*n+j)*M[0]+(j*p+k)*M[1]+i*p+k]=-1;
 for(int h=0;h<R;h++){
  for(int t=0;t<3;t++){
   in>>masks[h][t];assert(in&&masks[h][t]&&masks[h][t]<(1U<<D[t]));
   BITS(i,masks[h][t])A[var(h,t,i)]=1;
  }
 }
}
int contract(int mod=0){
 memcpy(F,B,sizeof F);
 for(int h=0;h<R;h++){
  for(int i=0;i<D[0];i++)if(int a=A[var(h,0,i)])
  for(int j=0;j<D[1];j++)if(int b=A[var(h,1,j)])
  for(int k=0;k<D[2];k++)F[i*M[0]+j*M[1]+k]+=a*b*A[var(h,2,k)];
 }
 int err=0;
 for(int i=0;i<N;i++)err+=bool(mod?F[i]%mod:F[i]);
 return err;
}
int rk,cw,wt,check;
int col[MAXL],at[MAXL];mt19937 rnd(4890345);
int solve(int mod,bool cert){
 for(int j=1;j<=R*L;j++)at[j]=j;
 shuffle(at+1,at+1+R*L,rnd);
 stable_sort(at+1,at+1+R*L,[&](int a,int b){
  auto pri=[&](int j){return mod==2?!!(A[j]&1):abs(A[j])==mod/2;};
  return pri(a)<pri(b);});
 for(int j=1;j<=R*L;j++)col[at[j]]=j;

 int wc=(R*L+64)/64;
 memset(mat,0,sizeof(mat[0])*N);
 for(int h=0;h<R;h++)for(int t=0;t<3;t++){
  int b=(t+1)%3,c=(t+2)%3;
  BITS(j,masks[h][b]) BITS(k,masks[h][c]){
   int ij=j*M[b]+k*M[c];
   for(int i=0;i<D[t];i++)mark(mat[ij+i*M[t]],col[var(h,t,i)]);
  }
 }
 if(cert)memset(dep,0,N*sizeof(dep[0]));
 fill(pii,pii+R*L+1,-1);
 rk=0;wt=N+1;cw=-1;
 for(int u=0;u<N;u++){
  W*v=mat[u];
  assert(F[u]%mod==0);
  v[0]|=(F[u]/mod)&1;
  if(cert)mark(dep[u],u);
  for(int k=wc-1;k>=0;k--){
   while(v[k]){
    int j=k*64+63-__builtin_clzll(v[k]);int r=pii[j];
    if(!j){
     if(cert){
      int w=0; for(int l=0;l<=u/64;l++)w+=__builtin_popcountll(dep[u][l]);
      if(w<wt)wt=w,cw=u;
     }else cw=u;
     goto nxt;
    }
    if(r<0){pii[j]=u;rk++;goto nxt;}
    for(int l=0;l<=k;l++)v[l]^=mat[r][l];
    if(cert)for(int l=0;l<=r/64;l++)dep[u][l]^=dep[r][l];
   }
  }
  nxt:;
 }
 if(cw>=0){
  if(cert){
   check=0;
   for(int u=0;u<N;u++)if(bit(dep[cw],u))check+=F[u]/mod;
   assert(check&1);
  }
  return 0;
 }
 W vec[WW]={1};
 for(int j=1;j<=R*L;j++){
  int r=pii[j];W z=0;
  if(r>=0)for(int l=0;l<=j/64;l++)z^=mat[r][l]&vec[l];
  if(__builtin_parityll(z))mark(vec,j);
 }
 for(int j=1;j<=R*L;j++){
  sol[j]=bit(vec,col[j]);A[j]+=sol[j]*mod;
  if(A[j]>mod)A[j]-=2*mod;
 }
 return 1;
}
void dump(ostream&out,int q,int err){
 out<<"{\"shape\":["<<m<<","<<n<<","<<p<<"],\"rank\":"<<R<<",\"num_cells\":"<<N<<",\"f2_errors\":0,\"full_vars\":"<<R*L<<",\"full_jacobian_rank\":"<<rk<<",\"terms_bitmasks\":[";
 for(int h=0;h<R;h++)out<<(h?",":"")<<"["<<masks[h][0]<<","<<masks[h][1]<<","<<masks[h][2]<<"]";
 out<<"],\"verified_modulus\":"<<q<<",\"integer_contraction_errors\":"<<err;
 if(cw>=0){
  out<<",\"obstructed_next_branch\":true,\"witness_weight\":"<<wt<<",\"carry_sum\":"<<check<<",\"farkas_cells\":[";
  bool first=true;
  for(int u=0;u<N;u++)if(bit(dep[cw],u)){out<<(first?"":",")<<u;first=false;}
  out<<"]";
 }
 if(q>2){
  out<<",\"lift_terms_row_major\":[";
  for(int h=0;h<R;h++){
   out<<(h?",":"")<<"[";
   for(int t=0;t<3;t++){
    out<<(t?",":"")<<"[";
    for(int i=0;i<D[t];i++)out<<(i?",":"")<<A[var(h,t,i)];
    out<<"]";
   }out<<"]";
  }out<<"]";
 }
 out<<"}\n";
}

using S=vector<T>;
vector<S> explore(S s){
 sort(s.begin(),s.end());set<S> seen;seen.insert(s);vector<S> all={s};
 for(int h=0;h<(int)all.size();h++){
  auto p=all[h];
  for(int i=0;i<(int)p.size();i++)for(int j=0;j<(int)p.size();j++)if(i!=j)
  for(int t=0;t<3;t++)if(p[i][t]==p[j][t]){
   auto q=p;q[i][(t+1)%3]^=q[j][(t+1)%3];q[j][(t+2)%3]^=q[i][(t+2)%3];
   sort(q.begin(),q.end());if(seen.insert(q).second)all.push_back(q);
  }
 }
 return all;
}
int main(){
 init("345.in");
 vector<vector<int>> groups={{25,34,33},{28,31,39},{36,42,37,45},{38,46}};
 vector<vector<S>> opts;
 for(auto &g:groups){S q;for(int i:g)q.push_back(masks[i]);opts.push_back(explore(q));}
 int counts[3]={},lo=10000,hi=0,maxt=0,maxentry=0;
 ofstream out("345.class.jsonl");
 map<int,array<int,3>> hist;
 for(int index=0;index<4032;index++){
  int u=index;
  for(int g=3;g>=0;--g){
   const auto& v=opts[g][u%opts[g].size()];u/=opts[g].size();
   for(int k=0;k<(int)v.size();k++)masks[groups[g][k]]=v[k];
  }
  int code=2;
  for(int trial=0;trial<200;trial++){
   for(int h=0;h<R;h++)for(int t=0;t<3;t++)for(int i=0;i<D[t];i++)A[var(h,t,i)]=(masks[h][t]>>i)&1;
   assert(!contract(2));int q=2,err=contract();
   while(q<8&&solve(q,false)){q*=2;assert(!contract(q));err=contract();if(!err)break;}
   if(!err){
    code=0;dump(out,q,err);maxt=max(maxt,trial);
    for(int j=1;j<=R*L;j++)maxentry=max(maxentry,abs(A[j]));
    break;
   }
   if(q==2){assert(!solve(q,true));code=1;dump(out,q,err);break;}
  }
  if(code==2)cerr<<"failed "<<index<<endl;
  counts[code]++;hist[rk][code]++;lo=min(rk,lo);hi=max(rk,hi);
  if(index%500==499)cerr<<index+1<<" checked"<<endl;
 }
 cout<<"exact "<<counts[0]<<" obstructed "<<counts[1]<<" undetermined "<<counts[2]<<" min_rk "<<lo<<" max_rk "<<hi<<" max_trial "<<maxt<<" max_abs "<<maxentry<<endl;
 for(auto [k,v]:hist)cout<<k<<" "<<v[0]<<" "<<v[1]<<" "<<v[2]<<endl;
}
