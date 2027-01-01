#include <bits/stdc++.h>
#define main walk_main
#include "walk.cpp"
#undef main
#define main lift_main
namespace Witt {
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
int solve(int mod,bool cert){
 int wc=(R*L+64)/64;
 memset(mat,0,sizeof(mat[0])*N);
 for(int h=0;h<R;h++)for(int t=0;t<3;t++){
  int b=(t+1)%3,c=(t+2)%3;
  BITS(j,masks[h][b]) BITS(k,masks[h][c]){
   int ij=j*M[b]+k*M[c];
   for(int i=0;i<D[t];i++)mark(mat[ij+i*M[t]],var(h,t,i));
  }
 }
 static vector<short> src[MAXN];
 fill(pii,pii+R*L+1,-1);
 rk=0;wt=N+1;cw=-1;
 for(int u=0;u<N;u++){
  W*v=mat[u];
  assert(F[u]%mod==0);
  v[0]|=(F[u]/mod)&1;
  if(cw<0)src[u].clear();
  for(int k=wc-1;k>=0;k--){
   while(v[k]){
    int j=k*64+63-__builtin_clzll(v[k]);int r=pii[j];
    if(!j){
     if(cw<0){
      cw=u;memset(dep[cw],0,sizeof dep[cw]);mark(dep[cw],u);
      for(int h=u;h>=0;h--)if(bit(dep[cw],h))for(int l:src[h])dep[cw][l/64]^=1ULL<<(l%64);
      wt=0;for(int l=0;l<=u/64;l++)wt+=__builtin_popcountll(dep[cw][l]);
     }
     goto nxt;
    }
    if(r<0){pii[j]=u;rk++;goto nxt;}
    for(int l=0;l<=k;l++)v[l]^=mat[r][l];
    if(cw<0)src[u].push_back(r);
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
  sol[j]=bit(vec,j);A[j]+=sol[j]*mod;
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

void verify(){
 assert(cw>=0);
 int odd=0;
 W z[WW]={};
 for(int u=0;u<N;u++)if(bit(dep[cw],u)){
  odd^=(F[u]/2)&1;
  int v[3]={u/M[0],(u/M[1])%D[1],u%D[2]};
  for(int h=0;h<R;h++)for(int t=0;t<3;t++){
   int b=(t+1)%3,c=(t+2)%3;
   if((masks[h][b]>>v[b]&1)&&(masks[h][c]>>v[c]&1)){
    int j=var(h,t,v[t]);z[j/64]^=1ULL<<(j%64);
   }
  }
 }
 assert(odd==1);
 for(W x:z)assert(!x);
}

}
#undef main
int main(int argc,char**argv){
 if(argc<6)return 1;
 Witt::init(argv[1]);rng=stoul(argv[2]);int steps=stoi(argv[3]),interval=stoi(argv[4]);
 string prefix=argv[5];
 ofstream out(prefix+".jsonl");
 State s={},start={};
 s.r=Witt::R;
 M=Witt::m;N=Witt::n;P=Witt::p;
 for(int h=0;h<s.r;h++)for(int t=0;t<3;t++)s.x[t][h]=Witt::masks[h][t];
 s.build();start.copy(s);
 int low=INT_MAX,high=0,drop=0,checks=0,lifts=0;
 cout<<"input "<<argv[1]<<" seed "<<rng<<" steps "<<steps<<" interval "<<interval<<endl;
 for(int step=1;step<=steps;step++){
  if(!s.n)s.copy(start);
  Edge p=s.e[pick(s.n)];
  if(next_u32()&1)s.flip(p.i,p.j,p.t);else s.flip(p.j,p.i,p.t);
  if(s.di>=0){
   do{s.reduce();}while(s.di>=0);
   dump(s,(prefix+"_drop").c_str(),++drop);cout<<"drop "<<step<<' '<<s.r<<endl;s.copy(start);
  }
  if(step%interval==0){
   checks++;
   for(int h=0;h<s.r;h++)for(int t=0;t<3;t++){
    Witt::masks[h][t]=s.x[t][h];
    for(int i=0;i<Witt::D[t];i++)Witt::A[Witt::var(h,t,i)]=(s.x[t][h]>>i)&1;
   }
   assert(!Witt::contract(2));
   if(Witt::solve(2,true)){
    dump(s,(prefix+"_mod4").c_str(),++lifts);
    cout<<"lift "<<step<<" rk "<<Witt::rk<<endl;
    if(lifts>=3)break;
   }else{Witt::verify();Witt::dump(out,2,Witt::contract());}
   low=min(low,Witt::rk);high=max(high,Witt::rk);
  }
 }
 cout<<"checks "<<checks<<" lifts "<<lifts<<" rank_min "<<low<<" rank_max "<<high<<" drops "<<drop<<endl;
}
