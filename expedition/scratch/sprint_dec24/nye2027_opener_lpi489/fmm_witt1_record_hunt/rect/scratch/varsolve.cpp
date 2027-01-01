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
void dump(const char *file, int q,int err){
 string path=string(file)+".json";ofstream out(path);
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
int main(int argc,char**argv){
 for(int a=1;a<argc;a++){
  for(int trial=0;trial<250;trial++){
   init(argv[a]);assert(!contract(2));
   int q=2,err=contract();
   while(q<8&&solve(q,false)){q*=2;assert(!contract(q));err=contract();if(!err)break;}
   if(!err){
    cout<<argv[a]<<" exact "<<q<<" trial "<<trial<<endl;
    string f=argv[a];f+=".z";
    ofstream o(f);o<<R<<" 3 4 5\n";
    for(int j=1;j<=R*L;j++)o<<A[j]<<(j%L?' ':'\n');
    break;
   }
   if(q==2){cout<<argv[a]<<" obstructed"<<endl;break;}
   if(trial==249)cout<<argv[a]<<" failed"<<endl;
  }
 }
}
