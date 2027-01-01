// Independent restricted-row check. Coordinates are zero-based, C fastest.
#include <bits/stdc++.h>
#include <cassert>
using namespace std;
using T=array<int,3>;
using W=uint64_t;
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int m,n,p,r,k,mode,id,axis,count=0;
 while(cin>>m>>n>>p>>r>>k>>mode>>id>>axis){
  int d[]={m*n,n*p,m*p},L=d[0]+d[1]+d[2],N=d[0]*d[1]*d[2];
  vector<T>s(r),cross;
  vector<int>b(N);
  for(auto&t:s){
   for(int a=0;a<3;a++){cin>>t[a];assert(t[a]>0&&t[a]<(1<<d[a]));}
   for(int i=t[0];i;i&=i-1)for(int j=t[1];j;j&=j-1)for(int l=t[2];l;l&=l-1)
    b[(__builtin_ctz(i)*d[1]+__builtin_ctz(j))*d[2]+__builtin_ctz(l)]++;
  }
  for(int i=0;i<m;i++)for(int j=0;j<n;j++)for(int l=0;l<p;l++)b[((i*n+j)*d[1]+j*p+l)*d[2]+i*p+l]--;
  for(int v:b)assert(v%2==0);
  if(mode==2)for(int i=0;i<r;i++)for(int j=0;j<r;j++)if(i!=j)for(int a=0;a<3;a++)if(s[i][a]==s[j][a])cross.push_back({i,j,a});
  int cols=r*L+(cross.size()*d[0])+(id<0?0:3*d[0]*d[0]),w=(cols+63)/64;
  vector<int>piv(cols,-1); vector<W>rows(w*k),sum(w);
  int rank=0,total=0;vector<bool>seen(N);
  for(int h=0;h<k;h++){
   int u;cin>>u;assert(cin&&u>=0&&u<N&&!seen[u]);seen[u]=true;total+=b[u]/2;
   int v[]={u/d[2]/d[1],u/d[2]%d[1],u%d[2]};
   W*z=&rows[h*w];auto mark=[&](int j){z[j/64]|=1ULL<<(j%64);};
   int off=0;auto bit=[&](int i,int a){return s[i][a]>>v[a]&1;};
   for(int i=0;i<r;i++)for(int a=0;a<3;a++){
    if(bit(i,(a+1)%3)&&bit(i,(a+2)%3)&&(mode!=1||bit(i,a)))mark(off+v[a]);
    off+=d[a];
   }
   for(auto [i,j,a]:cross){
    if(bit(i,(a+1)%3)&&bit(j,(a+2)%3))mark(off+v[a]);
    off+=d[a];
   }
   if(id>=0)for(int a=0;a<3;a++){
    if(a!=axis&&bit(id,a))mark(off+v[(a+1)%3]*d[0]+v[(a+2)%3]);
    off+=d[0]*d[0];
   }
   for(int j=0;j<w;j++)sum[j]^=z[j];
   for(int j=w-1;j>=0;j--)while(z[j]){
    int t=j*64+63-__builtin_clzll(z[j]);
    if(piv[t]<0){piv[t]=h;rank++;goto done;}
    W*y=&rows[piv[t]*w];for(int a=0;a<=j;a++)z[a]^=y[a];
   }
   done:;
  }
  assert(total%2&&rank+1==k);for(W x:sum)assert(!x);count++;
 }
 assert(cin.eof());cerr<<"PASS restricted circuits "<<count<<endl;
}
