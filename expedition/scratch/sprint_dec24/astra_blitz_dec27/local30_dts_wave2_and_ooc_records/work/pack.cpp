#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
U st;
unsigned rnd(){st^=st<<13;st^=st>>7;st^=st<<17;return st>>16;}
int rr(int n){return (U(rnd())*n)>>32;}
const int B=1024;
int n,k,m;
struct Row{
 int r[12];
 void print(){
  sort(r,r+k+1);
  for(int j=0;j<=k;++j)printf("%d%c",r[j]," \n"[j==k]);
 }
} rows[40],cur;
U f[52];
bool occ[2*B];
void flip(int d){occ[d]^=1;for(int p:{B-d,B+d})f[p/64]^=1ULL<<(p&63);}
void update(const Row& a){
 for(int i=1;i<=k;++i)for(int j=0;j<i;++j)flip(abs(a.r[i]-a.r[j]));
}
U word(int x){
 int b=x>>6,l=x&63;
 return (f[b]>>l)|(l?f[b+1]<<(64-l):0);
}
int leftnodes,mode;
int counts[40],tries[40];
int ds[12][12];
bool dfs(int t,int *v,int s){
 int *r=cur.r;
 int w[B];
 int l=r[1];
 if(--leftnodes<0)return false;
 while(s>=k+1-t){
  int h=rr(s);
  if(t==2||t==3){
   int d= t==2?v[h]:l-v[h];
   for(int z=0;z<(t==2?4:3);++z){
    int a=rr(s);
    if((t==2?v[a]:l-v[a])<d)h=a,d=t==2?v[h]:l-v[h];
   }
  }
  int x=v[h];v[h]=v[--s];
  for(int j=0;j<t;++j){
   int d=abs(x-r[j]);
   if(occ[d])goto bad;
   for(int a=0;a<j;++a)if(ds[t][a]==d)goto bad;
   ds[t][j]=d;
  }
  r[t]=x;
  if(t==k)return true;
  {
   int q=0;
   for(int j=0;j<t;++j)occ[ds[t][j]]=true;
   for(int j=0;j<s;++j){
    int y=v[j]; if(!occ[abs(x-y)])w[q++]=y;
   }
   bool ok=q>=k-t&&dfs(t+1,w,q);
   for(int j=0;j<t;++j)occ[ds[t][j]]=false;
   if(ok)return true;
   if(leftnodes<0)return false;
  }
  bad:;
 }
 return false;
}
bool gen(int num,int nodes,int limit){
 ++tries[num];
 int v[B];int c=0;
 for(int l=m;l>=m*6/10&&c<limit;--l)if(!occ[l]){
  if(!c&&num<n-1&&rr(4)==0)continue;
  ++c;
  int s=0;
  for(int h=0;h<l;h+=64){
   U a=f[(B+h)/64]&word(B-l+h);
   if(h+64>l)a&=(1ULL<<(l-h))-1;
   while(a){int x=h+__builtin_ctzll(a);a&=a-1;if(2*x!=l)v[s++]=x;}
  }
  cur.r[0]=0;cur.r[1]=l;
  leftnodes=nodes;
  if(dfs(2,v,s)){
   ++counts[num];return true;
  }
 }
 return false;
}
int main(int ac,char**av){
 n=atoi(av[1]);k=atoi(av[2]);m=atoi(av[3]);st=atoll(av[4]);int nodes=atoi(av[5]),iter=atoi(av[6]),rsts=atoi(av[7]);
 for(int x=1;x<=m;++x)flip(x); memset(occ,0,sizeof occ);
 int c=0;
 for(int t=0;t<rsts;++t){
  while(c)update(rows[--c]);
  for(int z=0;z<iter;++z){
   bool last=c==n-1;
   if(gen(c,last?nodes*6:nodes,last?4:2)){
    update(rows[c++]=cur);
    if(c==n){
     for(int i=0;i<n;++i)rows[i].print();
     cerr<<"success "<<n<<" "<<k<<" "<<m<<" "<<t<<" "<<z<<"\n"; goto done;
    }
   }else if(c){
    int a=rr(c); update(rows[a]); rows[a]=rows[--c];
   }
  }
 }
 done:
 for(int i=0;i<n;++i)cerr<<counts[i]<<"/"<<tries[i]<<" ";
 cerr<<"time "<<(double)clock()/CLOCKS_PER_SEC<<"\n";
 return c!=n;
}
