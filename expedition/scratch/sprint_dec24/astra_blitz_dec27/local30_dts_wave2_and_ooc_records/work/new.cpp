#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
U st;
unsigned rnd(){st^=st<<13;st^=st>>7;st^=st<<17;return st>>16;}
int rr(int n){return (U(rnd())*n)>>32;}
const int B=1024;
int n,k,m,loosen;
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
 for(int i=4;i<=k;++i)for(int j=0;j<i;++j)flip(abs(a.r[i]-a.r[j]));
}
U word(int x){
 int b=x>>6,l=x&63;
 return (f[b]>>l)|(l?f[b+1]<<(64-l):0);
}
int leftnodes;
int counts[40],tries[40];
int ds[12][12];
bool dfs(int t,int *v,int s){
 int *r=cur.r;
 int w[B];
 if(--leftnodes<0)return false;
 while(s>=k+1-t){
  int h=rr(s);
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
bool gen(int i,int num,int nodes){
 ++tries[num];
 int v[B];int s=0;cur=rows[i];int *r=cur.r;
 int l=r[3];
 for(int h=r[1];h<l;h+=64){
  U a=word(B+h)&word(B-r[1]+h)&word(B-r[2]+h)&word(B-r[3]+h);
  if(h+64>l)a&=(1ULL<<(l-h))-1;
  while(a){int x=h+__builtin_ctzll(a);a&=a-1;v[s++]=x;}
 }
 leftnodes=nodes;
 if(s>=k-3 && dfs(4,v,s)){++counts[num];return true;}
 return false;
}
struct Shell{int a,b;U g;__uint128_t mask;};
vector<Shell> choices[110];
int calls;
bool frame(int i,U used,__uint128_t mask){
 if(i==n)return true;
 if(--calls<0)return false;
 int l=~U(mask)?__builtin_ctzll(~U(mask)):64+__builtin_ctzll(~U(mask>>64));
 auto &v=choices[l];
 int s=v.size();if(!s)return false;
 int p=rr(s);
 for(int j=0;j<s;++j){
  const auto &e=v[p]; if(++p==s)p=0;
  if(e.g&used || e.mask&mask)continue;
  if(frame(i+1,used|e.g,mask|e.mask)){
   rows[i]={{0,e.a,m-l-e.b,m-l}};return true;
  }
  if(calls<=0)return false;
 }
 return false;
}

int val(int i){
 int *r=rows[i].r,l=r[3],s=0;
 for(int h=0;h<l;h+=64){
  U a=word(B+h)&word(B-r[1]+h)&word(B-r[2]+h)&word(B-r[3]+h);
  if(h+64>l)a&=(1ULL<<(l-h))-1;
  s+=__builtin_popcountll(a);
 }
 return s;
}
int tries2, o[40],scores[B];
long long cnt;
int rate(int c){
 int v=0;
 for(int j=c;j<n;++j){
   int f=val(o[j]);
   v+=scores[f];
 }
 return v;
}
int nearest(int c){
 int b=c,w=99999;
 for(int j=c;j<n;++j){
  int z=val(o[j])+rr(3);
  if(z<w)b=j,w=z;
 }
 return b;
}
bool fillone(int i,int c,int nodes,int samples){
 if(samples==1)return gen(i,c,nodes);
 Row win;int best=INT_MIN;
 for(int j=0;j<samples;++j){
  if(!gen(i,c,nodes))break;
  update(cur);
  int sc=rate(c+1);
  update(cur);
  if(sc>best)win=cur,best=sc;
 }
 if(best==INT_MIN)return false;
 cur=win;
 return true;
}
int main(int ac,char**av){
 n=atoi(av[1]);k=atoi(av[2]);m=atoi(av[3]);st=atoll(av[4]);int nodes=atoi(av[5]),iter=atoi(av[6]),rsts=atoi(av[7]);loosen=ac>=9?atoi(av[8]):0;
 for(int t=0;t<n*4;++t)for(int a=1;a<=min(62,2*n+loosen);++a)for(int b=a+1;b<=min(63,2*n+loosen)&&t+a+b<4*n;++b){
   __uint128_t u=1;
   choices[t].push_back({a,b,(1ULL<<a)|(1ULL<<b),(u|(u<<a)|(u<<b)|(u<<(a+b)))<<t});
 }
 for(auto& v:choices)for(int j=v.size();j>1;--j)swap(v[j-1],v[rr(j)]);
 int c=0;tries2=atoi(av[9]);for(int i=0;i<B;++i)scores[i]=round(1e5*log(max(.1,i-k+4.)) );
 for(int t=0;t<rsts;++t){
  calls=3000;
  if(!frame(0,0,0))continue;
  memset(f,0,sizeof f);
  for(int x=1;x<=m;++x)flip(x); memset(occ,0,sizeof occ);
  for(int i=0;i<n;++i){
   o[i]=i;
   for(int a=1;a<4;++a)for(int b=0;b<a;++b)flip(rows[i].r[a]-rows[i].r[b]);
  }
  c=0;
  for(int z=0;z<iter;++z){
   int p=nearest(c);swap(o[p],o[c]);int i=o[c];
   if(fillone(i,c,nodes,c>=n-2?1:tries2)){
    update(rows[i]=cur);++c;
    if(c==n){
     for(int j=0;j<n;++j)rows[j].print();
     cerr<<"success "<<n<<" "<<k<<" "<<m<<" "<<t<<" "<<z<<"\n"; goto done;
    }
   }else if(c){
    int a=rr(c);if(rr(2))a=c-1;
    swap(o[a],o[--c]); update(rows[o[c]]);
    if(c&&rr(3)==0){
     a=rr(c);swap(o[a],o[--c]); update(rows[o[c]]);
    }
   }
  }
 }
 done:
 for(int i=0;i<n;++i)cerr<<counts[i]<<"/"<<tries[i]<<" ";
 cerr<<"time "<<(double)clock()/CLOCKS_PER_SEC<<"\n";
 return c!=n;
}
