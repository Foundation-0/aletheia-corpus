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
 int off=rr(s);
 int count=0;
 Shell bank[8];
 int best=-1;
 for(int j=0;j<s;++j){
  const auto &e=v[off]; if(++off==s)off=0;
  if(e.g&used || e.mask&mask)continue;
  int score=e.a+e.b+rr(5);
  if(score>best)bank[0]=e,best=score;
  if(++count==40)break;
 }
 if(!count)return false;
 off=rr(s);
 for(int j=-1;j<s;++j){
  const auto &e=j<0?bank[0]:v[off]; if(++off==s)off=0;
  if(e.g&used || e.mask&mask)continue;
  if(frame(i+1,used|e.g,mask|e.mask)){
   rows[i]={{0,e.a,m-l-e.b,m-l}};return true;
  }
  if(calls<=0)return false;
 }
 return false;
}
const int CAP=4096, W=CAP/64;
U forbid[14][B][W];
Row cand[14][CAP];
int len[14],ch[14],pos[14],R,order2[14];
long long cc[40],tc,tests,ncand[40];
int term,branch;
int used[60];
void all(int t,int *v,int s){
 int *r=cur.r;
 int w[B];
 if(--leftnodes<0)return;
 while(s>=k+1-t){
  int x=v[--s];
  for(int j=0;j<t;++j){
   int d=abs(x-r[j]);
   if(occ[d])goto bad;
   for(int a=0;a<j;++a)if(ds[t][a]==d)goto bad;
   ds[t][j]=d;
  }
  r[t]=x;
  if(t==k){
   int b=len[R]++;
   cand[R][b]=cur;
   int u=b/64;U bit=1ULL<<(b&63);
   for(int h=4;h<=t;++h)for(int j=0;j<h;++j)forbid[R][ds[h][j]][u]|=bit;
   if(len[R]==CAP){leftnodes=-2;return;}
  }else{
   int q=0;
   for(int j=0;j<t;++j)occ[ds[t][j]]=true;
   for(int j=0;j<s;++j){
    int y=v[j]; if(!occ[abs(x-y)])w[q++]=y;
   }
   if(q>=k-t)all(t+1,w,q);
   for(int j=0;j<t;++j)occ[ds[t][j]]=false;
   if(leftnodes<0)return;
  }
  bad:;
 }
}
struct Mask{
 U a[W];
};
Mask act[14][14];
bool matchrows(int t){
 int i=order2[t]; ++cc[t];
 if(--branch<0)return false;
 for(int h=0;h<(len[i]+63)/64;++h){
  U a=act[t][i].a[h];
  while(a){
   int x=h*64+__builtin_ctzll(a);a&=a-1;
   ch[i]=x;
   if(t==term-1)return true;
   int *r=cand[i][x].r;
   int ds2[55],q=0;
   for(int p=4;p<=k;++p)for(int j=0;j<p;++j)ds2[q++]=abs(r[p]-r[j]);
   int b=-1,mn=INT_MAX;
   for(int j=t+1;j<term;++j){
    int y=order2[j],nw=(len[y]+63)/64;
    U *out=act[t+1][y].a;
    memcpy(out,act[t][y].a,nw*sizeof(U));
    for(int p=0;p<q;++p){
     U *f0=forbid[y][ds2[p]];
     for(int z=0;z<nw;++z)out[z]&=~f0[z];
    }
    int count=0;
    for(int z=0;z<nw;++z)count+=__builtin_popcountll(out[z]);
    if(count<mn)mn=count,b=j;
    if(!mn)break;
   }
   if(!mn)continue;
   swap(order2[t+1],order2[b]);
   if(matchrows(t+1))return true;
   swap(order2[t+1],order2[b]);
   if(branch<0)return false;
  }
 }
 return false;
}
bool finish(int *o){
 ++tc;
 for(R=0;R<term;++R){
  cur=rows[o[R]];
  int v[B];int s=0;int *r=cur.r,l=r[3];
  for(int h=r[1];h<l;h+=64){
   U a=word(B+h)&word(B-r[1]+h)&word(B-r[2]+h)&word(B-r[3]+h);
   if(h+64>l)a&=(1ULL<<(l-h))-1;
   while(a){int x=h+__builtin_ctzll(a);a&=a-1;v[s++]=x;}
  }
  if(s<k-3)return false;
  int clear=(len[R]+63)/64;
  if(clear)for(int d=0;d<=m;++d)memset(forbid[R][d],0,sizeof(U)*clear);
  len[R]=0;leftnodes=500000;
  for(int l=s;l>1;--l)swap(v[l-1],v[rr(l)]);all(4,v,s);
  ncand[R]+=len[R];
  if(len[R]==0)return false;
  order2[R]=R;
  memset(act[0][R].a,255,sizeof(U)*((len[R]+63)/64));
  if(len[R]%64)act[0][R].a[len[R]/64]=(1ULL<<(len[R]%64))-1;
 }
 ++tests;
 sort(order2,order2+term,[](int a,int b){return len[a]<len[b];});
 branch=20000;
 if(!matchrows(0))return false;
 for(int i=0;i<term;++i)rows[o[i]]=cand[i][ch[i]];
 return true;
}

const int nSamples=256;
struct Option{
 Row r;
 unsigned short d[40];double wt;
} opt[30][nSamples];
int lim[30],numD,o[40];
double load1[B],price[B];
bool select1(int c,int nodes){
 int num=n-c;
 for(int v=c;v<n;++v){
  int i=o[v];
  int j=0;
  for(;j<nSamples;++j){
   if(!gen(i,c,nodes))break;
   Option &a=opt[i][j];
   a.r=cur;
   int q=0;
   for(int h=4;h<=k;++h)for(int t=0;t<h;++t)a.d[q++]=abs(cur.r[h]-cur.r[t]);
  }
  if(!j)return false;
  lim[i]=j;
 }
 double goal=double(num*numD)/(m-6*n-numD*c);
 for(int d=1;d<=m;++d)price[d]=0;
 int best=-1,jbest=-1; double high=-1;
 for(int round=0;round<9;++round){
  memset(load1,0,sizeof load1);
  for(int v=c;v<n;++v){
   int i=o[v];
   double tot=0;
   for(int j=0;j<lim[i];++j){
    Option &a=opt[i][j]; double x=0;
    for(int h=0;h<numD;++h)x-=price[a.d[h]];
    tot+=(a.wt=exp(x));
   }
   double norm=1/tot;
   for(int j=0;j<lim[i];++j){
    Option &a=opt[i][j]; double u=a.wt*norm;
    for(int h=0;h<numD;++h)load1[a.d[h]]+=u;
    if(round==8){
     double val=u*(.4+rr(600)*.001);
     if(val>high)best=v,jbest=j,high=val;
    }
   }
  }
  double eta=0.54*min(1.,10./numD);
  for(int d=1;d<=m;++d)if(!occ[d])price[d]+=eta*(min(load1[d],2.0)-goal-0.19*price[d]);
 }
 swap(o[c],o[best]);cur=opt[o[c]][jbest].r;
 return true;
}
int main(int ac,char**av){
 n=atoi(av[1]);k=atoi(av[2]);m=atoi(av[3]);st=atoll(av[4]);int nodes=atoi(av[5]),iter=atoi(av[6]),rsts=atoi(av[7]);term=atoi(av[8]);loosen=ac>9?atoi(av[9]):n;
 for(int t=0;t<n*4;++t)for(int a=1;a<=min(62,2*n+loosen);++a)for(int b=a+1;b<=min(63,2*n+loosen)&&t+a+b<4*n;++b){
   __uint128_t u=1;
   choices[t].push_back({a,b,(1ULL<<a)|(1ULL<<b),(u|(u<<a)|(u<<b)|(u<<(a+b)))<<t});
 }
 for(auto& v:choices)for(int j=v.size();j>1;--j)swap(v[j-1],v[rr(j)]);
 int c=0;numD=k*(k+1)/2-6;
 for(int t=0;t<rsts;++t){
  calls=360;
  if(!frame(0,0,0))continue;
  memset(f,0,sizeof f);
  for(int x=1;x<=m;++x)flip(x); memset(occ,0,sizeof occ);
  for(int i=0;i<n;++i){
   o[i]=i;
   for(int a=1;a<4;++a)for(int b=0;b<a;++b)flip(rows[i].r[a]-rows[i].r[b]);
  }
  c=0;
  for(int z=0;z<iter;++z){
   if(c==n-term){
    if(finish(o+c)){
     c=n;
     for(int j=0;j<n;++j)rows[j].print();
     cerr<<"success "<<n<<" "<<k<<" "<<m<<" "<<t<<" "<<z<<"\n"; goto done;
    }
    if(!c)break;
    int a=c-1;if(rr(3)==0)a=rr(c);swap(o[a],o[--c]); update(rows[o[c]]);
   }
   
   if(select1(c,nodes)){ int i=o[c];
    update(rows[i]=cur);++c;
    if(c==n){
     for(int j=0;j<n;++j)rows[j].print();
     cerr<<"success "<<n<<" "<<k<<" "<<m<<" "<<t<<" "<<z<<"\n"; goto done;
    }
   }else if(c){
    int a=c-1;if(rr(3)==0)a=rr(c);swap(o[a],o[--c]); update(rows[o[c]]);
   }
  }
 }
 done:
 cerr<<"done "<<tests<<"/"<<tc<<" ";for(int i=0;i<term;++i)cerr<<ncand[i]/max(tc,1LL)<<"/"<<cc[i]<<" "; for(int i=0;i<n;++i)cerr<<counts[i]<<"/"<<tries[i]<<" ";
 cerr<<"time "<<(double)clock()/CLOCKS_PER_SEC<<"\n";
 return c!=n;
}
