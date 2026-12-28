#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
U st;
unsigned rnd(){st^=st<<13;st^=st>>7;st^=st<<17;return st>>16;}
int rr(int n){return (U(rnd())*n)>>32;}
const int B=1024;
int n,k,m,fix,prob,sz[30],r[30][12],idx[2*B],touch[2*B],miss;
U f[52];
int rad(int d){return B+d;}
void flip(int d){for(int p:{B-d,B+d})f[p/64]^=1ULL<<(p&63);}
void put(int i,int x){
 for(int j=0;j<sz[i];++j){
  int d=abs(r[i][j]-x);
  if(idx[d])abort();
  flip(d);idx[d]=i+1;touch[d]=r[i][j]+x;
 }
 r[i][sz[i]++]=x;miss--;
}
int del(int i,int j){
 int x=r[i][j];r[i][j]=r[i][--sz[i]];
 for(int l=0;l<sz[i];++l){int d=abs(x-r[i][l]);idx[d]=0;flip(d);}
 miss++;
 return x;
}
U word(int x){
 int b=x>>6,l=x&63;
 return (f[b]>>l)|(l?f[b+1]<<(64-l):0);
}
int best=100;
int zero[B],one[B];
int steps;
int taboo[30][B+1];
template<int W>
bool step(int i){
 int z=0,o=0,low=0,hi=r[i][1];
 U a[W],b[W]={};
 for(int h=0;h<W;++h)a[h]=~0ULL;
 for(int j=0;j<sz[i];++j){
  int x=B-r[i][j];
  for(int h=0;h<W;++h){U g=word(x+h*64);b[h]=(b[h]&g)|a[h];a[h]&=g;}
 }
 for(int h=0;h<W && 64*h<hi;++h){
  U mask=(hi-64*h>=64?~0ULL:(1ULL<<(hi-64*h))-1);
  U w=a[h]&mask;
  while(w){int x=64*h+__builtin_ctzll(w);w&=w-1;if(taboo[i][x]<=steps||miss==1)zero[z++]=x;}
  if(!z){w=(b[h]&~a[h])&mask;while(w){int x=64*h+__builtin_ctzll(w);w&=w-1;if(taboo[i][x]<=steps)one[o++]=x;}}
 }
 while(z||o){
  bool clash=!z;
  if(clash&&rr(100)>=prob)return false;
  int *p=z?zero:one;int &c=z?z:o;
  int h=rr(c),x=p[h];p[h]=p[--c];
  int d=0;
  for(int j=0;j<sz[i];++j){int y=r[i][j];if(y==x)goto bad;
   if(idx[abs(x-y)])d=abs(x-y);
   for(int l=0;l<j;++l)if(y+r[i][l]==2*x)goto bad;
  }
  if(clash){
   int t=idx[d]-1;
   if(t==i||t<0)goto bad;
   int which=-1;
   for(int j=fix;j<sz[t];++j)if(abs(2*r[t][j]-touch[d])==d){
    if(which<0||rr(2))which=j;
   }
   if(which<0)goto bad;
   taboo[t][del(t,which)]=steps+3+rr(7);
  }
  put(i,x);
  return true;
  bad:;
 }
 return false;
}
void run(int it){
 memset(f,0,sizeof f);memset(idx,0,sizeof idx);memset(taboo,0,sizeof taboo);
 for(int x=1;x<=m;++x)flip(x);
 miss=n*(k+1);
 for(int i=0;i<n;++i){sz[i]=0;put(i,0);put(i,m-i);}
 int w=(m+63)/64;
 for(steps=1;steps<=it;++steps){
  int v[30],c=0;
  for(int j=0;j<n;++j)if(sz[j]<=k)v[c++]=j;
  int i=v[rr(c)];
  if((w<=4?step<4>(i):w<=6?step<6>(i):w<=8?step<8>(i):w<=10?step<10>(i):step<16>(i))){
   if(miss<best)best=miss;
   if(miss==0){
    for(int j=0;j<n;++j){sort(r[j],r[j]+sz[j]);for(int h=0;h<=k;++h)printf("%d%c",r[j][h],h==k?'\n':' ');}
    return;
   }
   continue;
  }
  int j=rr(100)<55?i:rr(n);while(sz[j]<=fix)j=rr(n);
  int cnt=rr(100)<35?2:1;
  while(cnt--&&sz[j]>fix)taboo[j][del(j,fix+rr(sz[j]-fix))]=steps+2+rr(6);
 }
}
int main(int ac,char**av){
 n=atoi(av[1]);k=atoi(av[2]);m=atoi(av[3]);st=atoll(av[4]);fix=2;prob=atoi(av[5]);int a=atoi(av[6]),b=atoi(av[7]);
 for(int t=0;t<b;++t){run(a);if(best==0){cerr<<"success "<<n<<" "<<k<<" "<<m<<" "<<t<<" "<<steps<<"\n";break;}}
 cerr<<"best "<<best<<" time "<<(double)clock()/CLOCKS_PER_SEC<<"\n";
 return !!best;
}
