#include <immintrin.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>
#include <ctime>
using namespace std;
using U=uint64_t;
using Mask=__uint128_t;
static const int MAX=16, L=640;
int n,k,M,steps,peak,rep,lim,mode;
long long nodes,by[100],caps;
mt19937 gen;
inline unsigned rnd(unsigned m){return (U(gen())*m)>>32;}
inline Mask b(int x){return Mask(1)<<x;}
inline int low(Mask x){return U(x)?__builtin_ctzll(U(x)):64+__builtin_ctzll(U(x>>64));}
struct Frame {Mask bits;int a,b,c;};
vector<Frame> frames[MAX*6];
int row[MAX][10], lefts;
void setup(){
 for(int a=1;a<=2*n;a++)for(int y=a+1;y<=2*n;y++)for(int c=0;c+a+y<4*n;c++){
  Mask p=b(c)|b(c+a)|b(c+y)|b(c+y+a)|b(4*n+a-1)|b(4*n+y-1);
  for(Mask s=p;s;s&=s-1)frames[low(s)].push_back({p,a,y,c});
 }
}
bool cover(Mask rem,int i){
 if(!rem)return true;
 if(--lefts<=0)return false;
 int best=-1,m=100000;
 for(Mask s=rem;s;s&=s-1){
  int t=low(s),c=0;
  for(auto &v:frames[t])if(!(v.bits&~rem)&&++c>=m)break;
  if(c==0)return false;
  if(c<m)m=c,best=t;
 }
 auto &vs=frames[best];int h=rnd(vs.size());
 for(int j=0;j<(int)vs.size();j++){
  Frame v=vs[h];if(++h==(int)vs.size())h=0;
  if(v.bits&~rem)continue;
  if(cover(rem^v.bits,i+1)){
   int *r=row[i];r[0]=0;r[1]=v.a;r[2]=M-v.c-v.b;r[3]=M-v.c;return true;
  }
  if(lefts<=0)break;
 }
 return false;
}
struct Bits {
 U a[2*L/64+2]{};
 void flip(int d){a[(L+d)/64]^=U(1)<<((L+d)%64);a[(L-d)/64]^=U(1)<<((L-d)%64);}
 U slice(int pos)const {pos+=L;int z=pos/64;int shift=pos%64;return shift?((a[z]>>shift)|(a[z+1]<<(64-shift))):a[z];}
} freeD;
void init(){
 do{lefts=2500;}while(!cover(b(6*n)-1,0));
 freeD=Bits();
 for(int j=2*n+1;j<=M-4*n;j++)freeD.flip(j);
}
// Number of free places ignoring midpoints and interior-interior conflicts.
inline int count4(int i){
 int *r=row[i],cnt=0;
 for(int j=0;j<=M-4*n;j+=64){
  U s=freeD.slice(j)&freeD.slice(j-r[1])&freeD.slice(j-r[2])&freeD.slice(j-r[3]);
  cnt+=__builtin_popcountll(s);
 }
 return cnt;
}
int tries=0,bestx[10];
int starts[100],total[100];
inline int option(int i,int t){
 int *r=row[i],cnt=0;
 U w[10];
 int l=0;
 for(int j=0;j<=M-4*n;j+=64){
  U s=freeD.slice(j);
  for(int h=1;h<t;h++)s&=freeD.slice(j-r[h]);
  w[l++]=s;
  cnt+=__builtin_popcountll(s);
 }
 if(!cnt)return -1;
 unsigned rank=rnd(cnt);
 for(int p=0;p<l;p++){
  unsigned c=__builtin_popcountll(w[p]);
  if(rank<c){
   int x=64*p+__builtin_ctzll(_pdep_u64(U(1)<<rank,w[p]));
   for(int a=0;a<t;a++)for(int b=a+1;b<t;b++)if(r[a]+r[b]==2*x)return -1;
   return x;
  }
  rank-=c;
 }
 return -1;
}
double high;
inline void score(int i){
 tries--;
 double merit=1;
 int least=1000;
 for(int j=i+1;j<n;j++){
  int c=count4(j);
  if(c<k-3)return;
  least=min(least,c);
  merit*=c;
 }
 merit*=least;
 int *r=row[i];int spread=*max_element(r+4,r+k+1)-*min_element(r+4,r+k+1);
 for(int t=0;t<4;t++)merit*=1+double(spread)/M;

 if(merit>high){
  high=merit;
  for(int h=4;h<=k;h++)bestx[h]=row[i][h];
 }
}
int ahead;
inline void flip(int *r,int h){for(int l=0;l<h;l++)freeD.flip(abs(r[l]-r[h]));}
void sample(int i){
 int *r=row[i];
 for(int trial=0;trial<mode/100;trial++){
  int h=4;
  for(;h<=k;h++){
   int x=option(i,h);
   if(x<0)break;
   r[h]=x;
   flip(r,h);
  }
  if(h>k)score(i);
  while(h>4)flip(r,--h);
 }
}

struct Choice {
 int x[4],ds[22];
};
#ifndef WIDTH
#define WIDTH 4
#endif
const int NOPT=512*WIDTH;
struct alignas(64) Pool {
 U m[NOPT/64];
 void set(int i){m[i>>6]|=U(1)<<(i&63);}
 int count()const{int c=0;for(U v:m)c+=__builtin_popcountll(v);return c;}
};
struct Group{
 Pool used[L],all;
 int size;
 Choice a[NOPT];
 void clear(){size=0;all={};for(int i=2*n+1;i<=M-4*n;i++)used[i]={};}
 void add(int *r){
  auto &v=a[size];all.set(size);
  int idx=0;
  for(int j=4;j<=k;j++){
   v.x[j-4]=r[j];
   for(int h=0;h<j;h++){
    int d=abs(r[h]-r[j]);
    v.ds[idx++]=d; used[d].set(size);
   }
  }
  ++size;
 }
};
Group g[MAX];
long long hits[MAX],optionSum[MAX],popSum[MAX],visited[MAX],done[MAX];
int dcount;
bool join(int level, unsigned mask, const Pool *q){
 if(!mask)return true;
 visited[level]++;
 int p=0,m=NOPT+1;
 for(unsigned a=mask;a;a&=a-1){
  int j=__builtin_ctz(a),c=q[j].count();
  if(c<m)m=c,p=j;
 }
 if(!m)return false;
 auto &src=g[p];
 unsigned rem=mask^(1u<<p);
 Pool next[MAX];
 for(int t=0;t<NOPT/64;t++){
  for(U a=q[p].m[t];a;a&=a-1){
   const Choice &cc=src.a[64*t+__builtin_ctzll(a)];
   bool valid=true;
   for(unsigned j=rem;j;j&=j-1){
    int idx=__builtin_ctz(j);
    auto *ud=g[idx].used;
    unsigned hit=0;
    for(int z=0;z<WIDTH;z++){
     __m512i bank=_mm512_load_si512(q[idx].m+z*8);
     if(!_mm512_test_epi64_mask(bank,bank)){_mm512_store_si512(next[idx].m+z*8,bank);continue;}
     __m512i bad=_mm512_setzero_si512();
     for(int s=0;s<dcount;s++)bad=_mm512_or_si512(bad,_mm512_load_si512(ud[cc.ds[s]].m+z*8));
     __m512i ok=_mm512_andnot_si512(bad,bank);
     hit|=_mm512_test_epi64_mask(ok,ok);
     _mm512_store_si512(next[idx].m+z*8,ok);
    }
    if(!hit){valid=false;break;}
   }
   if(valid&&join(level+1,rem,next)){
    copy_n(cc.x,k-3,row[p]+4);
    return true;
   }
  }
 }
 return false;
}

int cutoff[100];
template<int T>
bool dfs(int i,int depth){
 if(i==n)return true;
 if(--steps<0)return false;
 ++nodes;++by[depth];
 if(depth>peak)peak=depth;
 int* r=row[i];
 // Enumerate increasing marks within each row.
 int lo=T==4?0:r[T-1]+1;
 int len=M-4*n+1;
 int pos[L], size=0;
 for(int j=lo;j<len;j+=64){
  U s=freeD.slice(j);
  for(int h=1;h<T;++h)s&=freeD.slice(j-r[h]);
  while(s){
   int x=j+__builtin_ctzll(s);s&=s-1;
   bool ok=true;
   for(int l=0;l<2;l++)if(x*2-r[l]==r[2]||x*2-r[l]==r[3])ok=false;
   for(int l=4;l<T;l++)if(x*2-r[l]==r[2]||x*2-r[l]==r[3])ok=false;
   if(ok)pos[size++]=x;
  }
 }
 int need=k+1-T;
 if(size<need)return false;
 int end=steps-cutoff[depth];
 int cnt=size-need+1;
 if(need>1&&i<ahead)cnt=min(cnt,max(1,2*size/need));
 while(cnt>0){
  int a=rnd(cnt);
  int x=pos[a];pos[a]=pos[--cnt];
  r[T]=x;
  for(int h=0;h<T;h++)freeD.flip(abs(x-r[h]));
  if(T==k){
   if(i<ahead){score(i);}else g[i].add(r);
  }else if constexpr(T<7){if(dfs<T+1>(i,depth+1))return true;}
  for(int h=0;h<T;h++)freeD.flip(abs(x-r[h]));
  if(steps<=end||steps<=0||(i<ahead?tries==0:g[i].size==NOPT))return false;
 }
 return false;
}
bool trial(){
 Bits start=freeD;
 ahead=max(0,n-mode%100);
 steps=lim*10;
 for(int i=0;i<ahead;i++){
  int p=i,least=10000;
  for(int j=i;j<n;j++){
   int c=count4(j)+int(rnd(5));
   if(c<least)p=j,least=c;
  }
  swap(row[p],row[i]);
  tries=mode/100;high=0;
  ++starts[i];total[i]+=least;
  if(least>45)sample(i);
  else dfs<4>(i,(k-3)*i);
  if(!high||steps<=0){freeD=start;return false;}
  for(int h=4;h<=k;h++){
   row[i][h]=bestx[h];
   for(int l=0;l<h;l++)freeD.flip(abs(row[i][l]-bestx[h]));
  }
 }
 for(int i=ahead;i<n;i++){starts[i]++;total[i]+=count4(i);}
 steps=lim;
 Pool q[MAX];
 for(int i=ahead;i<n;i++){
  g[i].clear();steps=lim;
  dfs<4>(i,i*(k-3));
  q[i]=g[i].all;
  hits[i]++;
  optionSum[i]+=g[i].size;
  if(!g[i].size){freeD=start;return false;}
 }
 dcount=k*(k+1)/2-6;
 if(join(0,(1u<<n)-(1u<<ahead),q))return true;
 freeD=start;return false;
}
void output(){
 for(int i=0;i<n;i++){
  sort(row[i],row[i]+k+1);
  for(int j=0;j<=k;j++)cout<<row[i][j]<<(j==k?'\n':' ');
 }
}
void statlog(){
 cerr<<n<<' '<<k<<' '<<M<<" restart "<<rep<<" nodes "<<nodes<<" time "<<double(clock())/CLOCKS_PER_SEC<<" peak "<<peak<<" tail";
 for(int i=n*(k-3)-10;i<n*(k-3);i++)cerr<<' '<<by[i];
 cerr<<" choices";for(int t=ahead;t<n;t++)cerr<<" "<<hits[t]<<"/"<<optionSum[t]/max(1LL,hits[t]);cerr<<" visits";for(int t=0;t<n-ahead;t++)cerr<<" "<<visited[t];cerr<<" counts";
 for(int i=0;i<n;i++)cerr<<' '<<starts[i]<<'/'<<total[i]/max(starts[i],1);
 cerr<<endl;
}
int main(int argc,char**argv){
 if(argc!=8)return 2;
 n=atoi(argv[1]);k=atoi(argv[2]);M=atoi(argv[3]);gen.seed(atoi(argv[4]));lim=atoi(argv[5]);caps=atoll(argv[6]);mode=atoi(argv[7]);
 if(n<4||n>15||k<5||k>7||M>=570||M<10*n||lim<=0)return 2;
 setup();
 for(int i=0;i<n*(k-3);i++)cutoff[i]=lim;
 int seed=atoi(argv[4]);
 for(rep=0;nodes<caps;rep++){
  if(rep%100000==0)init();
  static int save[MAX][10];
  if(rep%100000==0)copy_n(&row[0][0],MAX*10,&save[0][0]);
  copy_n(&save[0][0],MAX*10,&row[0][0]);
  gen.seed(seed*100000u+rep);
  for(int j=1;j<n;j++)swap(row[j],row[rnd(j+1)]);
  steps=lim;
  if(trial()){statlog();output();return 0;}
  if((rep+1)%1000==0||rep==99)statlog();
 }
 statlog(); return 1;
}
