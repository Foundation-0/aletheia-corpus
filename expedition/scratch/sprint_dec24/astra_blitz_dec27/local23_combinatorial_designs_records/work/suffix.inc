struct Choice {
 int x[4],ds[22];
};
const int NOPT=512;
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
    __m512i bad=_mm512_setzero_si512();
    for(int s=0;s<dcount;s++)bad=_mm512_or_si512(bad,_mm512_load_si512(ud[cc.ds[s]].m));
    __m512i z=_mm512_andnot_si512(bad,_mm512_load_si512(q[idx].m));
    if(!_mm512_test_epi64_mask(z,z)){valid=false;break;}
    _mm512_store_si512(next[idx].m,z);
   }
   if(valid&&join(level+1,rem,next)){
    copy_n(cc.x,k-3,row[p]+4);
    return true;
   }
  }
 }
 return false;
}
