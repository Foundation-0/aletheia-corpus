// brutelevel.c -- brute.c with an adjustable level: all v_1 < ... < v_n <= M with ML(v) < LA/LB (default 1/n).  Exact.
// A tuple is discarded as soon as some time a/q of a fixed table has ||v_i a/q|| >= 1/n for all i (integer test);
// the tuples that survive the table are decided by the corner lemma (ML is attained at some m/(v_i+v_j)).
// usage: brutelevel n M [part nparts [LA LB]]   (splits on v_1 + v_2 modulo nparts)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; typedef long long i64;
#define W 4
static int N,M; static i64 LA=1,LB=1; static u64 (*bad)[W]; static u64 ALL[W]; static int ntimes=0;
static i64 gcdll(i64 a,i64 b){ while(b){ i64 t=a%b;a=b;b=t; } return a; }
static int near_tight(const int*v){ for(int a=0;a<N;a++) for(int b=a;b<N;b++){ int q=v[a]+v[b]; for(int m=1;m<q;m++){ int ok=1; for(int i=0;i<N&&ok;i++){ i64 r=((i64)v[i]*m)%q; if(q-r<r) r=q-r; if(r*LB<LA*q) ok=0; } if(ok) return 0; } } return 1; }
static void mlval(const int*v,i64*pn,i64*pd){ i64 bn=0,bd=1; for(int a=0;a<N;a++) for(int b=a;b<N;b++){ int q=v[a]+v[b]; for(int m=1;m<q;m++){ i64 mn=q; for(int i=0;i<N;i++){ i64 r=((i64)v[i]*m)%q; if(q-r<r) r=q-r; if(r<mn) mn=r; } if(mn*bd>bn*q){ bn=mn; bd=q; } } } i64 g=gcdll(bn,bd); *pn=bn/g; *pd=bd/g; }
static i64 cnt_all=0,cnt_surv=0,cnt_nt=0;
static int v[8]; static u64 acc[8][W];
static void rec(int lv,int start,int part,int nparts){
  if(lv==N-1){ u64 a0=acc[lv-1][0],a1=acc[lv-1][1],a2=acc[lv-1][2],a3=acc[lv-1][3]; for(int x=start;x<=M;x++){ cnt_all++; const u64*b=bad[x]; if((a0|b[0])!=ALL[0]) continue; if((a1|b[1])!=ALL[1]||(a2|b[2])!=ALL[2]||(a3|b[3])!=ALL[3]) continue; cnt_surv++; v[lv]=x; if(near_tight(v)){ i64 g=0; for(int i=0;i<N;i++) g=gcdll(g,v[i]); if(g!=1) continue; cnt_nt++; i64 pn,pd; mlval(v,&pn,&pd); printf("NT"); for(int i=0;i<N;i++) printf(" %d",v[i]); printf(" ML %lld/%lld\n",pn,pd); } } return; }
  for(int x=start;x<=M-(N-1-lv);x++){ v[lv]=x; if(lv==1 && nparts>1 && ((v[0]+v[1])%nparts)!=part) continue; for(int w=0;w<W;w++) acc[lv][w]=(lv?acc[lv-1][w]:0)|bad[x][w]; rec(lv+1,x+1,part,nparts); } }
int main(int argc,char**argv){ N=atoi(argv[1]); M=atoi(argv[2]); int part=argc>3?atoi(argv[3]):0, nparts=argc>4?atoi(argv[4]):1; LA=1; LB=N; if(argc>6){ LA=atoll(argv[5]); LB=atoll(argv[6]); }
  bad=calloc(M+1,sizeof(*bad)); // time table: a/q, gcd(a,q)=1, 1<=a<=q/2, q=2..  until 64*W times
  for(int q=2;ntimes<64*W;q++) for(int a=1;2*a<=q&&ntimes<64*W;a++){ if(gcdll(a,q)!=1) continue; for(int u=1;u<=M;u++){ i64 r=((i64)u*a)%q; if(q-r<r) r=q-r; if(r*LB<LA*q) bad[u][ntimes/64]|=1ULL<<(ntimes%64); } ntimes++; }
  for(int w=0;w<W;w++) ALL[w]=~0ULL;
  rec(0,1,part,nparts);
  fprintf(stderr,"n=%d M=%d part %d/%d: tuples %lld, survive table %lld, near-tight primitive %lld\n",N,M,part,nparts,cnt_all,cnt_surv,cnt_nt); return 0; }
