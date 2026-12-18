/* Simulated annealing in the ruler model: state beta_p mod p^K_p for all primes p<t.
   Objective F = #distinct capped valuation vectors over x=1..t (== f(n,t) for the CRT n).
   Labels are tracked exactly as 64-bit hashes (collision risk negligible; witnesses are
   re-verified exactly by independent integer code in ../verify). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#define MAXT 20000
int t,np,*pr,*K; long *pk,*beta;
uint64_t *H; uint64_t *rnd; /* rnd[i*8+v] */
static uint64_t sm(uint64_t x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
static uint64_t rs=88172645463325252ULL; static uint64_t xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static int vcap(long m,int p,int k){int v=0;while(v<k&&m%p==0){m/=p;v++;}return v;}
/* hash table for counting distinct */
#define HS (1<<16)
uint64_t *tab; int *cnt; int tabsz;
int F; int occ;
static void tab_clear(){occ=0;memset(tab,0,sizeof(uint64_t)*tabsz);memset(cnt,0,sizeof(int)*tabsz);}
static int tab_add(uint64_t h,int d){ /* returns change in distinct count */
  uint64_t key=h|1; size_t i=(size_t)(key*0x9E3779B97F4A7C15ULL>>40)&(tabsz-1);
  while(tab[i] && tab[i]!=key) i=(i+1)&(tabsz-1);
  if(!tab[i]){ tab[i]=key; occ++; }
  int before=cnt[i]; cnt[i]+=d; 
  return (before==0&&cnt[i]>0)?1:((before>0&&cnt[i]==0)?-1:0);
}
/* apply change of prime i from beta b0 to b1: update H and F */
static void apply(int i,long b0,long b1){
  int p=pr[i],k=K[i];
  /* positions affected: x with x+b0 = 0 mod p or x+b1 = 0 mod p */
  for(int pass=0;pass<2;pass++){
    long b=pass?b1:b0;
    long x0=((-b)%p+p)%p; if(x0==0)x0=p;
    for(long x=x0;x<=t;x+=p){
      int vo=vcap(x+b0,p,k), vn=vcap(x+b1,p,k);
      if(pass==1 && (x+b0)%p==0) continue; /* already handled */
      if(vo==vn) continue;
      F+=tab_add(H[x],-1);
      H[x]^=rnd[i*8+vo]^rnd[i*8+vn];
      F+=tab_add(H[x],+1);
    }
  }
}
int main(int argc,char**argv){
  t=atoi(argv[1]); long iters=atol(argv[2]); double T0=atof(argv[3]); rs^=atol(argv[4])*7919+1;
  int mode=argc>5?atoi(argv[5]):0; /* 0 random init, 1 init beta=n0 (common shift) given argv[6] */
  pr=malloc(sizeof(int)*t);K=malloc(sizeof(int)*t);pk=malloc(sizeof(long)*t);beta=malloc(sizeof(long)*t);
  np=0; for(int p=2;p<t;p++){int ok=1;for(int d=2;d*d<=p;d++)if(p%d==0){ok=0;break;} if(ok){pr[np]=p;int k=0;long q=1;while(q<=t){q*=p;k++;}K[np]=k;pk[np]=q;np++;}}
  rnd=malloc(sizeof(uint64_t)*np*8); for(int i=0;i<np*8;i++) rnd[i]=sm(i*1315423911ULL+12345);
  tabsz=1; while(tabsz<4*t) tabsz<<=1; tab=malloc(sizeof(uint64_t)*tabsz); cnt=malloc(sizeof(int)*tabsz);
  H=calloc(t+1,sizeof(uint64_t));
  long n0=argc>6?atol(argv[6]):0;
  for(int i=0;i<np;i++) beta[i]= mode==1 ? (n0%pk[i]) : (long)(xr()%pk[i]);
  for(int x=1;x<=t;x++){H[x]=0; for(int i=0;i<np;i++){int v=vcap(x+beta[i],pr[i],K[i]); H[x]^=rnd[i*8+v];}}
  tab_clear(); F=0; for(int x=1;x<=t;x++) F+=tab_add(H[x],1);
  int bestF=F; long *bestb=malloc(sizeof(long)*np); memcpy(bestb,beta,sizeof(long)*np);
  fprintf(stderr,"init F=%d\n",F);
  for(long it=0;it<iters;it++){
    double T=T0*(1.0-(double)it/iters)+1e-9;
    int i; 
    /* bias toward small primes */
    if(xr()%2) i=xr()%np; else { i=xr()%(np<20?np:20); }
    long b0=beta[i], b1;
    if(xr()%3==0) b1=(long)(xr()%pk[i]); else { /* shift so that hit class moves to another existing position pattern */
      b1=(b0+ (long)(xr()%pk[i]))%pk[i]; }
    if(occ>tabsz/2){ tab_clear(); F=0; for(int x=1;x<=t;x++) F+=tab_add(H[x],1);} 
    int Fold=F; apply(i,b0,b1); beta[i]=b1;
    int d=F-Fold;
    if(d<=0 || exp(-d/T) > (double)(xr()%1000000)/1e6){ if(F<bestF){bestF=F;memcpy(bestb,beta,sizeof(long)*np);} }
    else { apply(i,b1,b0); beta[i]=b0; }
  }
  printf("t=%d bestF=%d ratio=%.4f\n",t,bestF,(double)bestF/t);
  FILE*fo=fopen(argc>7?argv[7]:"/dev/null","w"); fprintf(fo,"%d\n",t); for(int i=0;i<np;i++) fprintf(fo,"%d %ld %ld\n",pr[i],bestb[i],pk[i]); fclose(fo);
  return 0;
}
