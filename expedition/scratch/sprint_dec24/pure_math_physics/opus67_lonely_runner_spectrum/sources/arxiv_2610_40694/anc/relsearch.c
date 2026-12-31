// relsearch.c -- all sets of k distinct positive integers at most B without odd signed relations and with ML <= P/Q. Exact.
// usage: relsearch k B P Q [dis]      (k <= 8, k*B <= 4000; with dis = 1 the sets are dissociated: no signed relation at all)
// The set is built in increasing order. Two bit arrays hold the signed sums of an even and of an odd number of the
// chosen elements. A new element x is skipped if it is a signed sum of an even number of earlier elements, which is
// exactly when an odd signed relation appears (with dis = 1 also if it is a signed sum of an odd number of them).
// A complete set is rejected as soon as one of the 630 times a/c, c <= 64, gcd(a,c) = 1, 0 < a <= c/2, has
// ||v a/c|| > P/Q for every element v. The remaining sets are decided by the corner lemma: the maximum of
// min_v ||vt|| is attained at some t = m/(u+w) with u, w in the set.
// Output: one line "SET v_1 ... v_k ML p/q gcd g" for every set with ML <= P/Q. Summary on stderr.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; typedef long long i64;
#define MAXK 8
#define NT 630
#define TW 10
#define SW 126                          /* 2*4000+1 bits */
static int K,B,DIS,S,W; static i64 P,Q;
static u64 (*A)[TW];                    /* A[x]: the times at which ||x a/c|| > P/Q */
static u64 ev[MAXK+1][SW], od[MAXK+1][SW], msk[MAXK+1][TW];
static int v[MAXK]; static i64 nodes=0,leaves=0,passed=0,found=0,nprim=0,minp=0,minq=0,nmin=0;
static int gcdi(int a,int b){ while(b){ int t=a%b; a=b; b=t; } return a; }
static int bit(const u64*s,int i){ return (s[i>>6]>>(i&63))&1; }
static void or_shift(u64*dst,const u64*src,int sh){ /* dst |= src << sh (sh may be negative), within W words */
    if(sh>=0){ int w=sh>>6,b=sh&63; for(int i=W-1;i>=w;i--){ u64 x=src[i-w]<<b; if(b&&i-w-1>=0) x|=src[i-w-1]>>(64-b); dst[i]|=x; } }
    else { int s2=-sh,w=s2>>6,b=s2&63; for(int i=0;i+w<W;i++){ u64 x=src[i+w]>>b; if(b&&i+w+1<W) x|=src[i+w+1]<<(64-b); dst[i]|=x; } } }
static void exact(void){ i64 bp=0,bq=1;
    for(int a=0;a<K;a++) for(int b=a;b<K;b++){ i64 q=v[a]+v[b];
        for(i64 m=1;2*m<=q;m++){ i64 d=q; for(int i=0;i<K;i++){ i64 r=((i64)v[i]*m)%q; if(q-r<r) r=q-r; if(r<d) d=r; }
            if(d*bq>bp*q){ bp=d; bq=q; if(bp*Q>P*bq) return; } } }
    int g=0; for(int i=0;i<K;i++) g=gcdi(g,v[i]); i64 gg=gcdi((int)bp,(int)bq); bp/=gg; bq/=gg;
    found++; if(g==1) nprim++;
    if(minq==0||bp*minq<minp*bq){ minp=bp; minq=bq; nmin=0; } if(bp*minq==minp*bq&&g==1) nmin++;
    printf("SET"); for(int i=0;i<K;i++) printf(" %d",v[i]); printf(" ML %lld/%lld gcd %d\n",bp,bq,g); }
static void rec(int lv,int start){
    const u64*e=ev[lv],*o=od[lv],*m=msk[lv];
    if(lv==K-1){ for(int x=start;x<=B;x++){ if(bit(e,x+S)) continue; if(DIS&&bit(o,x+S)) continue; leaves++;
            const u64*a=A[x]; int alive=0; for(int i=0;i<TW;i++) if(m[i]&a[i]){ alive=1; break; } if(alive) continue;
            passed++; v[lv]=x; exact(); }
        return; }
    for(int x=start;x<=B-(K-1-lv);x++){ if(bit(e,x+S)) continue; if(DIS&&bit(o,x+S)) continue; nodes++; v[lv]=x;
        memcpy(ev[lv+1],e,sizeof(u64)*W); memcpy(od[lv+1],o,sizeof(u64)*W);
        or_shift(ev[lv+1],o,x); or_shift(ev[lv+1],o,-x); or_shift(od[lv+1],e,x); or_shift(od[lv+1],e,-x);
        for(int i=0;i<TW;i++) msk[lv+1][i]=m[i]&A[x][i];
        rec(lv+1,x+1); } }
int main(int argc,char**argv){ if(argc<5){ fprintf(stderr,"usage: relsearch k B P Q [dis]\n"); return 1; }
    K=atoi(argv[1]); B=atoi(argv[2]); P=atoll(argv[3]); Q=atoll(argv[4]); DIS=argc>5?atoi(argv[5]):0;
    if(K<2||K>MAXK||K*B>4000||P<=0||2*P>=Q){ fprintf(stderr,"bad arguments\n"); return 1; }
    S=K*B; W=(2*S+1+63)/64; A=calloc(B+1,sizeof(*A)); int nt=0;
    for(int c=2;c<=64;c++) for(int a=1;2*a<=c;a++){ if(gcdi(a,c)!=1) continue;
        for(int x=1;x<=B;x++){ i64 r=((i64)x*a)%c; if(c-r<r) r=c-r; if(r*Q>P*c) A[x][nt>>6]|=1ULL<<(nt&63); } nt++; }
    if(nt!=NT){ fprintf(stderr,"time table %d\n",nt); return 1; }
    memset(ev[0],0,sizeof(ev[0])); memset(od[0],0,sizeof(od[0])); ev[0][S>>6]|=1ULL<<(S&63);
    for(int i=0;i<TW;i++) msk[0][i]=~0ULL; msk[0][TW-1]=(1ULL<<(NT-64*(TW-1)))-1;
    rec(0,1);
    fprintf(stderr,"k=%d B=%d level %lld/%lld%s: inner nodes %lld, complete sets %lld, pass the time table %lld, with ML <= level %lld (primitive %lld), least ML %lld/%lld attained by %lld primitive sets\n",
        K,B,P,Q,DIS?" dissociated":"",nodes,leaves,passed,found,nprim,minp,minq,nmin); return 0; }
