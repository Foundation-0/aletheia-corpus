/* census n H : all sets of n distinct positive integers at most H (H <= 256) with ML < 1/n.
   A set has ML < 1/n iff it meets every constraint C_t = {a <= H : ||a t|| < 1/n}, t = k/d reduced,
   1 <= d <= 2H, 0 < t <= 1/2 (corner lemma: a maximum below 1/2 occurs at m/(u+w), a maximum 1/2 at a
   half-integer multiple of 1/u). Depth-first search that branches on an unmet constraint and excludes
   the earlier choices of the same branch, so every set is found exactly once.
   Usage: census n H [lo hi [rev]]. The optional arguments restrict the root of the search to the branches
   lo..hi-1 of the root constraint (in reverse order if rev=1); the root branches partition the sets, so runs
   over complementary ranges can be combined. Progress lines for the root branches go to stderr.
   Output: one line per set: speeds, ML p/q, primitive flag, Schur flag (a+b=c, distinct), family flag.
   Summary on stderr. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned long long u64;
typedef struct { u64 w[4]; int sz; } bs;
static int n,H; static bs *C; static int nc=0, ncap=0;
static long long nsol=0,nprim=0,nfam=0,nnoschur=0,nbad=0,offmax=0,nodes=0;
static int rootlo=0,roothi=1<<30,rootrev=0;
#include <time.h>
static int gcdi(int a,int b){ while(b){ int t=a%b; a=b; b=t; } return a; }
static int pc(const bs*x){ return __builtin_popcountll(x->w[0])+__builtin_popcountll(x->w[1])+__builtin_popcountll(x->w[2])+__builtin_popcountll(x->w[3]); }
static void setb(bs*x,int a){ x->w[(a-1)>>6]|=1ULL<<((a-1)&63); }
static int subset(const bs*a,const bs*b){ for(int i=0;i<4;i++) if(a->w[i]&~b->w[i]) return 0; return 1; }
static int cmpsz(const void*a,const void*b){ return ((const bs*)a)->sz-((const bs*)b)->sz; }
static void exactml(const int*v,int k,long long*P,long long*Q){ long long bp=0,bq=1;
    for(int i=0;i<k;i++) for(int j=i;j<k;j++){ long long s=v[i]+v[j];
        for(long long m=1;2*m<=s;m++){ long long d=s; for(int l=0;l<k;l++){ long long x=(v[l]*m)%s; long long dd=x<s-x?x:s-x; if(dd<d) d=dd; }
            if(d*bq>bp*s){ bp=d; bq=s; } } }
    long long g=gcdi((int)bp,(int)bq); if(g<1) g=1; *P=bp/g; *Q=bq/g; }
static int family(const int*v){ /* v sorted increasing, primitive */
    if(n==7){ for(int i=0;i<6;i++) if(v[i]!=i+1) return 0; return v[6]%7==0; }
    if(n==8){ static const int U[3][7]={{1,2,3,4,5,6,7},{1,2,3,4,5,7,12},{1,4,5,6,7,11,13}};
        for(int u=0;u<3;u++){ /* v = U_u plus one multiple of 8 */
            int ok=0; for(int skip=0;skip<8 && !ok;skip++){ if(v[skip]%8) continue; int r[7],k=0; for(int i=0;i<8;i++) if(i!=skip) r[k++]=v[i];
                int same=1; for(int i=0;i<7;i++) if(r[i]!=U[u][i]) same=0; if(same) ok=1; }
            if(ok) return u+1; }
        return 0; }
    return 0; }
static void report(const bs*ch){
    int v[16],k=0; for(int a=1;a<=H;a++) if(ch->w[(a-1)>>6]>>((a-1)&63)&1ULL) v[k++]=a;
    nsol++; int g=0; for(int i=0;i<k;i++) g=gcdi(g,v[i]);
    if(g!=1){ return; }
    nprim++; long long P,Q; exactml(v,k,&P,&Q);
    int schur=0; for(int i=0;i<k;i++) for(int j=i+1;j<k;j++){ int s=v[i]+v[j]; for(int l=j+1;l<k;l++) if(v[l]==s) schur=1; }
    int fam=family(v); if(fam) nfam++; else if(v[k-1]>offmax) offmax=v[k-1];
    if(!schur) nnoschur++; if(Q-(long long)n*P!=1) nbad++;
    for(int i=0;i<k;i++) printf("%d ",v[i]); printf(" ML %lld/%lld schur %d fam %d\n",P,Q,schur,fam);
}
static void dfs(bs*ch,bs*ex,int cnt){
    nodes++;
    if(cnt==n-1){ /* last element must lie in every unmet constraint */
        bs inter; for(int i=0;i<4;i++) inter.w[i]=~ex->w[i]&~ch->w[i];
        for(int c=0;c<nc;c++){ const bs*x=&C[c]; if((x->w[0]&ch->w[0])|(x->w[1]&ch->w[1])|(x->w[2]&ch->w[2])|(x->w[3]&ch->w[3])) continue;
            for(int i=0;i<4;i++) inter.w[i]&=x->w[i];
            if(!(inter.w[0]|inter.w[1]|inter.w[2]|inter.w[3])) return; }
        for(int a=1;a<=H;a++) if(inter.w[(a-1)>>6]>>((a-1)&63)&1ULL){ bs c2=*ch; setb(&c2,a); report(&c2); }
        return; }
    int best=-1,bestsz=1<<30,seen=0;
    for(int c=0;c<nc;c++){ const bs*x=&C[c]; if((x->w[0]&ch->w[0])|(x->w[1]&ch->w[1])|(x->w[2]&ch->w[2])|(x->w[3]&ch->w[3])) continue;
        bs av; for(int i=0;i<4;i++) av.w[i]=x->w[i]&~ex->w[i]; int s=pc(&av); if(s==0) return;
        if(s<bestsz){ bestsz=s; best=c; } if(++seen>=48) break; }
    if(best<0){ /* every constraint met with fewer than n elements: the set and all supersets are near-tight; cannot happen for ML<1/n with < n speeds by LRC, but handle */
        fprintf(stderr,"warning: all constraints met with %d elements\n",cnt); return; }
    bs av; for(int i=0;i<4;i++) av.w[i]=C[best].w[i]&~ex->w[i];
    if(cnt==0){ int A[256],m=0; for(int a=1;a<=H;a++) if(av.w[(a-1)>>6]>>((a-1)&63)&1ULL) A[m++]=a;
        int lo=rootlo<0?0:rootlo, hi=roothi>m?m:roothi;
        fprintf(stderr,"root constraint size %d, branches %d..%d %s\n",m,lo,hi-1,rootrev?"reverse":"forward");
        for(int r=0;r<hi-lo;r++){ int i=rootrev?hi-1-r:lo+r; bs ex2=*ex; for(int j=0;j<i;j++) setb(&ex2,A[j]);
            bs c2=*ch; setb(&c2,A[i]); long long n0=nodes; dfs(&c2,&ex2,1);
            fprintf(stderr,"branch %d (a=%d) done: nodes %lld, primitive so far %lld, time %ld\n",i,A[i],nodes-n0,nprim,(long)time(NULL)); fflush(stderr); }
        return; }
    bs ex2=*ex;
    for(int a=1;a<=H;a++) if(av.w[(a-1)>>6]>>((a-1)&63)&1ULL){ bs c2=*ch; setb(&c2,a); dfs(&c2,&ex2,cnt+1); setb(&ex2,a); }
}
int main(int argc,char**argv){
    n=atoi(argv[1]); H=atoi(argv[2]); if(argc>4){ rootlo=atoi(argv[3]); roothi=atoi(argv[4]); } if(argc>5) rootrev=atoi(argv[5]); setvbuf(stdout,NULL,_IOLBF,0); if(H>256||H<n){ fprintf(stderr,"H must be in [n,256]\n"); return 1; }
    for(int d=2;d<=2*H;d++) for(int k=1;2*k<=d;k++){ if(gcdi(k,d)!=1) continue;
        bs x; memset(&x,0,sizeof x); for(int a=1;a<=H;a++){ int r=(int)(((long long)a*k)%d); int dist=r<d-r?r:d-r; if(n*dist<d) setb(&x,a); }
        x.sz=pc(&x); if(nc==ncap){ ncap=ncap?2*ncap:1024; C=realloc(C,ncap*sizeof(bs)); } C[nc++]=x; }
    int raw=nc; qsort(C,nc,sizeof(bs),cmpsz);
    /* remove duplicates and supersets */
    char*kill=calloc(nc,1);
    for(int i=0;i<nc;i++){ if(kill[i]) continue; for(int j=i+1;j<nc;j++){ if(kill[j]) continue; if(subset(&C[i],&C[j])) kill[j]=1; } }
    int m=0; for(int i=0;i<nc;i++) if(!kill[i]) C[m++]=C[i]; nc=m; free(kill);
    fprintf(stderr,"n=%d H=%d constraints %d (raw %d)\n",n,H,nc,raw);
    bs ch,ex; memset(&ch,0,sizeof ch); memset(&ex,0,sizeof ex); dfs(&ch,&ex,0);
    fprintf(stderr,"n=%d H=%d: near-tight sets %lld, primitive %lld, in product families %lld, without Schur triple %lld, q-np!=1 %lld, largest off-family max %lld, nodes %lld\n",
        n,H,nsol,nprim,nfam,nnoschur,nbad,offmax,nodes);
}
