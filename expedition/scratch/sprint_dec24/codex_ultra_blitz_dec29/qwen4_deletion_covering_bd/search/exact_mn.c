/* Exact search for M(n): minimum period p of a cyclic binary word covering
 * {0,1}^{n-1} by single deletion.  Windows have length n.
 *
 * Method: precompute D[x] = bitmask of (n-1)-bit targets obtained by deleting
 * one position from the n-bit word x.  A cyclic word w of period p covers iff
 * OR over its p cyclic length-n windows of D[window] == full target mask.
 *
 * DFS over w with w[0]=0 fixed (rotation symmetry; any covering word for n>=3
 * contains a 0).  Incremental coverage of non-wrap windows + count prune +
 * near-leaf feasibility prune.  OpenMP parallelism over the first few bits.
 *
 * Build: gcc -O3 -march=native -fopenmp -o exact_mn exact_mn.c
 * Usage: ./exact_mn n pmin pmax [threads]
 * Prints, for each p in [pmin,pmax], whether a covering word exists and one
 * witness; stops ascending search at the first success when pmin==pmax mode
 * is not used.  Emits JSON-ish lines for the verifier.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <omp.h>

typedef unsigned __int128 u128;

static int n, T, N;          /* window len, #targets=2^(n-1), #words=2^n */
static u128 FULL;
static u128 *D;              /* D[x] deletion mask, x in [0,2^n) */
static int *sup;             /* sup[y*(n+1)+j] = j-th supersequence x of y */
static int nsup;             /* n+1 */

static inline int pc128(u128 v){
    return __builtin_popcountll((uint64_t)v) + __builtin_popcountll((uint64_t)(v>>64));
}

static void precompute(void){
    N = 1<<n; T = 1<<(n-1); nsup = n+1;
    FULL = (T==128) ? ~(u128)0 : (((u128)1<<T)-1);
    D = calloc(N, sizeof(u128));
    sup = malloc((size_t)T*nsup*sizeof(int));
    for(int x=0;x<N;x++){
        u128 m=0;
        for(int d=0;d<n;d++){
            /* delete position d (0-indexed, MSB-first) from n-bit x */
            int y=0;
            for(int i=0;i<n;i++){
                if(i==d) continue;
                int bit=(x>>(n-1-i))&1;
                y=(y<<1)|bit;
            }
            m |= ((u128)1<<y);
        }
        D[x]=m;
    }
    for(int y=0;y<T;y++){
        int c=0;
        for(int x=0;x<N;x++){
            if(D[x] & ((u128)1<<y)){ sup[y*nsup+c]=x; c++; }
        }
        /* c should equal n+1 (Levenshtein); pad with -1 if fewer distinct */
        for(;c<nsup;c++) sup[y*nsup+c]=-1;
    }
}

static int p;                /* current period */
static unsigned char *w;     /* word bits, per-thread via firstprivate */
static volatile int found;   /* global success flag */
static unsigned char *best;  /* witness */

/* feasibility: can every uncovered target still be covered by a future window
 * consistent with assigned bits w[0..i]?  Future windows start at a in
 * [i-n+2, p-1] (non-wrap) plus wrap windows a in [p-n+1,p-1].  We simply test
 * all start positions a that are not yet fully determined. */
static int feasible(int i, u128 C, const unsigned char *ww){
    u128 U = FULL & ~C;
    if(U==0) return 1;
    /* candidate window start positions still able to change: a >= i-n+2 */
    int amin = i-n+2; if(amin<0) amin=0;
    for(int y=0;y<T;y++){
        if(!(U & ((u128)1<<y))) continue;
        int ok=0;
        for(int j=0;j<nsup && !ok;j++){
            int x=sup[y*nsup+j];
            if(x<0) continue;
            /* try each future start a */
            for(int a=amin;a<p && !ok;a++){
                /* window a covers positions a..a+n-1 mod p; check consistency
                 * with assigned bits ww[0..i] */
                int good=1;
                for(int t=0;t<n;t++){
                    int pos=(a+t)%p;
                    if(pos<=i){
                        int bit=(x>>(n-1-t))&1;
                        if(ww[pos]!=bit){ good=0; break; }
                    }
                }
                if(good) ok=1;
            }
        }
        if(!ok) return 0;
    }
    return 1;
}

static void dfs(int i, u128 C, u128 win, unsigned char *ww){
    if(found) return;
    if(i==p){
        /* add wrap windows a = p-n+1 .. p-1 */
        u128 CC=C;
        int a0=p-n+1; if(a0<0) a0=0;
        for(int a=a0;a<p;a++){
            int x=0;
            for(int t=0;t<n;t++){ int pos=(a+t)%p; x=(x<<1)|ww[pos]; }
            CC |= D[x];
            if(CC==FULL) break;
        }
        if(CC==FULL){
            #pragma omp critical
            { if(!found){ found=1; memcpy(best,ww,p); } }
        }
        return;
    }
    /* count prune: about to assign position i; future windows =
     * non-wrap a in [i-n+1, p-n] (count p-i) + (n-1) wrap windows */
    int rem = (p-i)+(n-1);
    int unc = T - pc128(C);
    if(unc > n*rem) return;
    /* near-leaf feasibility prune */
    if(rem <= n+2 && unc>0){
        if(!feasible(i-1, C, ww)) return;
    }
    for(int b=0;b<2;b++){
        ww[i]=b;
        u128 nC=C; u128 nwin=((win<<1)|b)&(((u128)1<<n)-1);
        if(i>=n-1){
            nC |= D[(uint64_t)nwin];
            if(nC==FULL){
                /* all non-wrap covered already; wrap can only help -> but we
                 * still must place remaining bits; they can be anything as long
                 * as wrap windows don't matter.  Actually coverage already full
                 * regardless of remaining bits, so fill zeros and succeed. */
                for(int k=i+1;k<p;k++) ww[k]=0;
                #pragma omp critical
                { if(!found){ found=1; memcpy(best,ww,p); } }
                return;
            }
        }
        dfs(i+1,nC,nwin,ww);
        if(found) return;
    }
}

int main(int argc,char**argv){
    if(argc<4){ fprintf(stderr,"usage: %s n pmin pmax [threads]\n",argv[0]); return 2; }
    n=atoi(argv[1]); int pmin=atoi(argv[2]), pmax=atoi(argv[3]);
    int threads = argc>4?atoi(argv[4]):omp_get_max_threads();
    omp_set_num_threads(threads);
    if(n<2||n>8){ fprintf(stderr,"n must be 2..8\n"); return 2; }
    precompute();
    best=malloc(64);
    for(p=pmin;p<=pmax;p++){
        found=0;
        w=malloc(p);
        /* parallel split over first SPLIT free bits after w[0]=0 */
        int SPLIT = p-1 < 6 ? p-1 : 6;
        int base = 1<<SPLIT;
        #pragma omp parallel for schedule(dynamic)
        for(int seg=0;seg<base;seg++){
            if(found) continue;
            unsigned char *ww=malloc(p);
            ww[0]=0;
            for(int j=0;j<SPLIT;j++) ww[1+j]=(seg>>(SPLIT-1-j))&1;
            u128 C=0, win=0;
            /* replay assigned prefix to build C,win */
            int i=0;
            for(;i<=SPLIT;i++){
                int b=ww[i];
                win=((win<<1)|b)&(((u128)1<<n)-1);
                if(i>=n-1) C|=D[(uint64_t)win];
            }
            dfs(i,C,win,ww);
            free(ww);
        }
        if(found){
            printf("n=%d p=%d COVER word=",n,p);
            for(int i=0;i<p;i++) putchar('0'+best[i]);
            printf(" ratio=%d*%d/%d\n",n,p,1<<n);
            fflush(stdout);
            free(w);
            break; /* first success ascending => M(n)=p */
        } else {
            printf("n=%d p=%d none\n",n,p); fflush(stdout);
            free(w);
        }
    }
    return 0;
}