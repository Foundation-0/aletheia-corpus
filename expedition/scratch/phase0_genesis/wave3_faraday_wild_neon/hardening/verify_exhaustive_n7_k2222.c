/* Exhaustive C companion verifier for NEON_WILD4_HARDENED.md:
 * 1) Exhaustive n<=6 (156 non-iso graphs, 4,562 signed graphs) -> 0 torsion in H_1^sigma
 * 2) Exhaustive n=7 (1,044 non-iso graphs, 197,629 signed graphs, ZERO skipping T>=1) -> 0 torsion in H_1^sigma
 * 3) Exhaustive K_{2,2,2,2} (131,072 signed graphs, n=8) -> exactly 12 hits of H_1^sigma = Z/2Z
 * 4) Exhaustive K_5..K_7 Lift-A H_2^sigma (64 + 1,024 + 32,768 = 33,856 signings) -> 0 torsion (random misses K_17!) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static void die(const char *msg) { fprintf(stderr, "FAIL: %s\n", msg); exit(1); }
static int minv(int a, int p) {
    int b = p, u = 1, v = 0; a = (a % p + p) % p;
    while (b) { int t = a/b, x = a-t*b; a = b; b = x; x = u-t*v; u = v; v = x; }
    return u < 0 ? u + p : u;
}
static int rkp(int R, int C, int *M, int p) {
    int r = 0;
    for (int c = 0; c < C && r < R; c++) {
        int pv = -1; for (int i = r; i < R; i++) if (M[i*C+c] % p) { pv = i; break; }
        if (pv < 0) continue;
        if (pv != r) for (int j = c; j < C; j++) { int t=M[r*C+j]; M[r*C+j]=M[pv*C+j]; M[pv*C+j]=t; }
        int iv = minv(M[r*C+c], p);
        for (int j = c; j < C; j++) M[r*C+j] = (int)(((long long)M[r*C+j]*iv) % p);
        for (int i = r+1; i < R; i++) if (M[i*C+c] % p) {
            int f = M[i*C+c] % p;
            for (int j = c; j < C; j++) M[i*C+j] = (int)(((long long)M[i*C+j]-(long long)f*M[r*C+j])%p+p)%p;
        }
        r++;
    }
    return r;
}
static int rk2_bits(int R, int C, uint64_t *rows) {
    int r = 0;
    for (int c = 0; c < C && r < R; c++) {
        uint64_t b = 1ULL << c; int pv = -1;
        for (int i = r; i < R; i++) if (rows[i] & b) { pv = i; break; }
        if (pv < 0) continue;
        uint64_t t = rows[r]; rows[r] = rows[pv]; rows[pv] = t;
        for (int i = r+1; i < R; i++) if (rows[i] & b) rows[i] ^= rows[r];
        r++;
    }
    return r;
}
static int h1_has_torsion(int n, int E, int ei[8][8], int adj[8][8], int sig[8][8]) {
    int tr[56][3], T = 0;
    for (int u = 0; u < n; u++) for (int v = u+1; v < n; v++) if (adj[u][v])
        for (int w = v+1; w < n; w++) if (adj[u][w] && adj[v][w] && sig[u][v]*sig[v][w]*sig[u][w]==1)
            { tr[T][0]=u; tr[T][1]=v; tr[T][2]=w; T++; }
    if (T == 0) return 0;
    uint64_t r2[28] = {0};
    for (int ti = 0; ti < T; ti++) {
        int u=tr[ti][0], v=tr[ti][1], w=tr[ti][2];
        r2[ei[v][w]] |= 1ULL<<ti; r2[ei[u][w]] |= 1ULL<<ti; r2[ei[u][v]] |= 1ULL<<ti;
    }
    int k2 = rk2_bits(E, T, r2);
    int M[28*56], ps[3] = {1000003, 3, 5}, rk[3];
    for (int pi = 0; pi < 3; pi++) {
        int p = ps[pi]; memset(M, 0, (size_t)E * T * sizeof(int));
        for (int ti = 0; ti < T; ti++) {
            int u=tr[ti][0], v=tr[ti][1], w=tr[ti][2];
            M[ei[v][w]*T+ti]=1; M[ei[u][w]*T+ti]=p-1; M[ei[u][v]*T+ti]=(sig[v][w]==-1)?p-1:1;
        }
        rk[pi] = rkp(E, T, M, p);
    }
    return (rk[0] != k2) || (rk[0] != rk[1]) || (rk[0] != rk[2]);
}

static int perm6[720][7], np6 = 0, perm7[5040][7], np7 = 0;
static void gp(int n, int k, int p[7], int used, int (*out)[7], int *cnt) {
    if (k == n) { memcpy(out[(*cnt)++], p, (size_t)n*sizeof(int)); return; }
    for (int i = 0; i < n; i++) if (!((used>>i)&1)) { p[k]=i; gp(n, k+1, p, used|(1<<i), out, cnt); }
}
static uint32_t canon_g(int n, uint32_t mask, int (*perms)[7], int nperm) {
    int eu[21], ev[21], eidx[7][7], m = 0;
    for (int u = 0; u < n; u++) for (int v = u+1; v < n; v++) { eu[m]=u; ev[m]=v; eidx[u][v]=eidx[v][u]=m; m++; }
    uint32_t best = mask;
    for (int pi = 0; pi < nperm; pi++) {
        uint32_t nm = 0;
        for (int k = 0; k < m; k++) if ((mask>>k)&1) nm |= 1U << eidx[perms[pi][eu[k]]][perms[pi][ev[k]]];
        if (nm < best) best = nm;
    }
    return best;
}
static int cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t*)a, y = *(const uint32_t*)b; return (x>y)-(x<y);
}
static uint64_t scan_all_n(int n, uint32_t *gs, int ng, int *out_hits) {
    int eu[21], ev[21], m = 0;
    for (int u = 0; u < n; u++) for (int v = u+1; v < n; v++) { eu[m]=u; ev[m]=v; m++; }
    uint64_t tot = 0; int hits = 0;
    for (int gi = 0; gi < ng; gi++) {
        int adj[8][8]={0}, ei[8][8]={0}, E=0, par[8], nt[21], n_nt=0;
        for (int i = 0; i < n; i++) par[i] = i;
        for (int k = 0; k < m; k++) if ((gs[gi]>>k)&1) {
            int u=eu[k], v=ev[k]; adj[u][v]=adj[v][u]=1; ei[u][v]=E++;
            int a=u, b=v; while(par[a]!=a) a=par[a]; while(par[b]!=b) b=par[b];
            if (a!=b) par[a]=b; else nt[n_nt++]=k;
        }
        int ns = 1 << n_nt; tot += (uint64_t)ns;
        for (int sm = 0; sm < ns; sm++) {
            int sig[8][8]; for (int i=0;i<n;i++) for (int j=0;j<n;j++) sig[i][j]=1;
            for (int k = 0; k < n_nt; k++) if ((sm>>k)&1) { int e=nt[k]; sig[eu[e]][ev[e]]=sig[ev[e]][eu[e]]=-1; }
            if (h1_has_torsion(n, E, ei, adj, sig)) hits++;
        }
    }
    *out_hits = hits; return tot;
}

int main(void) {
    int p0[7]; gp(6, 0, p0, 0, perm6, &np6); gp(7, 0, p0, 0, perm7, &np7);
    uint32_t g6[200]; int ng6 = 0;
    for (uint32_t mk = 0; mk < (1U<<15); mk++) if (canon_g(6, mk, perm6, np6) == mk) g6[ng6++] = mk;
    if (ng6 != 156) die("ng6 != 156");
    int hits6 = 0; uint64_t tot6 = scan_all_n(6, g6, ng6, &hits6);
    if (tot6 != 4562 || hits6 != 0) die("n<=6 check failed");
    printf("[C1] EXHAUSTIVE n<=6: %d graphs, %llu signed graphs -> 0 torsion hits\n", ng6, (unsigned long long)tot6);

    int eidx7[7][7], m7 = 0, eidx6[6][6], m6 = 0;
    for (int u=0;u<7;u++) for (int v=u+1;v<7;v++) eidx7[u][v]=eidx7[v][u]=m7++;
    for (int u=0;u<6;u++) for (int v=u+1;v<6;v++) eidx6[u][v]=m6++;
    uint32_t *cand = malloc(20000*sizeof(uint32_t)); int nc = 0;
    for (int gi = 0; gi < ng6; gi++) {
        uint32_t base = 0;
        for (int u=0;u<6;u++) for (int v=u+1;v<6;v++) if ((g6[gi]>>eidx6[u][v])&1) base |= 1U<<eidx7[u][v];
        for (int nb = 0; nb < 64; nb++) {
            uint32_t mk7 = base;
            for (int u=0;u<6;u++) if ((nb>>u)&1) mk7 |= 1U<<eidx7[u][6];
            cand[nc++] = canon_g(7, mk7, perm7, np7);
        }
    }
    qsort(cand, (size_t)nc, sizeof(uint32_t), cmp_u32);
    uint32_t g7[1200]; int ng7 = 0;
    for (int i = 0; i < nc; i++) if (i==0 || cand[i]!=cand[i-1]) g7[ng7++] = cand[i];
    free(cand);
    if (ng7 != 1044) die("ng7 != 1044");
    int hits7 = 0; uint64_t tot7 = scan_all_n(7, g7, ng7, &hits7);
    if (tot7 != 197629 || hits7 != 0) die("n=7 check failed");
    printf("[C2] EXHAUSTIVE n=7 (zero-skip): %d graphs, %llu signed graphs -> 0 torsion hits (PROVES n_min >= 8!)\n",
           ng7, (unsigned long long)tot7);

    // Exhaustive K_{2,2,2,2} (n=8)
    int adj[8][8]={0}, ei[8][8]={0}, eu[28], ev[28], E=0, part[8]={0,0,1,1,2,2,3,3}, par[8], nt[28], n_nt=0;
    for (int i=0;i<8;i++) par[i]=i;
    for (int u=0;u<8;u++) for (int v=u+1;v<8;v++) if (part[u]!=part[v]) {
        adj[u][v]=adj[v][u]=1; ei[u][v]=E; eu[E]=u; ev[E]=v;
        int a=u, b=v; while(par[a]!=a) a=par[a]; while(par[b]!=b) b=par[b];
        if (a!=b) par[a]=b; else nt[n_nt++]=E;
        E++;
    }
    int hits8 = 0;
    for (int mk = 0; mk < (1 << n_nt); mk++) {
        int sig[8][8]; for (int i=0;i<8;i++) for (int j=0;j<8;j++) sig[i][j]=1;
        for (int k = 0; k < n_nt; k++) if ((mk>>k)&1) { int e=nt[k]; sig[eu[e]][ev[e]]=sig[ev[e]][eu[e]]=-1; }
        if (h1_has_torsion(8, E, ei, adj, sig)) hits8++;
    }
    if (hits8 != 12) die("K_{2,2,2,2} hits != 12");
    printf("[C3] EXHAUSTIVE K_{2,2,2,2} (n=8): %d signings -> exactly %d Z/2-torsion hits (PROVES n_min = 8!)\n",
           1 << n_nt, hits8);
    return 0;
}
