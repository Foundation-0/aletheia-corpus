/*
 * qdist.c -- exact CSS distance engine + exhaustive 2BGA (two-block group algebra) search.
 *
 *   qdist code FILE MAXW [BUDGET]
 *       FILE: "n mx mz" then mx rows "w q1..qw" (H_X) then mz rows (H_Z).
 *       Prints k, orthogonality, exact d_X, d_Z by iterative deepening (exhaustive
 *       min-element cluster enumeration, see qdist_core.h), with witness logicals.
 *
 *   qdist bga GROUPFILE KMIN MAXW BUDGET OUT [WA WB]
 *       GROUPFILE: "m" then m lines of m ints (Cayley table, identity = 0).
 *       Enumerates all a = {e,a1,a2}, b = {e,b1,b2} (or weights WA,WB) up to the
 *       isomorphism a -> s a t, b -> s' b t' (canonical forms), builds
 *       H_X = [L_a | R_b], H_Z = [R_b^T | L_a^T]  (always CSS: left/right mult commute),
 *       computes k exactly and, for k >= KMIN, the exact min(d_X,d_Z) by iterative
 *       deepening up to MAXW with a node budget per level (budget-limited levels are
 *       reported as lower bounds only).
 */
#include "qdist_core.h"
#include <time.h>

static void die(const char *m) { fprintf(stderr, "%s\n", m); exit(2); }

static void read_sp(FILE *f, SpMat *H, int n, int m) {
    H->nq = n; H->nc = m;
    for (int c = 0; c < m; c++) {
        int w;
        if (fscanf(f, "%d", &w) != 1) die("bad row");
        if (w > MAXDEG) die("row too heavy");
        H->rdeg[c] = w;
        for (int u = 0; u < w; u++) if (fscanf(f, "%d", &H->rq[c][u]) != 1) die("bad idx");
    }
    sp_build_cols(H);
}

static void to_bits(const SpMat *H, int c, uint64_t *v) {
    memset(v, 0, NW * 8);
    for (int u = 0; u < H->rdeg[c]; u++) { int q = H->rq[c][u]; v[q >> 6] ^= 1ULL << (q & 63); }
}

static int check_orth(const SpMat *HX, const SpMat *HZ) {
    uint64_t a[NW], b[NW];
    for (int i = 0; i < HX->nc; i++) {
        to_bits(HX, i, a);
        for (int j = 0; j < HZ->nc; j++) {
            to_bits(HZ, j, b);
            int par = 0;
            for (int w = 0; w < NW; w++) par ^= __builtin_popcountll(a[w] & b[w]) & 1;
            if (par) return 0;
        }
    }
    return 1;
}

static void print_vec(FILE *o, const uint64_t *v, int n) {
    int first = 1;
    fprintf(o, "[");
    for (int q = 0; q < n; q++) if ((v[q >> 6] >> (q & 63)) & 1ULL) { fprintf(o, first ? "%d" : ",%d", q); first = 0; }
    fprintf(o, "]");
}

/* iterative deepening exact distance; returns d if found <= maxw, else -(lb) where lb is
   a proven lower bound (all levels < lb exhausted). */
static int exact_dist(const SpMat *H, const Basis *S, int maxw, long long budget,
                      uint64_t *vec, long long *tot_nodes, int start_level) {
    *tot_nodes = 0;
    for (int L = start_level; L <= maxw; L++) {
        long long nodes; int exh;
        int w = search_logical(H, S, L, 1, budget, NULL, -1, vec, &nodes, &exh);
        *tot_nodes += nodes;
        if (w <= L) return w;       /* found: exact (levels < L exhausted) */
        if (!exh) return -L;        /* budget hit at level L: proven d >= L */
    }
    return -(maxw + 1);
}

static int cmd_code(int argc, char **argv) {
    if (argc < 4) die("usage: qdist code FILE MAXW [BUDGET]");
    FILE *f = fopen(argv[2], "r");
    if (!f) die("open");
    int n, mx, mz;
    if (fscanf(f, "%d %d %d", &n, &mx, &mz) != 3) die("hdr");
    if (n > MAXQ || mx > MAXC || mz > MAXC) die("too big");
    static SpMat HX, HZ;
    read_sp(f, &HX, n, mx);
    read_sp(f, &HZ, n, mz);
    fclose(f);
    int maxw = atoi(argv[3]);
    long long budget = argc > 4 ? atoll(argv[4]) : 0;
    static Basis BX, BZ;
    int rx = sp_rank(&HX, &BX), rz = sp_rank(&HZ, &BZ);
    int orth = check_orth(&HX, &HZ);
    int k = n - rx - rz;
    printf("{\"n\":%d,\"rank_HX\":%d,\"rank_HZ\":%d,\"k\":%d,\"orthogonal\":%s", n, rx, rz, k, orth ? "true" : "false");
    uint64_t vx[NW], vz[NW];
    long long nx, nz;
    clock_t t0 = clock();
    int dx = exact_dist(&HZ, &BX, maxw, budget, vx, &nx, 1);
    clock_t t1 = clock();
    int dz = exact_dist(&HX, &BZ, maxw, budget, vz, &nz, 1);
    clock_t t2 = clock();
    printf(",\"dX\":%d,\"dX_nodes\":%lld,\"dX_sec\":%.2f", dx, nx, (double)(t1 - t0) / CLOCKS_PER_SEC);
    if (dx > 0) { printf(",\"logical_X\":"); print_vec(stdout, vx, n); }
    printf(",\"dZ\":%d,\"dZ_nodes\":%lld,\"dZ_sec\":%.2f", dz, nz, (double)(t2 - t1) / CLOCKS_PER_SEC);
    if (dz > 0) { printf(",\"logical_Z\":"); print_vec(stdout, vz, n); }
    printf("}\n");
    return 0;
}

/* ---------------- group algebra search ---------------- */
#define MAXG 256
static int G_m;
static int MUL[MAXG][MAXG], INV[MAXG];

static void canon3(const int *s, int w, int *out) {
    /* canonical form of a w-subset (containing e) under s a t ; returns sorted list */
    int best[8]; int have = 0;
    int tmp[8];
    for (int i = 0; i < w; i++) {
        int ti = INV[s[i]];
        for (int g = 0; g < G_m; g++) {
            int gi = INV[g];
            for (int u = 0; u < w; u++) tmp[u] = MUL[MUL[g][MUL[s[u]][ti]]][gi];
            /* sort */
            for (int x = 1; x < w; x++) { int v = tmp[x], y = x - 1; while (y >= 0 && tmp[y] > v) { tmp[y + 1] = tmp[y]; y--; } tmp[y + 1] = v; }
            int better = !have;
            if (have) for (int u = 0; u < w; u++) { if (tmp[u] != best[u]) { better = tmp[u] < best[u]; break; } }
            if (better) { memcpy(best, tmp, sizeof(int) * w); have = 1; }
        }
    }
    memcpy(out, best, sizeof(int) * w);
}

typedef struct { int e[8]; } Set;

static int gen_canon(int w, Set **out) {
    /* enumerate all w-subsets containing 0, keep canonical ones */
    int cap = 1 << 16, cnt = 0;
    Set *L = malloc(sizeof(Set) * cap);
    int idx[8];
    if (w < 1 || w > 6) die("w");
    idx[0] = 0;
    /* recursive enumeration via odometer over w-1 elements from 1..m-1 */
    int r = w - 1;
    int c[8];
    for (int i = 0; i < r; i++) c[i] = i + 1;
    while (1) {
        for (int i = 0; i < r; i++) idx[i + 1] = c[i];
        int cf[8];
        canon3(idx, w, cf);
        int same = 1;
        for (int u = 0; u < w; u++) if (cf[u] != idx[u]) { same = 0; break; }
        if (same) {
            if (cnt == cap) { cap *= 2; L = realloc(L, sizeof(Set) * cap); }
            memcpy(L[cnt].e, idx, sizeof(int) * w); cnt++;
        }
        int i = r - 1;
        while (i >= 0 && c[i] == G_m - r + i) i--;
        if (i < 0) break;
        c[i]++;
        for (int j = i + 1; j < r; j++) c[j] = c[j - 1] + 1;
        if (r == 0) break;
    }
    *out = L;
    return cnt;
}

static void build_bga(const int *a, int wa, const int *b, int wb, SpMat *HX, SpMat *HZ) {
    int m = G_m;
    HX->nq = HZ->nq = 2 * m; HX->nc = HZ->nc = m;
    /* H_X row g: (1,h) with a_i h = g -> h = a_i^-1 g ; (2,h) with h b_j = g -> h = g b_j^-1 */
    for (int g = 0; g < m; g++) {
        int t = 0;
        for (int i = 0; i < wa; i++) HX->rq[g][t++] = MUL[INV[a[i]]][g];
        for (int j = 0; j < wb; j++) HX->rq[g][t++] = m + MUL[g][INV[b[j]]];
        HX->rdeg[g] = t;
        /* H_Z row g: (1,h) with h = g b_j ; (2,h) with h = a_i g */
        t = 0;
        for (int j = 0; j < wb; j++) HZ->rq[g][t++] = MUL[g][b[j]];
        for (int i = 0; i < wa; i++) HZ->rq[g][t++] = m + MUL[a[i]][g];
        HZ->rdeg[g] = t;
    }
    sp_build_cols(HX); sp_build_cols(HZ);
}

static int components(const SpMat *HX) {
    int n = HX->nq; static int par[MAXQ];
    for (int i = 0; i < n; i++) par[i] = i;
    for (int c = 0; c < HX->nc; c++) {
        int r0 = HX->rq[c][0];
        while (par[r0] != r0) r0 = par[r0];
        for (int u = 1; u < HX->rdeg[c]; u++) {
            int r = HX->rq[c][u];
            while (par[r] != r) r = par[r];
            if (r != r0) par[r] = r0;
        }
    }
    int cnt = 0;
    for (int i = 0; i < n; i++) if (par[i] == i) cnt++;
    return cnt;
}


/* ---- Aut(G) by brute force over images of a small generating set ---- */
static int ORD[MAXG];
static int NAUT; static unsigned char (*AUT)[MAXG];
static void compute_orders(void) {
    for (int g = 0; g < G_m; g++) { int o = 1, x = g; while (x != 0) { x = MUL[x][g]; o++; } ORD[g] = o; }
}
static int gen_closure_size(const int *gens, int ng) {
    static unsigned char in[MAXG]; static int q[MAXG];
    memset(in, 0, G_m); int h = 0, t = 0; in[0] = 1; q[t++] = 0;
    while (h < t) { int x = q[h++]; for (int i = 0; i < ng; i++) { int y = MUL[x][gens[i]]; if (!in[y]) { in[y] = 1; q[t++] = y; } } }
    return t;
}
static void compute_aut(long long cap_candidates) {
    compute_orders();
    int gens[8], ng = 0;
    while (gen_closure_size(gens, ng) < G_m) {
        int best = -1, bs = -1;
        for (int g = 1; g < G_m; g++) { gens[ng] = g; int sz = gen_closure_size(gens, ng + 1); if (sz > bs) { bs = sz; best = g; } }
        gens[ng++] = best;
        if (ng >= 8) break;
    }
    /* word tree: parent[x], via generator */
    static int par[MAXG], via[MAXG], order_bfs[MAXG];
    static unsigned char seen[MAXG];
    memset(seen, 0, G_m); int h = 0, t = 0; seen[0] = 1; order_bfs[t++] = 0; par[0] = -1;
    while (h < t) { int x = order_bfs[h++]; for (int i = 0; i < ng; i++) { int y = MUL[x][gens[i]]; if (!seen[y]) { seen[y] = 1; par[y] = x; via[y] = i; order_bfs[t++] = y; } } }
    long long cand = 1;
    int cnt[8]; static int lists[8][MAXG];
    for (int i = 0; i < ng; i++) { cnt[i] = 0; for (int g = 0; g < G_m; g++) if (ORD[g] == ORD[gens[i]]) lists[i][cnt[i]++] = g; cand *= cnt[i]; }
    int cap = 1 << 16; AUT = malloc((size_t)cap * MAXG); NAUT = 0;
    if (cand > cap_candidates) { /* identity only */
        for (int g = 0; g < G_m; g++) AUT[0][g] = (unsigned char)g; NAUT = 1; return; }
    int idx[8] = {0};
    static int phi[MAXG]; static unsigned char used[MAXG];
    while (1) {
        int img[8]; for (int i = 0; i < ng; i++) img[i] = lists[i][idx[i]];
        /* build phi along BFS tree, then verify homomorphism on all (x, gen) */
        phi[0] = 0; int ok = 1;
        for (int u = 1; u < G_m; u++) { int y = order_bfs[u]; phi[y] = MUL[phi[par[y]]][img[via[y]]]; }
        memset(used, 0, G_m);
        for (int g = 0; g < G_m && ok; g++) { if (used[phi[g]]) ok = 0; used[phi[g]] = 1; }
        for (int x = 0; x < G_m && ok; x++) for (int i = 0; i < ng && ok; i++) if (phi[MUL[x][gens[i]]] != MUL[phi[x]][img[i]]) ok = 0;
        if (ok) {
            if (NAUT == cap) { cap *= 2; AUT = realloc(AUT, (size_t)cap * MAXG); }
            for (int g = 0; g < G_m; g++) AUT[NAUT][g] = (unsigned char)phi[g];
            NAUT++;
        }
        int i = ng - 1; while (i >= 0 && ++idx[i] == cnt[i]) { idx[i] = 0; i--; }
        if (i < 0) break;
    }
}

static int cmd_bga(int argc, char **argv) {
    if (argc < 7) die("usage: qdist bga GROUPFILE KMIN MAXW BUDGET OUT [WA WB]");
    FILE *f = fopen(argv[2], "r"); if (!f) die("open group");
    if (fscanf(f, "%d", &G_m) != 1) die("m");
    if (G_m > MAXG || 2 * G_m > MAXQ) die("group too big");
    for (int i = 0; i < G_m; i++) for (int j = 0; j < G_m; j++) if (fscanf(f, "%d", &MUL[i][j]) != 1) die("tbl");
    fclose(f);
    for (int i = 0; i < G_m; i++) { INV[i] = -1; for (int j = 0; j < G_m; j++) if (MUL[i][j] == 0) INV[i] = j; if (INV[i] < 0) die("inv"); }
    int kmin = atoi(argv[3]), maxw = atoi(argv[4]);
    long long budget = atoll(argv[5]);
    FILE *o = fopen(argv[6], "w"); if (!o) die("out");
    int wa = argc > 8 ? atoi(argv[7]) : 3, wb = argc > 8 ? atoi(argv[8]) : 3;
    int kexact = argc > 9 ? atoi(argv[9]) : 8;
    long long budget_screen = argc > 10 ? atoll(argv[10]) : 3000000LL;
    Set *LA, *LB; int na = gen_canon(wa, &LA), nb = (wb == wa) ? na : gen_canon(wb, &LB);
    if (wb == wa) LB = LA;
    fprintf(stderr, "m=%d canonical a-sets=%d b-sets=%d pairs=%lld\n", G_m, na, nb, (long long)na * nb);
    static SpMat HX, HZ; static Basis BX, BZ;
    long long npairs = 0, nk = 0, nskip = 0;
    /* class id of every 3-subset {0,x,y}: cid[x][y] (x<y) */
    static int cid[MAXG][MAXG];
    int use_aut = (wa == 3 && wb == 3);
    if (use_aut) {
        for (int x = 1; x < G_m; x++) for (int y = x + 1; y < G_m; y++) {
            int s3[3] = {0, x, y}, cf[3]; canon3(s3, 3, cf);
            int id = -1;
            for (int i = 0; i < na; i++) if (LA[i].e[1] == cf[1] && LA[i].e[2] == cf[2]) { id = i; break; }
            if (id < 0) die("cid");
            cid[x][y] = cid[y][x] = id;
        }
        compute_aut(4000000LL);
        fprintf(stderr, "|Aut(G)| = %d\n", NAUT);
    }
    for (int ia = 0; ia < na; ia++) for (int ib = 0; ib < nb; ib++) {
        npairs++;
        if (use_aut) {
            int skip = 0;
            const int *A = LA[ia].e, *B = LB[ib].e;
            for (int t = 0; t < NAUT && !skip; t++) {
                int pa = cid[AUT[t][A[1]]][AUT[t][A[2]]], pb = cid[AUT[t][B[1]]][AUT[t][B[2]]];
                if (pa < ia || (pa == ia && pb < ib)) skip = 1;
                /* inverse-swap: code(a,b) ~ code(b^-1, a^-1) */
                int qa = cid[AUT[t][INV[B[1]]]][AUT[t][INV[B[2]]]], qb = cid[AUT[t][INV[A[1]]]][AUT[t][INV[A[2]]]];
                if (qa < ia || (qa == ia && qb < ib)) skip = 1;
            }
            if (skip) { nskip++; continue; }
        }
        build_bga(LA[ia].e, wa, LB[ib].e, wb, &HX, &HZ);
        int rx = sp_rank(&HX, &BX), rz = sp_rank(&HZ, &BZ);
        int n = 2 * G_m, k = n - rx - rz;
        if (k < kmin) continue;
        nk++;
        int comp = components(&HX);
        int dreq = 1; while ((long long)k * dreq * dreq <= 12LL * n) dreq++;
        uint64_t vx[NW]; long long nodes_tot = 0, nodes; int exh;
        /* stage 1: early-exit screen at level dreq-1 (any logical found => d < dreq) */
        int ub = 1 << 20, screen_exh = 1;
        int w = search_logical(&HZ, &BX, dreq - 1, 1, budget_screen, NULL, -1, vx, &nodes, &exh); nodes_tot += nodes;
        if (w <= dreq - 1) ub = w; else if (!exh) screen_exh = 0;
        if (ub > dreq - 1) {
            w = search_logical(&HX, &BZ, dreq - 1, 1, budget_screen, NULL, -1, vx, &nodes, &exh); nodes_tot += nodes;
            if (w <= dreq - 1) ub = w; else if (!exh) screen_exh = 0;
        }
        /* stage 2: exact iterative deepening (for survivors, or k >= kexact) */
        int d = -1, lb = 1, budget_hit = 0, ran_exact = 0;
        if (ub > dreq - 1 || k >= kexact) {
            ran_exact = 1;
            int mw = dreq < maxw ? dreq : maxw;
            for (int L = 1; L <= mw; L++) {
                w = search_logical(&HZ, &BX, L, 1, budget, NULL, -1, vx, &nodes, &exh); nodes_tot += nodes;
                if (w <= L) { d = w; break; }
                if (!exh) { budget_hit = 1; lb = L; break; }
                w = search_logical(&HX, &BZ, L, 1, budget, NULL, -1, vx, &nodes, &exh); nodes_tot += nodes;
                if (w <= L) { d = w; break; }
                if (!exh) { budget_hit = 1; lb = L; break; }
                lb = L + 1;
            }
        }
        int beats = (ran_exact && d < 0 && !budget_hit && lb >= dreq) ? 1 : 0;
        fprintf(o, "{\"a\":[");
        for (int u = 0; u < wa; u++) fprintf(o, u ? ",%d" : "%d", LA[ia].e[u]);
        fprintf(o, "],\"b\":[");
        for (int u = 0; u < wb; u++) fprintf(o, u ? ",%d" : "%d", LB[ib].e[u]);
        fprintf(o, "],\"n\":%d,\"k\":%d,\"comp\":%d,\"dreq\":%d,\"ub\":%d,\"screen_exh\":%d,\"exact\":%d,\"d\":%d,\"lb\":%d,\"budget_hit\":%d,\"beats_gross\":%d,\"nodes\":%lld}\n",
                n, k, comp, dreq, ub < (1 << 20) ? ub : -1, screen_exh, ran_exact, d, d > 0 ? d : lb, budget_hit, beats, nodes_tot);
        fflush(o);
    }
    fprintf(stderr, "pairs=%lld skipped_equiv=%lld k>=kmin=%lld\n", npairs, nskip, nk);
    fclose(o);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) die("usage: qdist code|bga ...");
    if (!strcmp(argv[1], "code")) return cmd_code(argc, argv);
    if (!strcmp(argv[1], "bga")) return cmd_bga(argc, argv);
    die("unknown cmd");
    return 1;
}
