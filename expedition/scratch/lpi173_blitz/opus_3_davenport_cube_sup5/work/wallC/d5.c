// d5.c -- exact computation of D5(m,n): max length of a full-support (support exactly 5)
// minimal zero-sum sequence over R(m,n) = [-m,m]x[-n,n] \ {0} in Z^2.
//
// Method (all integer arithmetic):
//  For a 5-subset S={v1..v5} of rank 2, K = ker(Z^5 -> Z^2) has rank 3 and the monoid is
//  C cap K, C = K (x) R cap R^5_{>=0}.  Atoms = Hilbert basis (HB) of C cap K.
//  Extreme rays of C = nonnegative circuits (support 2 or 3), at most 5 of them (C has <= 5 facets).
//  Full-support elements exist iff the union of ray supports is {1..5}; then C is 3-dim.
//  Fan-triangulate the cross-section polygon of C; every HB element is either a ray or lies in the
//  half-open parallelepiped Pi(T) = { sum_{j in T} lam_j r_j : lam in [0,1)^3 } of some triangle T
//  (Caratheodory + subtract-a-ray argument).  We enumerate Pi(T) cap K exactly via the HNF of the
//  3x3 matrix of ray coordinates in a lattice basis of K.  x is reducible iff some h in
//  (rays U all Pi(T) points), h != 0, h != x, satisfies h <= x componentwise.
//  Rank-1 (collinear) subsets are skipped: their atoms have length <= 2n-1 (Davenport constant of
//  the integer interval [-n,n]), far below the values found.
//
// Modes:
//   d5 m n [seed]        : D5(m,n), pruning with strict '>' against best (initial best = seed, default 0)
//   d5 m n -ties D       : list every canonical subset and every full-support atom of length >= D
//   d5 m n -full         : no pruning, NO symmetry reduction; per-subset line "i1 i2 i3 i4 i5 maxlen count"
//                          (maxlen = max full-support atom length or 0, count = #distinct full-support atoms)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
#include <time.h>

typedef long long ll;

static int M_, N_, NV;
static int VX[4096], VY[4096];
static int IDX[256][256];
static int NG;
static int PERM[8][4096];

static ll gabs(ll a) { return a < 0 ? -a : a; }
static ll gcdll(ll a, ll b) { a = gabs(a); b = gabs(b); while (b) { ll t = a % b; a = b; b = t; } return a; }
static ll egcd(ll a, ll b, ll *s, ll *t) {
    ll oa = a, ob = b, os = 1, ot = 0, ns = 0, nt = 1;
    while (ob != 0) {
        ll q = oa / ob, tmp;
        tmp = oa - q * ob; oa = ob; ob = tmp;
        tmp = os - q * ns; os = ns; ns = tmp;
        tmp = ot - q * nt; ot = nt; nt = tmp;
    }
    if (oa < 0) { oa = -oa; os = -os; ot = -ot; }
    *s = os; *t = ot; return oa;
}

typedef struct { int x[5]; int l; } pt_t;

typedef struct {
    pt_t *buf; long cap, n;
    long long sumdet, ntri_enum, nsub_cov, nsub_ub, ncand;
} tls_t;

static void push(tls_t *T, const int *x, int l) {
    if (T->n == T->cap) { T->cap = T->cap ? 2 * T->cap : 4096; T->buf = realloc(T->buf, T->cap * sizeof(pt_t)); }
    memcpy(T->buf[T->n].x, x, 5 * sizeof(int)); T->buf[T->n].l = l; T->n++;
}

typedef struct { int rays[5][5]; int rl[5]; int nr; int km[5][3]; int cyc[5]; } cone_t;

// returns 1 if full-support elements exist (rank 2), fills cone
static int build_cone(const int *vx, const int *vy, cone_t *C) {
    ll det[5][5];
    int anynz = 0;
    for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) { det[i][j] = (ll)vx[i] * vy[j] - (ll)vy[i] * vx[j]; if (det[i][j]) anynz = 1; }
    if (!anynz) return 0; // rank 1
    int nr = 0, cov = 0;
    for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++) {
        if (det[i][j] != 0) continue;
        if ((ll)vx[i] * vx[j] + (ll)vy[i] * vy[j] >= 0) continue; // same direction
        ll gi = gcdll(vx[i], vy[i]), gj = gcdll(vx[j], vy[j]), g = gcdll(gi, gj);
        if (nr >= 5) { fprintf(stderr, "too many rays\n"); exit(1); }
        memset(C->rays[nr], 0, sizeof(C->rays[nr]));
        C->rays[nr][i] = (int)(gj / g); C->rays[nr][j] = (int)(gi / g);
        cov |= (1 << i) | (1 << j); nr++;
    }
    for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++) for (int k = j + 1; k < 5; k++) {
        if (!det[i][j] || !det[j][k] || !det[i][k]) continue;
        ll ci = det[j][k], cj = det[k][i], ck = det[i][j];
        if (!((ci > 0 && cj > 0 && ck > 0) || (ci < 0 && cj < 0 && ck < 0))) continue;
        ci = gabs(ci); cj = gabs(cj); ck = gabs(ck);
        ll g = gcdll(gcdll(ci, cj), ck);
        if (nr >= 5) { fprintf(stderr, "too many rays\n"); exit(1); }
        memset(C->rays[nr], 0, sizeof(C->rays[nr]));
        C->rays[nr][i] = (int)(ci / g); C->rays[nr][j] = (int)(cj / g); C->rays[nr][k] = (int)(ck / g);
        cov |= (1 << i) | (1 << j) | (1 << k); nr++;
    }
    if (cov != 31) return 0;
    if (nr < 3) { fprintf(stderr, "nr<3 with full cover?\n"); exit(1); }
    C->nr = nr;
    for (int r = 0; r < nr; r++) { int s = 0; for (int i = 0; i < 5; i++) s += C->rays[r][i]; C->rl[r] = s; }
    // lattice basis of K via unimodular column ops on A (2x5), tracking U^{-1}
    ll A[2][5], Ui[5][5];
    for (int i = 0; i < 5; i++) { A[0][i] = vx[i]; A[1][i] = vy[i]; }
    for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) Ui[i][j] = (i == j);
    for (int row = 0; row < 2; row++) {
        int a = row;
        for (int b = row + 1; b < 5; b++) {
            ll x = A[row][a], y = A[row][b];
            if (y == 0) continue;
            ll s, t, g = egcd(x, y, &s, &t);
            ll p = -y / g, q = x / g;
            for (int r2 = 0; r2 < 2; r2++) { ll ca = A[r2][a], cb = A[r2][b]; A[r2][a] = s * ca + t * cb; A[r2][b] = p * ca + q * cb; }
            for (int c = 0; c < 5; c++) { ll ra = Ui[a][c], rb = Ui[b][c]; Ui[a][c] = (x / g) * ra + (y / g) * rb; Ui[b][c] = -t * ra + s * rb; }
        }
        if (A[row][a] == 0) { fprintf(stderr, "rank defect\n"); exit(1); }
    }
    for (int r = 0; r < nr; r++) {
        ll z[5];
        for (int i = 0; i < 5; i++) { z[i] = 0; for (int j = 0; j < 5; j++) z[i] += Ui[i][j] * C->rays[r][j]; }
        if (z[0] || z[1]) { fprintf(stderr, "ray not in kernel\n"); exit(1); }
        C->km[r][0] = (int)z[2]; C->km[r][1] = (int)z[3]; C->km[r][2] = (int)z[4];
    }
    // cyclic order: adjacent iff share a zero coordinate
    int used[5] = {0}; C->cyc[0] = 0; used[0] = 1;
    for (int t = 1; t < nr; t++) {
        int prev = C->cyc[t - 1], found = -1;
        for (int r = 0; r < nr && found < 0; r++) {
            if (used[r]) continue;
            for (int i = 0; i < 5; i++) if (C->rays[prev][i] == 0 && C->rays[r][i] == 0) { found = r; break; }
        }
        if (found < 0) { fprintf(stderr, "cycle broken\n"); exit(1); }
        C->cyc[t] = found; used[found] = 1;
    }
    return 1;
}

static ll det3(ll m[3][3]) {
    return m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
}

// enumerate Pi(T) cap K for triangle (ra, rb, rc) (ray indices); push all points (including 0)
static void enum_tri(const cone_t *C, int ra, int rb, int rc, tls_t *T) {
    int R[3] = {ra, rb, rc};
    ll Mm[3][3];
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) Mm[i][j] = C->km[R[j]][i];
    ll d = det3(Mm);
    if (d == 0) { fprintf(stderr, "degenerate triangle\n"); exit(1); }
    if (d < 0) { int t = R[1]; R[1] = R[2]; R[2] = t; for (int i = 0; i < 3; i++) { ll u = Mm[i][1]; Mm[i][1] = Mm[i][2]; Mm[i][2] = u; } d = -d; }
    // adjugate
    ll adj[3][3];
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) {
        int r0 = (j + 1) % 3, r1 = (j + 2) % 3, c0 = (i + 1) % 3, c1 = (i + 2) % 3;
        adj[i][j] = Mm[r0][c0] * Mm[r1][c1] - Mm[r0][c1] * Mm[r1][c0];
    }
    // column HNF (lower triangular) to get coset reps box
    ll H[3][3]; memcpy(H, Mm, sizeof(H));
    for (int row = 0; row < 2; row++) {
        for (int b = row + 1; b < 3; b++) {
            ll x = H[row][row], y = H[row][b];
            if (y == 0) continue;
            ll s, t, g = egcd(x, y, &s, &t), p = -y / g, q = x / g;
            for (int r2 = 0; r2 < 3; r2++) { ll ca = H[r2][row], cb = H[r2][b]; H[r2][row] = s * ca + t * cb; H[r2][b] = p * ca + q * cb; }
        }
    }
    ll h0 = gabs(H[0][0]), h1 = gabs(H[1][1]), h2 = gabs(H[2][2]);
    if (h0 * h1 * h2 != d) { fprintf(stderr, "HNF mismatch %lld %lld\n", h0 * h1 * h2, d); exit(1); }
    T->sumdet += d; T->ntri_enum++;
    // incremental enumeration (no divisions in the inner loop):
    // y -> y+e_k changes mu = adj*y mod d by a[.][k] (reduced mod d) and x = sum mu_j r_j / d by
    // step_k - sum_{j wrapped} r_j, where step_k = (sum_j a[j][k] r_j)/d is an exact integer vector.
    ll a[3][3]; ll step[3][5];
    for (int j = 0; j < 3; j++) for (int k = 0; k < 3; k++) { ll v = adj[j][k] % d; if (v < 0) v += d; a[j][k] = v; }
    for (int k = 0; k < 3; k++) for (int i = 0; i < 5; i++) {
        ll acc = 0; for (int j = 0; j < 3; j++) acc += a[j][k] * C->rays[R[j]][i];
        if (acc % d) { fprintf(stderr, "non-integral step\n"); exit(1); }
        step[k][i] = acc / d;
    }
    const int *r0 = C->rays[R[0]], *r1 = C->rays[R[1]], *r2 = C->rays[R[2]];
    const int *rr[3] = {r0, r1, r2};
    ll mu0[3] = {0, 0, 0}, x0[5] = {0, 0, 0, 0, 0};
    for (ll y0 = 0; y0 < h0; y0++) {
        ll mu1[3], x1[5]; memcpy(mu1, mu0, sizeof(mu1)); memcpy(x1, x0, sizeof(x1));
        for (ll y1 = 0; y1 < h1; y1++) {
            ll mu2[3], x2[5]; memcpy(mu2, mu1, sizeof(mu2)); memcpy(x2, x1, sizeof(x2));
            for (ll y2 = 0; y2 < h2; y2++) {
                int x[5], l = 0;
                for (int i = 0; i < 5; i++) { x[i] = (int)x2[i]; l += x[i]; }
                push(T, x, l);
                for (int j = 0; j < 3; j++) { mu2[j] += a[j][2]; if (mu2[j] >= d) { mu2[j] -= d; for (int i = 0; i < 5; i++) x2[i] -= rr[j][i]; } }
                for (int i = 0; i < 5; i++) x2[i] += step[2][i];
            }
            for (int j = 0; j < 3; j++) { mu1[j] += a[j][1]; if (mu1[j] >= d) { mu1[j] -= d; for (int i = 0; i < 5; i++) x1[i] -= rr[j][i]; } }
            for (int i = 0; i < 5; i++) x1[i] += step[1][i];
        }
        for (int j = 0; j < 3; j++) { mu0[j] += a[j][0]; if (mu0[j] >= d) { mu0[j] -= d; for (int i = 0; i < 5; i++) x0[i] -= rr[j][i]; } }
        for (int i = 0; i < 5; i++) x0[i] += step[0][i];
    }
}

static int leq5(const int *h, const int *x) { for (int i = 0; i < 5; i++) if (h[i] > x[i]) return 0; return 1; }
static int eq5(const int *h, const int *x) { for (int i = 0; i < 5; i++) if (h[i] != x[i]) return 0; return 1; }

static int reducible(const int *x, int lx, const cone_t *C, const pt_t *P, long np) {
    for (int r = 0; r < C->nr; r++) if (leq5(C->rays[r], x) && !eq5(C->rays[r], x)) return 1;
    for (long k = 0; k < np; k++) {
        if (P[k].l == 0 || P[k].l >= lx) continue;
        if (leq5(P[k].x, x)) return 1;
    }
    return 0;
}

static int cmp_pt_desc(const void *a, const void *b) {
    const pt_t *p = a, *q = b;
    if (p->l != q->l) return q->l - p->l;
    return memcmp(p->x, q->x, sizeof(p->x));
}

// result callback storage
typedef struct { int len; int sub[5]; int a[5]; } wit_t;

// solve for one subset. mode 0: strict (> *best); mode 1: ties (>= thr) print all; mode 2: full.
// returns max full-support atom length found among candidates (0 if none)
static int solve(const int *sub, int mode, int thr, tls_t *T, wit_t *w, int *count_out, FILE *out) {
    int vx[5], vy[5];
    for (int i = 0; i < 5; i++) { vx[i] = VX[sub[i]]; vy[i] = VY[sub[i]]; }
    cone_t C;
    if (!build_cone(vx, vy, &C)) { if (count_out) *count_out = 0; return 0; }
    T->nsub_cov++;
#ifdef STOP1
    return 0;
#endif
    int nt = C.nr - 2, tri[3][3], ub[3], maxub = 0;
    for (int t = 0; t < nt; t++) {
        tri[t][0] = C.cyc[0]; tri[t][1] = C.cyc[t + 1]; tri[t][2] = C.cyc[t + 2];
        ub[t] = C.rl[tri[t][0]] + C.rl[tri[t][1]] + C.rl[tri[t][2]] - 1;
        if (ub[t] > maxub) maxub = ub[t];
    }
    int need = (mode == 0) ? thr + 1 : (mode == 1 ? thr : 1); // candidate must have len >= need
    if (maxub < need) { if (count_out) *count_out = 0; return 0; }
    T->nsub_ub++;
    T->n = 0;
    int done[3] = {0, 0, 0};
    for (int t = 0; t < nt; t++) if (ub[t] >= need) { enum_tri(&C, tri[t][0], tri[t][1], tri[t][2], T); done[t] = 1; }
    // candidates
    long ncand = 0;
    for (long k = 0; k < T->n; k++) {
        pt_t *p = &T->buf[k];
        int full = 1; for (int i = 0; i < 5; i++) if (p->x[i] <= 0) { full = 0; break; }
        if (full && p->l >= need) ncand++;
    }
#ifdef STOP2
    ncand = 0;
#endif
    if (ncand == 0) { if (count_out) *count_out = 0; return 0; }
    T->ncand += ncand;
    for (int t = 0; t < nt; t++) if (!done[t]) enum_tri(&C, tri[t][0], tri[t][1], tri[t][2], T);
    long np = T->n;
    // copy candidates
    pt_t *cand = malloc(ncand * sizeof(pt_t)); long nc = 0;
    for (long k = 0; k < np; k++) {
        pt_t *p = &T->buf[k];
        int full = 1; for (int i = 0; i < 5; i++) if (p->x[i] <= 0) { full = 0; break; }
        if (full && p->l >= need) cand[nc++] = *p;
    }
    qsort(cand, nc, sizeof(pt_t), cmp_pt_desc);
    int best = 0, cnt = 0;
    for (long k = 0; k < nc; k++) {
        if (k > 0 && eq5(cand[k].x, cand[k - 1].x)) continue; // duplicate
        if (mode == 0 && best > 0) break;
        if (reducible(cand[k].x, cand[k].l, &C, T->buf, np)) continue;
        cnt++;
        if (cand[k].l > best) { best = cand[k].l; if (w) { w->len = best; memcpy(w->sub, sub, sizeof(w->sub)); memcpy(w->a, cand[k].x, sizeof(w->a)); } }
        if (mode == 1 && out) {
            #pragma omp critical(outp)
            {
                fprintf(out, "len %d vecs", cand[k].l);
                for (int i = 0; i < 5; i++) fprintf(out, " (%d,%d)", vx[i], vy[i]);
                fprintf(out, " coef");
                for (int i = 0; i < 5; i++) fprintf(out, " %d", cand[k].x[i]);
                fprintf(out, " rays");
                for (int r = 0; r < C.nr; r++) { fprintf(out, " ["); for (int i = 0; i < 5; i++) fprintf(out, "%s%d", i ? "," : "", C.rays[C.cyc[r]][i]); fprintf(out, "]"); }
                fprintf(out, "\n");
            }
        }
    }
    free(cand);
    if (count_out) *count_out = cnt;
    return best;
}

static void sort5(int *s) { for (int i = 1; i < 5; i++) { int v = s[i], j = i - 1; while (j >= 0 && s[j] > v) { s[j + 1] = s[j]; j--; } s[j + 1] = v; } }

static int canonical(const int *s) {
    for (int g = 1; g < NG; g++) {
        int t[5]; for (int i = 0; i < 5; i++) t[i] = PERM[g][s[i]];
        sort5(t);
        for (int i = 0; i < 5; i++) { if (t[i] < s[i]) return 0; if (t[i] > s[i]) break; }
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage\n"); return 1; }
    M_ = atoi(argv[1]); N_ = atoi(argv[2]);
    int mode = 0, thr = 0;
    if (argc >= 4) {
        if (!strcmp(argv[3], "-ties")) { mode = 1; thr = atoi(argv[4]); }
        else if (!strcmp(argv[3], "-full")) { mode = 2; }
        else thr = atoi(argv[3]);
    }
    NV = 0;
    for (int x = -M_; x <= M_; x++) for (int y = -N_; y <= N_; y++) {
        if (!x && !y) continue;
        VX[NV] = x; VY[NV] = y; IDX[x + 128][y + 128] = NV; NV++;
    }
    // symmetry group
    NG = 0;
    for (int sw = 0; sw < ((M_ == N_) ? 2 : 1); sw++) for (int sx = -1; sx <= 1; sx += 2) for (int sy = -1; sy <= 1; sy += 2) {
        // identity must be first
        int g = NG++;
        for (int i = 0; i < NV; i++) {
            int x = VX[i], y = VY[i];
            if (sw) { int t = x; x = y; y = t; }
            x *= sx; y *= sy;
            PERM[g][i] = IDX[x + 128][y + 128];
        }
    }
    // reorder so identity (sw=0,sx=1,sy=1) is first: it is index 3 in generation order; swap with 0
    { int tmp[4096]; memcpy(tmp, PERM[0], sizeof(tmp)); memcpy(PERM[0], PERM[3], sizeof(tmp)); memcpy(PERM[3], tmp, sizeof(tmp)); }
    for (int i = 0; i < NV; i++) if (PERM[0][i] != i) { fprintf(stderr, "identity bug\n"); return 1; }
    if (mode == 2) NG = 1; // no symmetry reduction in full mode

    int npairs = NV * (NV - 1) / 2;
    int *P1 = malloc(npairs * sizeof(int)), *P2 = malloc(npairs * sizeof(int)), np = 0;
    for (int i = 0; i < NV; i++) for (int j = i + 1; j < NV; j++) { P1[np] = i; P2[np] = j; np++; }

    int nth = omp_get_max_threads();
    tls_t *TL = calloc(nth, sizeof(tls_t));
    volatile int gbest = thr;
    wit_t gw; gw.len = 0;
    long long ncanon = 0, nall = 0;
    double t0 = omp_get_wtime();
    FILE *out = stdout;

    #pragma omp parallel reduction(+:ncanon,nall)
    {
        tls_t *T = &TL[omp_get_thread_num()];
        #pragma omp for schedule(dynamic, 1)
        for (int pp = 0; pp < np; pp++) {
            int s[5]; s[0] = P1[pp]; s[1] = P2[pp];
            for (s[2] = s[1] + 1; s[2] < NV; s[2]++)
            for (s[3] = s[2] + 1; s[3] < NV; s[3]++)
            for (s[4] = s[3] + 1; s[4] < NV; s[4]++) {
                nall++;
                if (NG > 1 && !canonical(s)) continue;
                ncanon++;
                if (mode == 0) {
                    int b;
                    #pragma omp atomic read
                    b = gbest;
                    wit_t w;
                    int r = solve(s, 0, b, T, &w, NULL, NULL);
                    if (r > b) {
                        #pragma omp critical(best)
                        {
                            if (r > gbest) { gbest = r; gw = w;
                                fprintf(stderr, "[%.1fs] new best %d :", omp_get_wtime() - t0, r);
                                for (int i = 0; i < 5; i++) fprintf(stderr, " (%d,%d)x%d", VX[w.sub[i]], VY[w.sub[i]], w.a[i]);
                                fprintf(stderr, "\n"); }
                        }
                    }
                } else if (mode == 1) {
                    solve(s, 1, thr, T, NULL, NULL, out);
                } else {
                    int cnt; int r = solve(s, 2, 0, T, NULL, &cnt, NULL);
                    #pragma omp critical(outp)
                    fprintf(out, "%d %d %d %d %d %d %d\n", s[0], s[1], s[2], s[3], s[4], r, cnt);
                }
            }
        }
    }
    double el = omp_get_wtime() - t0;
    long long sd = 0, nte = 0, ncov = 0, nub = 0, nca = 0;
    for (int i = 0; i < nth; i++) { sd += TL[i].sumdet; nte += TL[i].ntri_enum; ncov += TL[i].nsub_cov; nub += TL[i].nsub_ub; nca += TL[i].ncand; }
    fprintf(stderr, "m=%d n=%d NV=%d mode=%d subsets=%lld canonical=%lld fullsupport=%lld passUB=%lld triEnum=%lld sumdet=%lld cand=%lld time=%.2fs threads=%d\n",
            M_, N_, NV, mode, nall, ncanon, ncov, nub, nte, sd, nca, el, nth);
    if (mode == 0) {
        if (gw.len > 0) {
            printf("D5(%d,%d) = %d witness", M_, N_, gw.len);
            for (int i = 0; i < 5; i++) printf(" (%d,%d)", VX[gw.sub[i]], VY[gw.sub[i]]);
            printf(" coef"); for (int i = 0; i < 5; i++) printf(" %d", gw.a[i]);
            printf(" time %.2fs\n", el);
        } else printf("D5(%d,%d): nothing > %d (time %.2fs)\n", M_, N_, thr, el);
    }
    return 0;
}
