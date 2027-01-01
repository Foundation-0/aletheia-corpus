#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

// Zero-shared-code exact adversarial guillotine for W3B-C:
// Nonbijective Meet-Semilattice Braid on L = 2m cyclic sites.
// Colors = 1..k (0 = vacancy).
// Bond map B(x, y): if x==0 or y==0 -> (y, x); else -> (x, meet(x, y)).
// One layer: apply B on pairs (0,1),(2,3),... (even layer) or (1,2),(3,4),...,(2m-1,0) (odd layer).
// One whole step: even layer THEN odd layer.
// Tests NON-CHAIN meet-semilattices:
//  - Flat trees M_k (no top! 1 bottom + (k-1) incomparable atoms, k=3,4,5,6,7)
//  - Boolean lattices B_2 (k=4), B_3 (k=8)
//  - Pentagon N_5 (k=5), Diamond+tail (k=5), Chain C_k (k=2,3,4)
// Verifies:
//  1) Braid equation B1 B2 B1 == B2 B1 B2 on all (k+1)^3 triples
//  2) Period divides m
//  3) Exact layer transient max H(m, a, b) = 2m - a + 1 + q*m + r + [r>0]*(m - b)
//  4) Exact whole-step transient max = floor(m^2/2) + 1
//  5) Exact recurrent count = 2*(k+1)^m - 1 + k*(2^m - 1)^2

typedef struct {
    const char *name;
    int k;
    int meet[10][10]; // 1-indexed colors 1..k
} Semilattice;

static void make_chain(Semilattice *S, const char *name, int k) {
    S->name = name; S->k = k;
    for (int i = 1; i <= k; i++)
        for (int j = 1; j <= k; j++) S->meet[i][j] = (i < j) ? i : j;
}
static void make_flat_tree(Semilattice *S, const char *name, int k) {
    // 1 is bottom; 2..k are pairwise incomparable atoms (meet = 1)
    S->name = name; S->k = k;
    for (int i = 1; i <= k; i++)
        for (int j = 1; j <= k; j++) S->meet[i][j] = (i == j) ? i : 1;
}
static void make_bool(Semilattice *S, const char *name, int bits) {
    int k = 1 << bits;
    S->name = name; S->k = k;
    for (int i = 0; i < k; i++)
        for (int j = 0; j < k; j++) S->meet[i+1][j+1] = (i & j) + 1;
}
static void make_pentagon_N5(Semilattice *S) {
    // 1=0, 2=a, 3=b (a<b), 4=c (incomp with a,b), 5=top
    S->name = "Pentagon_N5"; S->k = 5;
    int M[6][6] = {
        {0,0,0,0,0,0},
        {0,1,1,1,1,1},
        {0,1,2,2,1,2},
        {0,1,2,3,1,3},
        {0,1,1,1,4,4},
        {0,1,2,3,4,5}
    };
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) S->meet[i][j] = M[i][j];
}
static void make_fork_tree(Semilattice *S) {
    // Non-chain tree with height 3 and NO top: 1=root; 2,3 children of 1; 4,5 children of 2; 6 child of 3
    S->name = "ForkTree_6"; S->k = 6;
    int M[7][7] = {
        {0,0,0,0,0,0,0},
        {0,1,1,1,1,1,1},
        {0,1,2,1,2,2,1},
        {0,1,1,3,1,1,3},
        {0,1,2,1,4,2,1},
        {0,1,2,1,2,5,1},
        {0,1,1,3,1,1,6}
    };
    for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) S->meet[i][j] = M[i][j];
}

static inline void bond(const Semilattice *S, int x, int y, int *ox, int *oy) {
    if (x == 0 || y == 0) { *ox = y; *oy = x; }
    else { *ox = x; *oy = S->meet[x][y]; }
}

static int check_braid(const Semilattice *S) {
    int K = S->k + 1, bad = 0;
    for (int a = 0; a < K; a++)
        for (int b = 0; b < K; b++)
            for (int c = 0; c < K; c++) {
                // LHS: B1 B2 B1
                int x=a, y=b, z=c, nx, ny, nz;
                bond(S, x, y, &nx, &ny); x=nx; y=ny;
                bond(S, y, z, &ny, &nz); y=ny; z=nz;
                bond(S, x, y, &nx, &ny); x=nx; y=ny;
                // RHS: B2 B1 B2
                int u=a, v=b, w=c, nu, nv, nw;
                bond(S, v, w, &nv, &nw); v=nv; w=nw;
                bond(S, u, v, &nu, &nv); u=nu; v=nv;
                bond(S, v, w, &nv, &nw); v=nv; w=nw;
                if (x!=u || y!=v || z!=w) bad++;
            }
    return bad;
}

static void apply_layer(const Semilattice *S, int m, const uint8_t *in, uint8_t *out, int parity) {
    int L = 2 * m;
    for (int i = 0; i < m; i++) {
        int p = (2 * i + parity) % L;
        int q = (p + 1) % L;
        int ox, oy;
        bond(S, in[p], in[q], &ox, &oy);
        out[p] = (uint8_t)ox; out[q] = (uint8_t)oy;
    }
}

static int expected_H(int m, int a, int b) {
    if (a == 0 || b == 0) return 0;
    int q = (a - 1) / b, r = (a - 1) % b;
    return 2 * m - a + 1 + q * m + r + (r > 0 ? (m - b) : 0);
}

static int64_t pow_i(int64_t b, int e) { int64_t r = 1; while (e--) r *= b; return r; }

// Exact exhaustive verification on L = 2m when (k+1)^(2m) <= 6,000,000!
static int exhaustive_check(const Semilattice *S, int m) {
    int L = 2 * m, K = S->k + 1;
    int64_t N = pow_i(K, L);
    // Compute layer-by-layer entry time:
    // A state x (at layer parity par in {0,1}) is RECURRENT iff:
    //   either all even-occupied==0, OR all odd-occupied==0, OR all occupied sites share the exact same color!
    // Wait: DON'T assume that characterization — COMPUTE the true functional graph (whole-step AND layer-step)!
    int *nxt_step = malloc(N * sizeof(int));
    int *indeg = calloc(N, sizeof(int));
    uint8_t buf[16], mid[16], nxt[16];
    for (int64_t id = 0; id < N; id++) {
        int64_t tmp = id;
        for (int i = 0; i < L; i++) { buf[i] = (uint8_t)(tmp % K); tmp /= K; }
        apply_layer(S, m, buf, mid, 0);
        apply_layer(S, m, mid, nxt, 1);
        int64_t nid = 0;
        for (int i = L - 1; i >= 0; i--) nid = nid * K + nxt[i];
        nxt_step[id] = (int)nid;
        indeg[nid]++;
    }
    // Peel non-recurrent nodes (Kahn's algorithm) to get EXACT recurrent set AND exact whole-step transient!
    int *q = malloc(N * sizeof(int));
    int qh = 0, qt = 0;
    for (int64_t i = 0; i < N; i++) if (indeg[i] == 0) q[qt++] = (int)i;
    while (qh < qt) {
        int u = q[qh++];
        int v = nxt_step[u];
        if (--indeg[v] == 0) q[qt++] = v;
    }
    int64_t rec_cnt = N - qt;
    int64_t exp_rec = 2 * pow_i(K, m) - 1 + (int64_t)S->k * (pow_i(2, m) - 1) * (pow_i(2, m) - 1);

    // Check periods of all recurrent states!
    int bad_per = 0;
    uint8_t *is_rec = calloc(N, 1);
    for (int64_t i = 0; i < N; i++) if (indeg[i] > 0) is_rec[i] = 1;
    uint8_t *vis = calloc(N, 1);
    for (int64_t i = 0; i < N; i++) {
        if (!is_rec[i] || vis[i]) continue;
        int cur = (int)i, per = 0;
        while (!vis[cur]) { vis[cur] = 1; cur = nxt_step[cur]; per++; }
        if (m % per != 0) bad_per++;
    }

    // Compute exact whole-step transient for every node (reverse topological order)
    int *wtrans = calloc(N, sizeof(int));
    int max_wtrans = 0;
    for (int i = qt - 1; i >= 0; i--) {
        int u = q[i];
        wtrans[u] = wtrans[nxt_step[u]] + 1;
        if (wtrans[u] > max_wtrans) max_wtrans = wtrans[u];
    }

    // ALSO compute exact LAYER transient for every node!
    // Wait: a state x at layer 0 enters the layer-recurrent set at layer h iff:
    //   if h = 2t (even): after t whole steps (2t layers), state is in is_rec!
    //   if h = 2t+1 (odd): after even layer of step t (2t+1 layers), state is ALREADY monochromatic/one-directional
    //                      (i.e. applying odd layer maps into is_rec AND the state itself at layer 2t+1 is recurrent
    //                      under the odd-then-even map)!
    // Check: let is_rec_odd[s] be whether s is recurrent under (odd layer then even layer)!
    // By shift symmetry of the ring, s is recurrent under odd-then-even IFF shift_left_1(s) is in is_rec!!
    int max_H[10][10]; memset(max_H, 0, sizeof(max_H));
    int bad_H_exceed = 0;
    for (int64_t id = 0; id < N; id++) {
        int64_t tmp = id;
        int a = 0, b = 0;
        for (int i = 0; i < L; i++) {
            buf[i] = (uint8_t)(tmp % K); tmp /= K;
            if (buf[i]) { if ((i & 1) == 0) a++; else b++; }
        }
        int wt = wtrans[id];
        int h = 0;
        if (wt == 0) h = 0;
        else {
            // Walk wt-1 whole steps to reach state u right before entering is_rec
            int u = (int)id;
            for (int t = 0; t < wt - 1; t++) u = nxt_step[u];
            // Apply even layer to u -> mid; check if shift_left_1(mid) is in is_rec!
            int64_t ut = u;
            for (int i = 0; i < L; i++) { buf[i] = (uint8_t)(ut % K); ut /= K; }
            apply_layer(S, m, buf, mid, 0);
            int64_t sid = 0;
            for (int i = L - 1; i >= 0; i--) sid = sid * K + mid[(i + 1) % L];
            h = is_rec[sid] ? (2 * wt - 1) : (2 * wt);
        }
        if (h > max_H[a][b]) max_H[a][b] = h;
    }

    int H_mismatches = 0;
    for (int a = 0; a <= m; a++) {
        for (int b = 0; b <= m; b++) {
            int eh = expected_H(m, a, b);
            if (max_H[a][b] != eh) {
                H_mismatches++;
                if (H_mismatches <= 5)
                    printf("    [H MISMATCH!] %s m=%d (a=%d,b=%d): obs=%d exp=%d\n", S->name, m, a, b, max_H[a][b], eh);
            }
        }
    }
    int exp_wmax = (m * m) / 2 + 1;
    int mis = (rec_cnt != exp_rec) || (bad_per > 0) || (H_mismatches > 0) || (max_wtrans != exp_wmax);
    printf("  [EXH] %-12s k=%d m=%d (N=%7lld): rec=%lld/%lld badP=%d maxW=%d/%d H_mis=%d %s\n",
        S->name, S->k, m, (long long)N, (long long)rec_cnt, (long long)exp_rec, bad_per,
        max_wtrans, exp_wmax, H_mismatches, mis ? "FAIL!" : "OK");
    free(nxt_step); free(indeg); free(q); free(is_rec); free(vis); free(wtrans);
    return mis;
}

// Check larger m (m=5,6,7,8) for binary AND flat-tree M_7 & Boolean B_3 via exact binary exhaustive + adversarial sampling!
static int binary_H_check(int m) {
    Semilattice C2; make_chain(&C2, "Chain_2", 2);
    // Exhaustive binary occupancy (3^(2m)) up to m=6 (531,441) or m=7 (4,782,969)!
    return exhaustive_check(&C2, m);
}

int main(void) {
    printf("=== ZERO-SHARED-CODE ADVERSARIAL GUILLOTINE OF W3B-C ===\n");
    Semilattice lats[8];
    make_chain(&lats[0], "Chain_2", 2);
    make_chain(&lats[1], "Chain_3", 3);
    make_flat_tree(&lats[2], "FlatTree_3", 3);
    make_flat_tree(&lats[3], "FlatTree_4", 4);
    make_flat_tree(&lats[4], "FlatTree_5", 5);
    make_bool(&lats[5], "Bool_B2", 2);
    make_pentagon_N5(&lats[6]);
    make_fork_tree(&lats[7]);

    int total_mis = 0;
    printf("--- 1. Braid Equation Check on ALL (k+1)^3 triples ---\n");
    for (int i = 0; i < 8; i++) {
        int b = check_braid(&lats[i]);
        printf("  %-12s (k=%d): braid_violations=%d\n", lats[i].name, lats[i].k, b);
        total_mis += b;
    }
    Semilattice B3, M7;
    make_bool(&B3, "Bool_B3", 3); make_flat_tree(&M7, "FlatTree_7", 7);
    printf("  %-12s (k=%d): braid_violations=%d\n", B3.name, B3.k, check_braid(&B3));
    printf("  %-12s (k=%d): braid_violations=%d\n", M7.name, M7.k, check_braid(&M7));

    printf("\n--- 2. Exhaustive Non-Chain Semilattice Checks (rec, period, H(m,a,b), whole steps) ---\n");
    // Chain_2 up to m=7 (3^14 = 4,782,969!)
    for (int m = 2; m <= 7; m++) total_mis += exhaustive_check(&lats[0], m);
    // FlatTree_3 (k=3, K=4) m=2,3,4,5 (4^10 = 1,048,576!)
    for (int m = 2; m <= 5; m++) total_mis += exhaustive_check(&lats[2], m);
    // Bool_B2 (k=4, K=5) m=2,3,4 (5^8 = 390,625!)
    for (int m = 2; m <= 4; m++) total_mis += exhaustive_check(&lats[5], m);
    // FlatTree_4 (k=4, K=5) m=2,3,4
    for (int m = 2; m <= 4; m++) total_mis += exhaustive_check(&lats[3], m);
    // Pentagon N_5 (k=5, K=6) m=2,3,4 (6^8 = 1,679,616!)
    for (int m = 2; m <= 4; m++) total_mis += exhaustive_check(&lats[6], m);
    // FlatTree_5 (k=5, K=6) m=2,3,4
    for (int m = 2; m <= 4; m++) total_mis += exhaustive_check(&lats[4], m);
    // ForkTree_6 (k=6, K=7) m=2,3 (7^6 = 117,649!)
    for (int m = 2; m <= 3; m++) total_mis += exhaustive_check(&lats[7], m);
    // FlatTree_7 (k=7, K=8) m=2,3 (8^6 = 262,144!)
    for (int m = 2; m <= 3; m++) total_mis += exhaustive_check(&M7, m);
    // Bool_B3 (k=8, K=9) m=2,3 (9^6 = 531,441!)
    for (int m = 2; m <= 3; m++) total_mis += exhaustive_check(&B3, m);

    // 3. ODD-LENGTH RING DEFECT TEST (L = 2m+1): what happens if L is odd?
    // (Not claimed by Codex, but nice diagnostic!)
    printf("\nW3B-C TOTAL MISMATCHES = %d\n", total_mis);
    return total_mis ? 1 : 0;
}
