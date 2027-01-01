#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

// Wave-4 Miner #1: Group-Conjugation & Commutator Ring Automata!
// Exact group multiplication tables for:
//   0: C_6 (abelian control, |G|=6)
//   1: S_3 (non-abelian metabelian, |G|=6)
//   2: Q_8 (nilpotent class 2, |G|=8)
//   3: D_4 (nilpotent class 2, |G|=8)
//   4: D_5 (metabelian, |G|=10)
//   5: A_4 (metabelian non-nilpotent, |G|=12)
//   6: S_4 (solvable derived-len 3, |G|=24)
//   7: A_5 (non-solvable simple!, |G|=60)
// Tests 14 natural 3-site group words (Synchronous AND Sequential Gauss-Seidel)
// plus 6 2-site even-odd block rules on cyclic rings of length L!

typedef struct {
    const char *name;
    int ord;
    uint8_t mul[64][64];
    uint8_t inv[64];
    uint8_t conj_class[64];
    int n_classes;
} Group;

static Group G[8];

static void finalize_group(Group *g) {
    int n = g->ord;
    // Find identity (assume 0) and inverses
    for (int a = 0; a < n; a++) {
        for (int b = 0; b < n; b++)
            if (g->mul[a][b] == 0) { g->inv[a] = (uint8_t)b; break; }
    }
    // Conjugacy classes
    int cid = 0;
    memset(g->conj_class, 255, sizeof(g->conj_class));
    for (int a = 0; a < n; a++) {
        if (g->conj_class[a] != 255) continue;
        for (int x = 0; x < n; x++) {
            int c = g->mul[g->mul[x][a]][g->inv[x]];
            g->conj_class[c] = (uint8_t)cid;
        }
        cid++;
    }
    g->n_classes = cid;
}

static void build_perm_group(Group *g, const char *name, int deg, int even_only) {
    g->name = name;
    int perms[120][5], np = 0;
    int p[5] = {0,1,2,3,4};
    // Generate all permutations of 0..deg-1 via Heap/lexicographic next_perm
    while (1) {
        int invc = 0;
        for (int i=0;i<deg;i++) for (int j=i+1;j<deg;j++) if (p[i]>p[j]) invc++;
        if (!even_only || (invc % 2 == 0)) {
            memcpy(perms[np], p, deg * sizeof(int)); np++;
        }
        int i = deg - 2;
        while (i >= 0 && p[i] >= p[i+1]) i--;
        if (i < 0) break;
        int j = deg - 1;
        while (p[j] <= p[i]) j--;
        int t = p[i]; p[i] = p[j]; p[j] = t;
        for (int l = i+1, r = deg-1; l < r; l++, r--) { t = p[l]; p[l] = p[r]; p[r] = t; }
    }
    g->ord = np;
    for (int a = 0; a < np; a++) {
        for (int b = 0; b < np; b++) {
            int c[5];
            for (int k = 0; k < deg; k++) c[k] = perms[a][perms[b][k]];
            for (int idx = 0; idx < np; idx++) {
                if (memcmp(c, perms[idx], deg * sizeof(int)) == 0) { g->mul[a][b] = (uint8_t)idx; break; }
            }
        }
    }
    finalize_group(g);
}

static void build_dihedral(Group *g, const char *name, int m) {
    // Elements: 0..m-1 = r^k, m..2m-1 = s*r^k, with r*s = s*r^{-1}
    g->name = name; g->ord = 2 * m;
    for (int a = 0; a < 2*m; a++) {
        int fa = a >= m, ka = a % m;
        for (int b = 0; b < 2*m; b++) {
            int fb = b >= m, kb = b % m;
            int fc = fa ^ fb;
            int kc = fb ? ((kb - ka + m) % m) : ((ka + kb) % m);
            // Wait: (s^fa r^ka)(s^fb r^kb): if fb==1, r^ka s = s r^{-ka} -> s^{fa+1} r^{kb - ka}
            g->mul[a][b] = (uint8_t)(fc * m + kc);
        }
    }
    finalize_group(g);
}

static void build_Q8(Group *g) {
    // 0:1, 1:-1, 2:i, 3:-i, 4:j, 5:-j, 6:k, 7:-k
    g->name = "Q8"; g->ord = 8;
    // sign bit = x&1, basis = x>>1 (0=1,1=i,2=j,3=k)
    const int bm[4][4] = {{0,1,2,3},{1,0,3,2},{2,3,0,1},{3,2,1,0}};
    const int bs[4][4] = {{0,0,0,0},{0,1,0,1},{0,1,1,0},{0,0,1,1}};
    for (int a = 0; a < 8; a++)
        for (int b = 0; b < 8; b++) {
            int ba = a>>1, sa = a&1, bb = b>>1, sb = b&1;
            int bc = bm[ba][bb], sc = sa ^ sb ^ bs[ba][bb];
            g->mul[a][b] = (uint8_t)((bc << 1) | sc);
        }
    finalize_group(g);
}

static void build_C6(Group *g) {
    g->name = "C6"; g->ord = 6;
    for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) g->mul[a][b] = (uint8_t)((a + b) % 6);
    finalize_group(g);
}

static inline uint8_t comm(const Group *g, uint8_t x, uint8_t y) {
    return g->mul[g->mul[g->mul[x][y]][g->inv[x]]][g->inv[y]];
}
static inline uint8_t eval_rule3(const Group *g, int rule, uint8_t l, uint8_t c, uint8_t r) {
    switch (rule) {
        case 0: return g->mul[g->mul[l][g->inv[c]]][r];                 // l * c^-1 * r
        case 1: return g->mul[g->mul[l][r]][g->inv[c]];                 // l * r * c^-1
        case 2: return g->mul[comm(g, l, r)][c];                        // [l, r] * c
        case 3: return g->mul[comm(g, l, c)][r];                        // [l, c] * r
        case 4: return g->mul[g->mul[l][c]][g->inv[l]];                 // l * c * l^-1 (left conj)
        case 5: return g->mul[g->mul[l][g->inv[c]]][l];                 // l * c^-1 * l (core quandle)
        case 6: return g->mul[g->mul[g->inv[c]][l]][r];                 // c^-1 * l * r
        case 7: return g->mul[comm(g, l, c)][comm(g, c, r)];            // [l,c] * [c,r]
        case 8: return g->mul[g->mul[l][g->inv[r]]][c];                 // l * r^-1 * c
        case 9: return g->mul[comm(g, l, g->inv[c])][r];                // [l, c^-1] * r
        case 10: return g->mul[g->mul[l][c]][r];                        // l * c * r
        case 11: return g->inv[g->mul[g->mul[l][c]][r]];                // (l * c * r)^-1
        case 12: return g->mul[g->mul[g->mul[l][c]][r]][g->inv[l]];     // l * c * r * l^-1
        case 13: return g->mul[c][comm(g, l, r)];                       // c * [l, r]
    }
    return c;
}
static const char *RNAMES[14] = {
    "l*c^-1*r", "l*r*c^-1", "[l,r]*c", "[l,c]*r", "l*c*l^-1", "l*c^-1*l",
    "c^-1*l*r", "[l,c][c,r]", "l*r^-1*c", "[l,c^-1]*r", "l*c*r", "(l*c*r)^-1",
    "l*c*r*l^-1", "c*[l,r]"
};

static inline uint64_t sm64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static uint64_t hash_state(const uint8_t *s, int L) {
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < L; i++) { h ^= s[i]; h *= 1099511628211ULL; }
    return h;
}

static void step_ring(const Group *g, int rule, int mode, int L, const uint8_t *in, uint8_t *out) {
    if (mode == 0) { // Synchronous
        for (int i = 0; i < L; i++)
            out[i] = eval_rule3(g, rule, in[(i + L - 1) % L], in[i], in[(i + 1) % L]);
    } else if (mode == 1) { // Sequential Gauss-Seidel (0..L-1)
        memcpy(out, in, L);
        for (int i = 0; i < L; i++)
            out[i] = eval_rule3(g, rule, out[(i + L - 1) % L], out[i], out[(i + 1) % L]);
    } else { // Even-then-Odd (valid for even L)
        uint8_t mid[16]; memcpy(mid, in, L);
        for (int i = 0; i < L; i += 2)
            mid[i] = eval_rule3(g, rule, in[(i + L - 1) % L], in[i], in[(i + 1) % L]);
        memcpy(out, mid, L);
        for (int i = 1; i < L; i += 2)
            out[i] = eval_rule3(g, rule, mid[(i + L - 1) % L], mid[i], mid[(i + 1) % L]);
    }
}

int main(void) {
    build_C6(&G[0]);
    build_perm_group(&G[1], "S3", 3, 0);
    build_Q8(&G[2]);
    build_dihedral(&G[3], "D4", 4);
    build_dihedral(&G[4], "D5", 5);
    build_perm_group(&G[5], "A4", 4, 1);
    build_perm_group(&G[6], "S4", 4, 0);
    build_perm_group(&G[7], "A5", 5, 1);

    printf("=== WAVE-4 MINER 1: GROUP-CONJUGATION & COMMUTATOR RING AUTOMATA ===\n");
    // Sweep all 14 rules x 3 modes across all 8 groups on L=4, 5, 6, 7, 8!
    #pragma omp parallel for schedule(dynamic)
    for (int id = 0; id < 14 * 3; id++) {
        int rule = id / 3, mode = id % 3;
        // Collect summary across groups for L=6 (and L=4,5,7,8 for hits!)
        int L = 6;
        int maxP[8] = {0}, maxT[8] = {0}, over[8] = {0}, nP[8] = {0}, mono_inv[8] = {0}, tr_const[8] = {0};
        int pers[8][16];
        for (int gi = 0; gi < 8; gi++) {
            const Group *g = &G[gi];
            uint64_t rng = 0x12345ULL ^ (id * 997ULL) ^ (gi * 31337ULL);
            int trials = 120;
            mono_inv[gi] = 1; // check if ordered ring product g_0*g_1*...*g_{L-1} conjugacy class is conserved!
            for (int k = 0; k < trials; k++) {
                uint8_t s[16], ns[16];
                for (int i = 0; i < L; i++) s[i] = (uint8_t)(sm64(&rng) % g->ord);
                // initial monodromy conjugacy class
                uint8_t p0 = 0; for (int i = 0; i < L; i++) p0 = g->mul[p0][s[i]];
                uint8_t cc0 = g->conj_class[p0];

                uint8_t hist[505][16]; uint64_t hh[505];
                int per = -1, tr = 0;
                for (int t = 0; t < 500; t++) {
                    memcpy(hist[t], s, L); hh[t] = hash_state(s, L);
                    for (int j = 0; j < t; j++) {
                        if (hh[j] == hh[t] && memcmp(hist[j], s, L) == 0) { per = t - j; tr = j; break; }
                    }
                    if (per > 0) break;
                    step_ring(g, rule, mode, L, s, ns);
                    if (t < 3 && mono_inv[gi]) {
                        uint8_t p1 = 0; for (int i = 0; i < L; i++) p1 = g->mul[p1][ns[i]];
                        if (g->conj_class[p1] != cc0) mono_inv[gi] = 0;
                    }
                    memcpy(s, ns, L);
                }
                if (per < 0) over[gi]++;
                else {
                    if (per > maxP[gi]) maxP[gi] = per;
                    if (tr > maxT[gi]) maxT[gi] = tr;
                    int seen = 0; for (int j = 0; j < nP[gi]; j++) if (pers[gi][j] == per) seen = 1;
                    if (!seen && nP[gi] < 16) pers[gi][nP[gi]++] = per;
                }
            }
        }
        // Interesting detectors:
        // (1) SHARP NILPOTENT/SOLVABLE/NON-SOLVABLE CLIFF!
        //     e.g., Q8/D4 or S3/A4/S4 have over==0 & small quantized periods (or maxT>0 universal collapse!),
        //     while A5 (non-solvable!) explodes (over[7] > 20) OR vice versa!
        // (2) UNIVERSAL EXACT PERIOD QUANTIZATION ACROSS ALL GROUPS INCLUDING A5 (over[7]==0 && maxP[7]<=30 && maxP[7]>=2)!
        // (3) NON-TRIVIAL MONODROMY CONJUGACY INVARIANT (mono_inv[7]==1 && rule!=4)!
        // (4) Universal convergence to fixed/low-period with growing transient on non-abelian groups!
        int hit = 0;
        if (over[1]==0 && over[2]==0 && over[3]==0 && over[7] >= 40) hit = 1; // Solvable vs A5 cliff!
        if (over[2]==0 && over[3]==0 && over[1] >= 30) hit = 2;               // Nilpotent vs Metabelian cliff!
        if (over[7]==0 && maxP[7] >= 2 && nP[7] <= 4 && !(maxP[7]==1 && maxT[7]<=1)) hit = 3; // Universal quantized across A5!
        if (mono_inv[7] && rule != 4 && rule != 5) hit = 4;                   // Monodromy conjugacy invariant!
        if (over[7]==0 && maxT[7] >= 4 && maxP[7] <= 12) hit = 5;             // Universal fast collapse on A5!
        if (hit) {
            #pragma omp critical
            {
                const char *mn = (mode==0)?"SYNC":((mode==1)?"GS  ":"EVOD");
                printf("[W4-1 hit=%d] %-11s %s (L=6) | monoA5=%d | ", hit, RNAMES[rule], mn, mono_inv[7]);
                for (int gi = 1; gi < 8; gi++) {
                    printf("%s:", G[gi].name);
                    if (over[gi]) printf("ov%d ", over[gi]);
                    else printf("T%dP%d(%d) ", maxT[gi], maxP[gi], nP[gi]);
                }
                printf("\n");
            }
        }
    }
    return 0;
}
