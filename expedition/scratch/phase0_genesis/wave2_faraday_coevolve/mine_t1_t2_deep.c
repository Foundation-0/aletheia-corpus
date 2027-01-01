#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

// Wave-2 Deep Miner for Territories 1 & 2:
// 1C: Co-evolving Signed Graphs A_ij in {-1,+1} + vertex states s_i in {-1,+1}
//     coupled via TRIANGLE BALANCE (sum_k A_ik A_kj) and endpoint spins!
// 1D: Co-evolving Oriented Graphs on SPARSE host graphs (Cycles C_n, 2D Tori, Petersen, 3-regular!)
// 2D: Non-confluent 3-symbol width-2 Semi-Thue systems (ab -> cd) on {0,1,2}^*
// 2E: Non-erasing Binary Tree Combinator / Labeled Tamari Rewrite Automata (size-preserving & weakly growing)
// 2F: Cyclic 3-Rule Self-Modifying String Rewriters (rule rotates a->b->c->a on fire!)

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

// ============================================================================
// PART 1C: Co-evolving Signed Complete Graphs with Triangle-Balance Coupling
// A_ij in {-1,+1} (symmetric), s_i in {-1,+1}
// Vertex update: h_i = sum_j A_ij s_j
// Edge update: T_ij = sum_{k != i,j} A_ik A_kj (triangle frustration field!)
//              E_ij = s_i * s_j (Hebbian field!)
//              A'_ij = f(A_ij, E_ij, T_ij)
// ============================================================================
static inline uint64_t step_signed_tri(int n, uint64_t st, int vrule, int erule, int mode) {
    int s[10], A[10][10];
    for (int i = 0; i < n; i++) s[i] = ((st >> i) & 1) ? 1 : -1;
    uint64_t em = st >> n;
    int idx = 0;
    for (int i = 0; i < n; i++) {
        A[i][i] = 0;
        for (int j = i + 1; j < n; j++) {
            int v = ((em >> idx) & 1) ? 1 : -1;
            A[i][j] = A[j][i] = v;
            idx++;
        }
    }
    int ns[10];
    for (int i = 0; i < n; i++) {
        int h = 0, pos = 0;
        for (int j = 0; j < n; j++) if (j != i) { h += A[i][j] * s[j]; if (A[i][j] > 0) pos++; }
        switch (vrule) {
            case 0: ns[i] = (h > 0) ? 1 : ((h < 0) ? -1 : s[i]); break; // signed majority
            case 1: ns[i] = (h < 0) ? 1 : ((h > 0) ? -1 : s[i]); break; // signed minority
            case 2: ns[i] = (h > 0) ? -s[i] : s[i]; break;              // flip if h>0
            case 3: ns[i] = (h * s[i] < 0) ? -s[i] : s[i]; break;       // same as majority (with tie keep)
            case 4: ns[i] = (h * s[i] > 0) ? -s[i] : s[i]; break;       // flip if aligned
            case 5: ns[i] = (pos > (n-1)/2) ? -s[i] : s[i]; break;      // flip if mostly + edges
        }
    }
    int *su = (mode == 0) ? s : ns;
    uint64_t nem = 0;
    idx = 0;
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            int T = 0;
            for (int k = 0; k < n; k++) if (k != i && k != j) T += A[i][k] * A[k][j];
            int E = su[i] * su[j];
            int a = A[i][j];
            int na = a;
            switch (erule) {
                case 0: na = (T + E > 0) ? 1 : ((T + E < 0) ? -1 : a); break;
                case 1: na = (T - E > 0) ? 1 : ((T - E < 0) ? -1 : a); break;
                case 2: na = (T + 2*E > 0) ? 1 : ((T + 2*E < 0) ? -1 : a); break;
                case 3: na = (T - 2*E > 0) ? 1 : ((T - 2*E < 0) ? -1 : a); break;
                case 4: na = (a * T < 0 && E > 0) ? -a : a; break;
                case 5: na = (a * T < 0 || E < 0) ? -a : a; break;
                case 6: na = (a * (T + E) < 0) ? -a : a; break;
                case 7: na = (a * T * E < 0) ? -a : a; break; // flip if triangle*hebbian disagrees with edge
                case 8: na = (T * E > 0) ? 1 : ((T * E < 0) ? -1 : a); break;
                case 9: na = (T * E < 0) ? 1 : ((T * E > 0) ? -1 : a); break;
                case 10: na = (T == 0) ? E : ((T > 0) ? -E : E); break;
                case 11: na = (a * T > 0) ? E : -E; break;
                case 12: na = (a * E < 0) ? ((T > 0) ? 1 : ((T < 0) ? -1 : -a)) : a; break;
                case 13: na = (a * T < 0) ? -E : a; break;
                case 14: na = (T + a * E > 0) ? 1 : ((T + a * E < 0) ? -1 : -a); break;
                case 15: na = (T - a * E > 0) ? 1 : ((T - a * E < 0) ? -1 : -a); break;
            }
            if (na > 0) nem |= (1ULL << idx);
            idx++;
        }
    }
    uint64_t nsm = 0;
    for (int i = 0; i < n; i++) if (ns[i] > 0) nsm |= (1ULL << i);
    return (nem << n) | nsm;
}

static int count_frustrated_tri(int n, uint64_t st) {
    int A[10][10], idx = 0;
    uint64_t em = st >> n;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) {
            int v = ((em >> idx) & 1) ? 1 : -1;
            A[i][j] = A[j][i] = v;
            idx++;
        }
    int frust = 0;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            for (int k = j + 1; k < n; k++)
                if (A[i][j] * A[j][k] * A[k][i] < 0) frust++;
    return frust;
}

static void sweep_1c_signed_tri() {
    printf("=== SWEEP 1C: CO-EVOLVING SIGNED TRIANGLE-COUPLED GRAPHS (K_4..K_8) ===\n");
    #pragma omp parallel for schedule(dynamic)
    for (int id = 0; id < 6 * 16 * 2; id++) {
        int vr = id / 32, er = (id / 2) % 16, md = id % 2;
        if (vr == 3) continue; // dup of 0
        int ok = 1;
        int maxT[9] = {0}, minP[9] = {0}, maxP[9] = {0}, nP[9] = {0}, bal[9] = {0}, ea[9] = {0};
        int pers[9][16];
        for (int n = 4; n <= 8; n++) {
            minP[n] = 999999;
            int bits = n + n*(n-1)/2;
            uint64_t mask = (bits == 64) ? ~0ULL : ((1ULL << bits) - 1);
            int trials = (n == 4) ? 1024 : 200;
            uint64_t rng = 0x55551234ULL ^ (id * 99991ULL) ^ (n * 17ULL);
            for (int k = 0; k < trials; k++) {
                uint64_t cur = (n == 4) ? (uint64_t)k : (splitmix64(&rng) & mask);
                uint64_t tort = cur, hare = step_signed_tri(n, cur, vr, er, md);
                int pw = 1, lam = 1;
                while (tort != hare && lam < 1500) {
                    if (pw == lam) { tort = hare; pw *= 2; lam = 0; }
                    hare = step_signed_tri(n, hare, vr, er, md);
                    lam++;
                }
                if (tort != hare) { ok = 0; break; }
                int tr = 0; tort = cur; hare = cur;
                for (int i = 0; i < lam; i++) hare = step_signed_tri(n, hare, vr, er, md);
                while (tort != hare) { tort = step_signed_tri(n, tort, vr, er, md); hare = step_signed_tri(n, hare, vr, er, md); tr++; }
                if (tr > maxT[n]) maxT[n] = tr;
                if (lam > maxP[n]) maxP[n] = lam;
                if (lam < minP[n]) minP[n] = lam;
                int seen = 0; for (int i = 0; i < nP[n]; i++) if (pers[n][i] == lam) seen = 1;
                if (!seen && nP[n] < 16) pers[n][nP[n]++] = lam;
                if (count_frustrated_tri(n, tort) == 0) bal[n]++;
                if ((step_signed_tri(n, tort, vr, er, md) >> n) != (tort >> n)) ea[n]++;
            }
            if (!ok) break;
        }
        if (!ok) continue;
        // Interesting:
        // (1) Universal structural balance (bal == trials across K4..K8) with non-trivial transient or active edges!
        // (2) High quantized period >= 3 across K4..K8 with active edges and <= 4 distinct periods
        int hit = 0;
        if (bal[4] == 1024 && bal[5] == 200 && bal[6] == 200 && bal[7] == 200 && bal[8] == 200 && maxT[8] >= 4) hit = 1;
        if (ea[8] > 50 && maxP[8] >= 3 && nP[6] <= 4 && nP[7] <= 4 && nP[8] <= 4) hit = 2;
        if (maxT[8] >= 20 && maxP[8] <= 4) hit = 3;
        if (hit) {
            #pragma omp critical
            {
                printf("[1C hit=%d] v=%d e=%d m=%d | K5:T=%d Pmax=%d bal=%d | K6:T=%d Pmax=%d | K7:T=%d Pmax=%d | K8:T=%d ea=%d bal=%d P={",
                    hit, vr, er, md, maxT[5], maxP[5], bal[5], maxT[6], maxP[6], maxT[7], maxP[7], maxT[8], ea[8], bal[8]);
                for (int i = 0; i < nP[8] && i < 8; i++) printf("%s%d", i?",":"", pers[8][i]);
                printf("}\n");
            }
        }
    }
}

// ============================================================================
// PART 2D: Non-Confluent 3-Symbol Width-2 Semi-Thue Systems on {0,1,2}^*
// 2 rules: a0 b0 -> c0 d0, a1 b1 -> c1 d1 (length-preserving, 9*8 = 72 rules)
// Test ALL 72*71/2 = 2556 pairs on {0,1,2}^5 (243) and {0,1,2}^6 (729)!
// Hunt for:
//  (1) Non-confluent (multiple distinct normal forms!), yet ALL normal forms of any word w
//      have IDENTICAL step count, OR identical symbol counts despite rules NOT preserving counts,
//      OR #normal forms is quantized, OR huge non-trivial max step count!
//  (2) Extreme leftmost-halts vs rightmost-cycles asymmetry with superlinear step growth!
//  (3) Universal cycle period quantization on circular rings {0,1,2}^L!
// ============================================================================
static inline int get_t(int s, int pos) {
    static const int P3[8] = {1, 3, 9, 27, 81, 243, 729, 2187};
    return (s / P3[pos]) % 3;
}
static inline int set2_t(int s, int pos, int oldv, int newv) {
    static const int P3[8] = {1, 3, 9, 27, 81, 243, 729, 2187};
    return s + (newv - oldv) * P3[pos];
}

static void sweep_2d_ternary_semithue() {
    printf("\n=== SWEEP 2D: 3-SYMBOL WIDTH-2 SEMI-THUE SYSTEMS ({0,1,2}^6) ===\n");
    int ra[72], rb[72], nr = 0;
    for (int a = 0; a < 9; a++)
        for (int b = 0; b < 9; b++)
            if (a != b) { ra[nr] = a; rb[nr] = b; nr++; }

    static const int P3[8] = {1, 3, 9, 27, 81, 243, 729, 2187};
    #pragma omp parallel for schedule(dynamic)
    for (int idx = 0; idx < nr * (nr - 1) / 2; idx++) {
        int r0 = 0, rem = idx;
        while (rem >= nr - 1 - r0) { rem -= (nr - 1 - r0); r0++; }
        int r1 = r0 + 1 + rem;
        int a0 = ra[r0], b0 = rb[r0], a1 = ra[r1], b1 = rb[r1];
        // Symmetry break: require min symbol in a0 is 0
        if (a0 / 3 != 0 && a0 % 3 != 0) continue;

        int L = 6, N = 729;
        int lm_c = 0, rm_c = 0, max_lm = 0, max_rm = 0, diff_nf = 0, same_t = 0;
        int sum_eq_diff = 0;
        for (int s0 = 0; s0 < N; s0++) {
            uint8_t vis[729] = {0};
            int s = s0, t = 0;
            while (!vis[s]) {
                vis[s] = 1; int mv = 0;
                for (int i = 0; i <= L - 2; i++) {
                    int d0 = (s / P3[i]) % 3, d1 = (s / P3[i+1]) % 3;
                    int w = d0 + 3 * d1;
                    if (w == a0) { s += (b0 - a0) * P3[i]; mv = 1; break; }
                    if (w == a1) { s += (b1 - a1) * P3[i]; mv = 1; break; }
                }
                if (!mv) break;
                t++;
            }
            int mv = 0;
            for (int i = 0; i <= L - 2; i++) { int w = ((s/P3[i])%3) + 3*((s/P3[i+1])%3); if (w==a0||w==a1) { mv=1; break; } }
            int lnf = mv ? -1 : s, lt = mv ? -1 : t;
            if (mv) lm_c++; else if (t > max_lm) max_lm = t;

            memset(vis, 0, sizeof(vis));
            s = s0; t = 0;
            while (!vis[s]) {
                vis[s] = 1; int mv2 = 0;
                for (int i = L - 2; i >= 0; i--) {
                    int d0 = (s / P3[i]) % 3, d1 = (s / P3[i+1]) % 3;
                    int w = d0 + 3 * d1;
                    if (w == a0) { s += (b0 - a0) * P3[i]; mv2 = 1; break; }
                    if (w == a1) { s += (b1 - a1) * P3[i]; mv2 = 1; break; }
                }
                if (!mv2) break;
                t++;
            }
            mv = 0;
            for (int i = 0; i <= L - 2; i++) { int w = ((s/P3[i])%3) + 3*((s/P3[i+1])%3); if (w==a0||w==a1) { mv=1; break; } }
            int rnf = mv ? -1 : s, rt = mv ? -1 : t;
            if (mv) rm_c++; else if (t > max_rm) max_rm = t;

            if (lnf >= 0 && rnf >= 0 && lnf != rnf) {
                diff_nf++;
                if (lt == rt) same_t++;
            }
        }
        int hit = 0;
        // (1) Both halt everywhere, non-confluent, max steps >= 25 (super-quadratic on L=6!)
        if (lm_c == 0 && rm_c == 0 && (max_lm >= 25 || max_rm >= 25)) hit = 1;
        // (2) Non-confluent, both halt everywhere, lm_steps == rm_steps on ALL diff words, AND max_lm >= 10!
        if (lm_c == 0 && rm_c == 0 && diff_nf >= 30 && same_t == diff_nf && max_lm >= 10) hit = 2;
        // (3) Extreme asymmetry (one halts on all 729, other cycles on >= 300) AND max steps >= 20
        if (((lm_c == 0 && rm_c >= 300) || (rm_c == 0 && lm_c >= 300)) && (max_lm >= 20 || max_rm >= 20)) hit = 3;
        if (hit) {
            #pragma omp critical
            {
                printf("[2D hit=%d] (%d%d->%d%d, %d%d->%d%d) | lmc=%d rmc=%d diff=%d sameT=%d max=%d/%d\n",
                    hit, a0%3, a0/3, b0%3, b0/3, a1%3, a1/3, b1%3, b1/3,
                    lm_c, rm_c, diff_nf, same_t, max_lm, max_rm);
            }
        }
    }
}

// ============================================================================
// PART 2F: Cyclic 3-State Self-Modifying Binary Rewrite Automata!
// A single active rule mutates through a 3-cycle of 3-bit patterns:
//   stage 0: P -> Q, stage 1: Q -> R, stage 2: R -> P (or 2 independent 3-cycles!)
// Wait: even wilder! A single 2-bit rule with a 3-state cyclic target on {0,1}^L,
// OR a 3-bit rule that upon firing mutates BOTH the tape AND its own pattern by XORing with a mask!
// ============================================================================
static void sweep_2f_selfmod_xor() {
    printf("\n=== SWEEP 2F: SELF-MODIFYING RULE-MUTATING BINARY AUTOMATA ===\n");
    // State = (string s of length L, active 3-bit LHS p, active 3-bit RHS q)
    // Start with (s, p0, q0). At each step, find leftmost occurrence of p in s, replace with q,
    // AND mutate rule: (p, q) -> (q, p ^ mask)  [or (q, (q + c) & 7)]!
    // Wait: (p, q) -> (p ^ m1, q ^ m2) is periodic in rule-space, whereas (p, q) -> (q, (p ^ q) ^ m)
    // OR rule mutates DEPENDING ON THE NEIGHBORING BIT next to the match!!
    // OMG!! CONTEXT-MUTATING SELF-MODIFYING REWRITE AUTOMATON:
    //   Find leftmost match of 2-bit pattern `p` in s at pos i. Replace s[i..i+1] with `q`.
    //   Look at the bit `c` just right of the match (s[(i+2)%L]), and mutate (p, q) based on c!
    //   e.g. if c==0: (p, q) -> (q, p^m0); if c==1: (p, q) -> (q, p^m1)!
    // Let's sweep 3-cycle rule mutation on 3-bit patterns first (p -> q -> r -> p) on a RING of length L!
    int cnt = 0;
    #pragma omp parallel for schedule(dynamic)
    for (int p = 0; p < 8; p++) {
        for (int q = 0; q < 8; q++) if (q != p) {
            for (int r = 0; r < 8; r++) if (r != p && r != q) {
                int pat[3] = {p, q, r};
                // Test on line L=6,7,8,9! At step t, active rule is pat[st] -> pat[(st+1)%3];
                // find leftmost occurrence of pat[st] in s; replace with pat[(st+1)%3] and st=(st+1)%3.
                int maxT[10] = {0}, cyc[10] = {0}, maxP[10] = {0}, nP[10] = {0};
                int pers[10][16];
                int ok = 1;
                for (int L = 6; L <= 9; L++) {
                    int N = 1 << L;
                    static __thread int stamp[4096], st_t[4096], cur_s = 0;
                    for (int s0 = 0; s0 < N; s0++) {
                        cur_s++;
                        if (cur_s > 1000000000) { memset(stamp, 0, sizeof(stamp)); cur_s = 1; }
                        uint32_t s = s0; int st = 0, t = 0;
                        while (1) {
                            int key = (s << 2) | st;
                            if (stamp[key] == cur_s) {
                                int per = t - st_t[key];
                                cyc[L]++;
                                if (per > maxP[L]) maxP[L] = per;
                                int seen = 0; for (int k = 0; k < nP[L]; k++) if (pers[L][k] == per) seen = 1;
                                if (!seen && nP[L] < 16) pers[L][nP[L]++] = per;
                                if (t > maxT[L]) maxT[L] = t;
                                break;
                            }
                            stamp[key] = cur_s; st_t[key] = t;
                            int lhs = pat[st], rhs = pat[(st + 1) % 3];
                            int mv = 0;
                            for (int i = 0; i <= L - 3; i++) {
                                if (((s >> i) & 7) == (uint32_t)lhs) {
                                    s = (s & ~(7U << i)) | ((uint32_t)rhs << i);
                                    st = (st + 1) % 3;
                                    mv = 1; break;
                                }
                            }
                            if (!mv) { if (t > maxT[L]) maxT[L] = t; break; }
                            t++;
                        }
                    }
                }
                // Interesting if universal termination with high maxT, OR high quantized cycle periods >= 9!
                int hit = 0;
                if (cyc[6] == 0 && cyc[7] == 0 && cyc[8] == 0 && cyc[9] == 0 && maxT[9] >= 20) hit = 1;
                if (cyc[9] >= 100 && maxP[9] >= 9 && nP[9] <= 4) hit = 2;
                if (maxT[9] >= 60) hit = 3;
                if (hit) {
                    #pragma omp critical
                    {
                        printf("[2F hit=%d] (%d->%d->%d) | L6:T=%d C=%d Pmax=%d | L8:T=%d C=%d Pmax=%d | L9:T=%d C=%d P={",
                            hit, p, q, r, maxT[6], cyc[6], maxP[6], maxT[8], cyc[8], maxP[8], maxT[9], cyc[9]);
                        for (int k = 0; k < nP[9] && k < 8; k++) printf("%s%d", k?",":"", pers[9][k]);
                        printf("}\n");
                    }
                }
            }
        }
    }
}

int main() {
    sweep_1c_signed_tri();
    sweep_2d_ternary_semithue();
    sweep_2f_selfmod_xor();
    return 0;
}
