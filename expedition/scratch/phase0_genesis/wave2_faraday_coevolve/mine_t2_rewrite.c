#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

// Territory 2: Self-Modifying ("Flip-Thue") & Non-Confluent String Rewrite Automata
// 2A: Self-Flipping binary/ternary string rewrite systems (when a rule fires, it reverses u<->v!)
// 2B: Non-confluent binary length-3 semi-Thue systems with hidden invariant strata!
// 2C: Non-confluent length-changing (2->3 and 3->2) systems with unexpected universal boundedness / period quantization!

// ============================================================================
// PART 2A: Self-Flipping Binary 3-bit Rewrite Systems (2 rules on ring/line)
// State: (string of length L, flip_bits for each rule)
// Rule r_k: patA_k -> patB_k (3-bit -> 3-bit). When rule k fires at leftmost match,
// its direction flips (patA_k <-> patB_k)!
// ============================================================================
static inline int apply_flip_thue_line(int L, uint32_t s, int dirs, int a0, int b0, int a1, int b1, uint32_t *ns, int *ndirs) {
    int p0 = (dirs & 1) ? b0 : a0, q0 = (dirs & 1) ? a0 : b0;
    int p1 = (dirs & 2) ? b1 : a1, q1 = (dirs & 2) ? a1 : b1;
    // Find leftmost match of either p0 or p1
    for (int i = 0; i <= L - 3; i++) {
        int w = (s >> i) & 7;
        if (w == p0) {
            *ns = (s & ~(7U << i)) | ((uint32_t)q0 << i);
            *ndirs = dirs ^ 1;
            return 1;
        }
        if (w == p1) {
            *ns = (s & ~(7U << i)) | ((uint32_t)q1 << i);
            *ndirs = dirs ^ 2;
            return 1;
        }
    }
    return 0;
}

static void sweep_2a_flip_thue() {
    printf("=== SWEEP 2A: SELF-FLIPPING 2-RULE BINARY REWRITE SYSTEMS (L=6..10) ===\n");
    // Unordered pairs of distinct 3-bit patterns: 8*7/2 = 28 rules. Pairs of rules: 28*27/2 = 378 systems!
    int rules_a[28], rules_b[28], nr = 0;
    for (int a = 0; a < 8; a++)
        for (int b = a + 1; b < 8; b++) {
            rules_a[nr] = a; rules_b[nr] = b; nr++;
        }

    #pragma omp parallel for schedule(dynamic)
    for (int idx = 0; idx < nr * (nr - 1) / 2; idx++) {
        // decode i < j
        int r0 = 0, rem = idx;
        while (rem >= nr - 1 - r0) { rem -= (nr - 1 - r0); r0++; }
        int r1 = r0 + 1 + rem;
        int a0 = rules_a[r0], b0 = rules_b[r0];
        int a1 = rules_a[r1], b1 = rules_b[r1];

        // Test L=6,7,8,9 exhaustively (starting dirs=0)
        int max_steps[11] = {0}, halts[11] = {0}, cycs[11] = {0};
        int max_per[11] = {0}, min_per[11] = {0}, npers[11] = {0};
        int pers[11][32];
        int skip = 0;

        for (int L = 6; L <= 9; L++) {
            int N = 1 << L;
            min_per[L] = 1000000;
            // visited array per trajectory? Fast: size 4 * N <= 2048!
            int total_st = 4 * N;
            static __thread int stamp[4096];
            static __thread int step_at[4096];
            static __thread int cur_stamp = 0;

            for (int s0 = 0; s0 < N; s0++) {
                cur_stamp++;
                if (cur_stamp > 1000000000) { memset(stamp, 0, sizeof(stamp)); cur_stamp = 1; }
                uint32_t s = s0; int d = 0;
                int t = 0;
                while (1) {
                    int key = (s << 2) | d;
                    if (stamp[key] == cur_stamp) {
                        int per = t - step_at[key];
                        cycs[L]++;
                        if (per > max_per[L]) max_per[L] = per;
                        if (per < min_per[L]) min_per[L] = per;
                        int seen = 0;
                        for (int k = 0; k < npers[L]; k++) if (pers[L][k] == per) { seen = 1; break; }
                        if (!seen && npers[L] < 32) pers[L][npers[L]++] = per;
                        if (t > max_steps[L]) max_steps[L] = t;
                        break;
                    }
                    stamp[key] = cur_stamp;
                    step_at[key] = t;
                    uint32_t ns; int nd;
                    if (!apply_flip_thue_line(L, s, d, a0, b0, a1, b1, &ns, &nd)) {
                        halts[L]++;
                        if (t > max_steps[L]) max_steps[L] = t;
                        break;
                    }
                    s = ns; d = nd; t++;
                }
            }
            if (L == 6 && max_steps[6] < 6 && max_per[6] <= 4) { skip = 1; break; }
        }
        if (skip) continue;

        // Interesting if:
        // (1) Always halts (cycs==0) with superlinear/weird max_steps growth (e.g. max_steps[9] >= 40)
        // (2) High non-trivial period quantization (max_per[9] >= 8 and npers[9] <= 4 and cycs[9] > 100)
        // (3) Almost all states cycle with exact universal period or huge transient!
        int hit = 0;
        if (cycs[6] == 0 && cycs[7] == 0 && cycs[8] == 0 && cycs[9] == 0 && max_steps[9] >= 30) hit = 1;
        if (cycs[9] >= 200 && max_per[9] >= 8 && npers[9] <= 4) hit = 2;
        if (max_steps[9] >= 120) hit = 3;
        if (hit) {
            #pragma omp critical
            {
                printf("[2A hit=%d] (%d<->%d, %d<->%d) | L6:S=%d C=%d Pmax=%d | L7:S=%d C=%d Pmax=%d | L8:S=%d C=%d Pmax=%d | L9:S=%d C=%d P={",
                    hit, a0, b0, a1, b1,
                    max_steps[6], cycs[6], max_per[6],
                    max_steps[7], cycs[7], max_per[7],
                    max_steps[8], cycs[8], max_per[8],
                    max_steps[9], cycs[9]);
                for (int k = 0; k < npers[9] && k < 8; k++) printf("%s%d", k?",":"", pers[9][k]);
                printf("}\n");
            }
        }
    }
}

// ============================================================================
// PART 2B: Non-Confluent Semi-Thue Systems (2 directed rules on {0,1}^*, width 3)
// Compare ALL reachable normal forms (non-confluent!) & leftmost vs rightmost!
// ============================================================================
static void sweep_2b_nonconfluent() {
    printf("\n=== SWEEP 2B: NON-CONFLUENT 2-RULE BINARY SEMI-THUE (HIDDEN INVARIANTS) ===\n");
    // 2 directed rules: a0 -> b0, a1 -> b1 (a0 != b0, a1 != b1, a0 < a1)
    // Total: 8*7 * 7*7 / 2 = 1372 pairs (well, 56*55/2 = 1540 pairs, skipping a0==a1? Actually a0==a1 IS non-confluent!)
    // Let's include a0==a1 too! 56*55/2 = 1540 pairs!
    int ra[56], rb[56], nr = 0;
    for (int a = 0; a < 8; a++)
        for (int b = 0; b < 8; b++)
            if (a != b) { ra[nr] = a; rb[nr] = b; nr++; }

    #pragma omp parallel for schedule(dynamic)
    for (int idx = 0; idx < nr * (nr - 1) / 2; idx++) {
        int r0 = 0, rem = idx;
        while (rem >= nr - 1 - r0) { rem -= (nr - 1 - r0); r0++; }
        int r1 = r0 + 1 + rem;
        int a0 = ra[r0], b0 = rb[r0], a1 = ra[r1], b1 = rb[r1];
        // Skip trivial Hamming-weight monotone rules? Wait - keep them only if something wild happens,
        // actually check non-triviality via non-confluence + unexpected invariant!

        // Test L=7 (128 states) and L=8 (256 states)
        // Build directed graph of all 1-step reductions
        int L = 8, N = 256;
        uint8_t is_nf[256];
        uint8_t reach[256][32]; // bitset of reachable normal forms (256 bits)
        // Actually compute SCC / cycles + leftmost vs rightmost steps!
        int has_cycle = 0;
        int lm_steps[256], rm_steps[256];
        int lm_nf[256], rm_nf[256];
        int lm_cyc = 0, rm_cyc = 0;
        int same_step_diff_nf = 0, diff_nf_cnt = 0;
        int max_lm = 0, max_rm = 0;

        for (int s0 = 0; s0 < N; s0++) {
            // Leftmost-first
            int s = s0, t = 0;
            uint8_t vis[256] = {0};
            while (!vis[s]) {
                vis[s] = 1;
                int moved = 0;
                for (int i = 0; i <= L - 3; i++) {
                    int w = (s >> i) & 7;
                    if (w == a0) { s = (s & ~(7 << i)) | (b0 << i); moved = 1; break; }
                    if (w == a1) { s = (s & ~(7 << i)) | (b1 << i); moved = 1; break; }
                }
                if (!moved) break;
                t++;
            }
            if (vis[s] && t > 0) {
                // Check if actually stuck in cycle vs halted
                int moved = 0;
                for (int i = 0; i <= L - 3; i++) {
                    int w = (s >> i) & 7;
                    if (w == a0 || w == a1) { moved = 1; break; }
                }
                if (moved) { lm_cyc++; lm_steps[s0] = -1; lm_nf[s0] = -1; }
                else { lm_steps[s0] = t; lm_nf[s0] = s; if (t > max_lm) max_lm = t; }
            } else { lm_steps[s0] = t; lm_nf[s0] = s; if (t > max_lm) max_lm = t; }

            // Rightmost-first
            s = s0; t = 0;
            memset(vis, 0, sizeof(vis));
            while (!vis[s]) {
                vis[s] = 1;
                int moved = 0;
                for (int i = L - 3; i >= 0; i--) {
                    int w = (s >> i) & 7;
                    if (w == a0) { s = (s & ~(7 << i)) | (b0 << i); moved = 1; break; }
                    if (w == a1) { s = (s & ~(7 << i)) | (b1 << i); moved = 1; break; }
                }
                if (!moved) break;
                t++;
            }
            int moved = 0;
            for (int i = 0; i <= L - 3; i++) {
                int w = (s >> i) & 7;
                if (w == a0 || w == a1) { moved = 1; break; }
            }
            if (moved) { rm_cyc++; rm_steps[s0] = -1; rm_nf[s0] = -1; }
            else { rm_steps[s0] = t; rm_nf[s0] = s; if (t > max_rm) max_rm = t; }

            if (lm_nf[s0] >= 0 && rm_nf[s0] >= 0 && lm_nf[s0] != rm_nf[s0]) {
                diff_nf_cnt++;
                if (lm_steps[s0] == rm_steps[s0]) same_step_diff_nf++;
            }
        }

        // Miracle detectors:
        // (1) Non-confluent (diff_nf_cnt >= 20), BOTH halt on all 256 words, YET lm_steps == rm_steps on EVERY SINGLE WORD!
        int hit = 0;
        if (lm_cyc == 0 && rm_cyc == 0 && diff_nf_cnt >= 20 && same_step_diff_nf == diff_nf_cnt) {
            // Filter out trivial case where popcount strictly changes by +1 or -1 for both rules!
            int dw0 = __builtin_popcount(b0) - __builtin_popcount(a0);
            int dw1 = __builtin_popcount(b1) - __builtin_popcount(a1);
            if (!(dw0 == dw1 && dw0 != 0)) hit = 1;
        }
        // (2) Extreme asymmetry: leftmost ALWAYS halts, rightmost cycles on >= 50 words (or vice versa), with long transients!
        if (((lm_cyc == 0 && rm_cyc >= 50) || (rm_cyc == 0 && lm_cyc >= 50)) && (max_lm >= 12 || max_rm >= 12)) {
            hit = 2;
        }
        // (3) Both halt everywhere with super-quadratic max_lm >= 45 (on L=8!)
        if (lm_cyc == 0 && rm_cyc == 0 && (max_lm >= 45 || max_rm >= 45)) {
            hit = 3;
        }

        if (hit) {
            // Also check L=10 for confirmation!
            int L2 = 10, N2 = 1024, lm_c2 = 0, rm_c2 = 0, dn2 = 0, ssd2 = 0, ml2 = 0, mr2 = 0;
            for (int s0 = 0; s0 < N2; s0++) {
                int s = s0, t = 0;
                uint8_t vis[1024] = {0};
                while (!vis[s]) {
                    vis[s] = 1; int mv = 0;
                    for (int i = 0; i <= L2 - 3; i++) {
                        int w = (s >> i) & 7;
                        if (w == a0) { s = (s & ~(7 << i)) | (b0 << i); mv = 1; break; }
                        if (w == a1) { s = (s & ~(7 << i)) | (b1 << i); mv = 1; break; }
                    }
                    if (!mv) break;
                    t++;
                }
                int mv = 0; for (int i = 0; i <= L2 - 3; i++) { int w = (s >> i) & 7; if (w == a0 || w == a1) mv = 1; }
                int lnf = mv ? -1 : s, lst = mv ? -1 : t;
                if (mv) lm_c2++; else if (t > ml2) ml2 = t;

                s = s0; t = 0; memset(vis, 0, sizeof(vis));
                while (!vis[s]) {
                    vis[s] = 1; int mv2 = 0;
                    for (int i = L2 - 3; i >= 0; i--) {
                        int w = (s >> i) & 7;
                        if (w == a0) { s = (s & ~(7 << i)) | (b0 << i); mv2 = 1; break; }
                        if (w == a1) { s = (s & ~(7 << i)) | (b1 << i); mv2 = 1; break; }
                    }
                    if (!mv2) break;
                    t++;
                }
                mv = 0; for (int i = 0; i <= L2 - 3; i++) { int w = (s >> i) & 7; if (w == a0 || w == a1) mv = 1; }
                int rnf = mv ? -1 : s, rst = mv ? -1 : t;
                if (mv) rm_c2++; else if (t > mr2) mr2 = t;

                if (lnf >= 0 && rnf >= 0 && lnf != rnf) {
                    dn2++;
                    if (lst == rst) ssd2++;
                }
            }
            if (hit == 1 && (lm_c2 > 0 || rm_c2 > 0 || ssd2 != dn2)) continue;
            if (hit == 2 && !((lm_c2 == 0 && rm_c2 > 0) || (rm_c2 == 0 && lm_c2 > 0))) continue;
            if (hit == 3 && (lm_c2 > 0 || rm_c2 > 0 || (ml2 < 70 && mr2 < 70))) continue;
            #pragma omp critical
            {
                printf("[2B hit=%d] (%d->%d, %d->%d) | L8: lmc=%d rmc=%d diff=%d sameT=%d max=%d/%d | L10: lmc=%d rmc=%d diff=%d sameT=%d max=%d/%d\n",
                    hit, a0, b0, a1, b1, lm_cyc, rm_cyc, diff_nf_cnt, same_step_diff_nf, max_lm, max_rm,
                    lm_c2, rm_c2, dn2, ssd2, ml2, mr2);
            }
        }
    }
}

// ============================================================================
// PART 2C: Length-Changing Binary Semi-Thue (1 growing 2->3 rule + 1 shrinking 3->2 rule!)
// Leftmost-first vs Rightmost-first: hunt for universal boundedness & wild step/period laws!
// ============================================================================
static void sweep_2c_len_changing() {
    printf("\n=== SWEEP 2C: LENGTH-CHANGING BINARY REWRITE (2->3 + 3->2) ===\n");
    // Rule 0: a0 (2-bit, 0..3) -> b0 (3-bit, 0..7)  [4*8 = 32]
    // Rule 1: a1 (3-bit, 0..7) -> b1 (2-bit, 0..3)  [8*4 = 32]
    // Total: 1024 systems!
    #pragma omp parallel for schedule(dynamic)
    for (int id = 0; id < 1024; id++) {
        int a0 = (id >> 8) & 3;
        int b0 = (id >> 5) & 7;
        int a1 = (id >> 2) & 7;
        int b1 = id & 3;
        // Skip trivial inverse pairs where a1==b0 and b1==a0
        if (a1 == b0 && b1 == a0) continue;

        // Test all binary strings of length L=5 (32) and L=6 (64), leftmost-first (at each position check 3->2 first then 2->3, or 2->3 first then 3->2)
        for (int prio = 0; prio < 2; prio++) {
            int max_len_seen = 0, max_t = 0, unbounded = 0, cycs = 0, halts = 0;
            int max_per = 0, npers = 0, pers[32];
            for (int L = 5; L <= 6 && !unbounded; L++) {
                for (int s0 = 0; s0 < (1 << L); s0++) {
                    char buf[64];
                    int len = L;
                    for (int i = 0; i < L; i++) buf[i] = (char)((s0 >> i) & 1);
                    // Track hashes for cycle detection
                    uint64_t hist[405];
                    int t = 0;
                    for (; t < 400; t++) {
                        uint64_t h = (uint64_t)len << 56;
                        for (int i = 0; i < len; i++) h ^= ((uint64_t)buf[i] << (i % 56)) + (uint64_t)(i * 1315423911ULL);
                        // Exact short check: store length and bits if len<=55
                        if (len <= 55) {
                            h = ((uint64_t)len << 56);
                            for (int i = 0; i < len; i++) if (buf[i]) h |= (1ULL << i);
                        }
                        int found = -1;
                        for (int k = 0; k < t; k++) if (hist[k] == h) { found = k; break; }
                        if (found >= 0) {
                            int per = t - found;
                            cycs++;
                            if (per > max_per) max_per = per;
                            int seen = 0;
                            for (int k = 0; k < npers; k++) if (pers[k] == per) { seen = 1; break; }
                            if (!seen && npers < 32) pers[npers++] = per;
                            break;
                        }
                        hist[t] = h;
                        if (len > max_len_seen) max_len_seen = len;
                        if (len >= 40) { unbounded = 1; break; }

                        int moved = 0;
                        for (int i = 0; i < len && !moved; i++) {
                            if (prio == 0) {
                                // 3->2 first at pos i, then 2->3 at pos i
                                if (i + 3 <= len) {
                                    int w3 = buf[i] | (buf[i+1]<<1) | (buf[i+2]<<2);
                                    if (w3 == a1) {
                                        buf[i] = b1 & 1; buf[i+1] = (b1 >> 1) & 1;
                                        memmove(buf + i + 2, buf + i + 3, len - i - 3);
                                        len--; moved = 1; break;
                                    }
                                }
                                if (i + 2 <= len) {
                                    int w2 = buf[i] | (buf[i+1]<<1);
                                    if (w2 == a0) {
                                        memmove(buf + i + 3, buf + i + 2, len - i - 2);
                                        buf[i] = b0 & 1; buf[i+1] = (b0 >> 1) & 1; buf[i+2] = (b0 >> 2) & 1;
                                        len++; moved = 1; break;
                                    }
                                }
                            } else {
                                // 2->3 first
                                if (i + 2 <= len) {
                                    int w2 = buf[i] | (buf[i+1]<<1);
                                    if (w2 == a0) {
                                        memmove(buf + i + 3, buf + i + 2, len - i - 2);
                                        buf[i] = b0 & 1; buf[i+1] = (b0 >> 1) & 1; buf[i+2] = (b0 >> 2) & 1;
                                        len++; moved = 1; break;
                                    }
                                }
                                if (i + 3 <= len) {
                                    int w3 = buf[i] | (buf[i+1]<<1) | (buf[i+2]<<2);
                                    if (w3 == a1) {
                                        buf[i] = b1 & 1; buf[i+1] = (b1 >> 1) & 1;
                                        memmove(buf + i + 2, buf + i + 3, len - i - 3);
                                        len--; moved = 1; break;
                                    }
                                }
                            }
                        }
                        if (!moved) { halts++; break; }
                    }
                    if (t == 400) { unbounded = 1; break; }
                    if (t > max_t) max_t = t;
                }
            }
            // Interesting if bounded for ALL 96 strings, AND non-trivial growth+shrinkage (max_t >= 25 or max_per >= 6)!
            if (!unbounded && (max_t >= 35 || (cycs >= 20 && max_per >= 6 && npers <= 5))) {
                #pragma omp critical
                {
                    printf("[2C p=%d] (%d->%d, %d->%d) | maxL=%d maxT=%d H=%d C=%d Pmax=%d P={",
                        prio, a0, b0, a1, b1, max_len_seen, max_t, halts, cycs, max_per);
                    for (int k = 0; k < npers && k < 8; k++) printf("%s%d", k?",":"", pers[k]);
                    printf("}\n");
                }
            }
        }
    }
}

int main() {
    sweep_2a_flip_thue();
    sweep_2b_nonconfluent();
    sweep_2c_len_changing();
    return 0;
}
