#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

// Territory 1: Co-evolving Graph-State Systems Miner
// 1A: Co-evolving Oriented Graphs (Tournaments on K_n & general graphs) + vertex states s in {0,1}
// 1B: Co-evolving Undirected Graphs A_ij in {0,1} + vertex states s in {0,1}
// 1C: Co-evolving Signed Graphs A_ij in {-1,+1} + vertex states s in {-1,+1} with triangle coupling

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

// ============================================================================
// PART 1A: Co-evolving Tournaments on K_n (n up to 8)
// State: s_mask (n bits) + edge orientation mask e_mask (n*(n-1)/2 bits)
// Bit k for (i<j): 1 means i->j, 0 means j->i.
// ============================================================================
static inline uint64_t step_tourn(int n, uint64_t st, int vrule, int erule, int mode) {
    uint32_t s = (uint32_t)(st & ((1ULL << n) - 1));
    uint64_t e = st >> n;

    int in0[10] = {0}, in1[10] = {0}, out0[10] = {0}, out1[10] = {0};
    int idx = 0;
    for (int i = 0; i < n; i++) {
        int si = (s >> i) & 1;
        for (int j = i + 1; j < n; j++) {
            int sj = (s >> j) & 1;
            int dir = (int)((e >> idx) & 1); // 1: i->j, 0: j->i
            if (dir) {
                if (sj) out1[i]++; else out0[i]++;
                if (si) in1[j]++; else in0[j]++;
            } else {
                if (si) out1[j]++; else out0[j]++;
                if (sj) in1[i]++; else in0[i]++;
            }
            idx++;
        }
    }

    // Vertex update
    uint32_t ns = 0;
    for (int i = 0; i < n; i++) {
        int si = (s >> i) & 1;
        int nsi = si;
        int in_deg = in0[i] + in1[i];
        int out_deg = out0[i] + out1[i];
        int sgn_sum = (out1[i] - out0[i]) - (in1[i] - in0[i]); // sum_j A_ij (2s_j-1)
        int flow_bal = (in1[i] + out0[i]) - (in0[i] + out1[i]);
        switch (vrule) {
            case 0: nsi = (in1[i] > in0[i]) ? 1 : ((in1[i] < in0[i]) ? 0 : si); break; // in-majority
            case 1: nsi = (in1[i] < in0[i]) ? 1 : ((in1[i] > in0[i]) ? 0 : si); break; // in-minority
            case 2: nsi = (out1[i] > out0[i]) ? 1 : ((out1[i] < out0[i]) ? 0 : si); break; // out-majority
            case 3: nsi = (out1[i] < out0[i]) ? 1 : ((out1[i] > out0[i]) ? 0 : si); break; // out-minority
            case 4: nsi = (in1[i] >= in0[i]) ? 1 : 0; break;
            case 5: nsi = (out1[i] >= out0[i]) ? 1 : 0; break;
            case 6: nsi = (in1[i] & 1); break; // in1 parity
            case 7: nsi = (out1[i] & 1); break; // out1 parity
            case 8: nsi = si ^ (in1[i] & 1); break; // toggle on odd in1
            case 9: nsi = si ^ (out1[i] & 1); break; // toggle on odd out1
            case 10: nsi = (in_deg > out_deg) ? 1 : ((in_deg < out_deg) ? 0 : si); break; // pure score majority
            case 11: nsi = (in_deg > out_deg) ? (si ^ 1) : si; break; // toggle if sink-biased
            case 12: nsi = (sgn_sum > 0) ? 1 : ((sgn_sum < 0) ? 0 : si); break; // skew-signed majority
            case 13: nsi = (sgn_sum > 0) ? (si ^ 1) : si; break; // skew-signed toggle
            case 14: nsi = (flow_bal > 0) ? 1 : ((flow_bal < 0) ? 0 : si); break; // flow-balance majority
            case 15: nsi = (in1[i] > out1[i]) ? 1 : ((in1[i] < out1[i]) ? 0 : si); break; // 1-flux majority
            case 16: nsi = (in1[i] > 0 && out1[i] == 0) ? 0 : ((in1[i] > 0) ? 1 : 0); break;
            case 17: nsi = (in1[i] > out0[i]) ? 1 : 0; break;
            case 18: nsi = ((in1[i] + out0[i]) & 1); break;
            case 19: nsi = (in_deg & 1) ^ si; break; // toggle on odd in-degree
        }
        if (nsi) ns |= (1U << i);
    }

    // Edge orientation flip rule: erule is 4-bit mask indexed by (tail_s << 1) | head_s
    // mode 0: synchronous (use old s); mode 1: Gauss-Seidel (use ns)
    uint32_t su = (mode == 0) ? s : ns;
    uint64_t ne = e;
    idx = 0;
    for (int i = 0; i < n; i++) {
        int si = (su >> i) & 1;
        for (int j = i + 1; j < n; j++) {
            int sj = (su >> j) & 1;
            int dir = (int)((e >> idx) & 1);
            int tail_s = dir ? si : sj;
            int head_s = dir ? sj : si;
            int pat = (tail_s << 1) | head_s;
            if ((erule >> pat) & 1) {
                ne ^= (1ULL << idx);
            }
            idx++;
        }
    }
    return (ne << n) | ns;
}

typedef struct {
    int max_trans;
    int max_per;
    int min_per;
    int distinct_pers;
    int pers[32];
    int edge_active_cycles; // cycles where edges actually change
    int v_active_cycles;    // cycles where vertices actually change
    int trans_frozen;       // how many end in transitive tournament (0 3-cycles)
    int reg_frozen;         // how many end in regular/near-regular tournament
    int non_const_v;        // cycles where vertices are not all-0 or all-1
} Stats;

static int count_3cycles(int n, uint64_t e) {
    int outdeg[10] = {0};
    int idx = 0;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) {
            if ((e >> idx) & 1) outdeg[i]++; else outdeg[j]++;
            idx++;
        }
    // In a tournament, #3-cycles = C(n,3) - sum C(outdeg[i], 2)
    int tot = n * (n - 1) * (n - 2) / 6;
    for (int i = 0; i < n; i++) tot -= outdeg[i] * (outdeg[i] - 1) / 2;
    return tot;
}

static void eval_tourn(int n, int vrule, int erule, int mode, int samples, Stats *out) {
    memset(out, 0, sizeof(*out));
    out->min_per = 1000000;
    int max_steps = 4000;
    uint64_t hist[4005];
    uint64_t rng = 0x123456789abcdefULL ^ ((uint64_t)n << 32) ^ ((uint64_t)vrule << 16) ^ (erule << 4) ^ mode;
    int total_bits = n + n * (n - 1) / 2;
    uint64_t mask = (total_bits == 64) ? ~0ULL : ((1ULL << total_bits) - 1);
    int exhaustive = (total_bits <= 11 && samples == 0);
    int count = exhaustive ? (1 << total_bits) : samples;

    for (int k = 0; k < count; k++) {
        uint64_t cur = exhaustive ? (uint64_t)k : (splitmix64(&rng) & mask);
        int per = 0, trans = 0;
        // Brent's cycle detection
        uint64_t tort = cur, hare = step_tourn(n, cur, vrule, erule, mode);
        int power = 1, lam = 1;
        while (tort != hare && lam < max_steps) {
            if (power == lam) { tort = hare; power *= 2; lam = 0; }
            hare = step_tourn(n, hare, vrule, erule, mode);
            lam++;
        }
        if (tort != hare) { out->max_per = -1; return; }
        per = lam;
        tort = cur; hare = cur;
        for (int i = 0; i < per; i++) hare = step_tourn(n, hare, vrule, erule, mode);
        while (tort != hare) {
            tort = step_tourn(n, tort, vrule, erule, mode);
            hare = step_tourn(n, hare, vrule, erule, mode);
            trans++;
        }
        if (trans > out->max_trans) out->max_trans = trans;
        if (per > out->max_per) out->max_per = per;
        if (per < out->min_per) out->min_per = per;
        int seen = 0;
        for (int i = 0; i < out->distinct_pers; i++) if (out->pers[i] == per) { seen = 1; break; }
        if (!seen && out->distinct_pers < 32) out->pers[out->distinct_pers++] = per;

        // Check cycle properties
        uint64_t c0 = tort;
        uint32_t s0 = (uint32_t)(c0 & ((1ULL << n) - 1));
        uint64_t e0 = c0 >> n;
        int e_chg = 0, v_chg = 0, v_nontriv = 0;
        uint64_t tmp = c0;
        for (int i = 0; i < per && i < 200; i++) {
            uint32_t si = (uint32_t)(tmp & ((1ULL << n) - 1));
            uint64_t ei = tmp >> n;
            if (ei != e0) e_chg = 1;
            if (si != s0) v_chg = 1;
            if (si != 0 && si != ((1U << n) - 1)) v_nontriv = 1;
            tmp = step_tourn(n, tmp, vrule, erule, mode);
        }
        if (e_chg) out->edge_active_cycles++;
        if (v_chg) out->v_active_cycles++;
        if (v_nontriv) out->non_const_v++;
        if (count_3cycles(n, e0) == 0) out->trans_frozen++;
    }
}

// ============================================================================
// PART 1B: Co-evolving Undirected Graphs A_ij in {0,1} + vertex states s in {0,1}
// ============================================================================
static inline uint64_t step_undir(int n, uint64_t st, int vrule, int erule, int mode) {
    uint32_t s = (uint32_t)(st & ((1ULL << n) - 1));
    uint64_t e = st >> n;
    int deg1[10] = {0}, deg0[10] = {0};
    int idx = 0;
    for (int i = 0; i < n; i++) {
        int si = (s >> i) & 1;
        for (int j = i + 1; j < n; j++) {
            int sj = (s >> j) & 1;
            if ((e >> idx) & 1) {
                if (sj) deg1[i]++; else deg0[i]++;
                if (si) deg1[j]++; else deg0[j]++;
            }
            idx++;
        }
    }
    uint32_t ns = 0;
    for (int i = 0; i < n; i++) {
        int si = (s >> i) & 1;
        int nsi = si;
        int d = deg0[i] + deg1[i];
        switch (vrule) {
            case 0: nsi = (deg1[i] > deg0[i]) ? 1 : ((deg1[i] < deg0[i]) ? 0 : si); break; // majority
            case 1: nsi = (deg1[i] < deg0[i]) ? 1 : ((deg1[i] > deg0[i]) ? 0 : si); break; // minority
            case 2: nsi = (deg1[i] > deg0[i]) ? 1 : 0; break;
            case 3: nsi = (deg1[i] >= deg0[i] && d > 0) ? 1 : 0; break;
            case 4: nsi = (deg1[i] & 1); break; // XOR neighbors
            case 5: nsi = si ^ (deg1[i] & 1); break; // XOR self+neighbors
            case 6: nsi = (d & 1) ^ si; break; // toggle on odd degree
            case 7: nsi = (deg1[i] == 1) ? 1 : 0; break;
            case 8: nsi = (deg1[i] >= 2) ? 1 : 0; break;
            case 9: nsi = (deg1[i] > deg0[i]) ? (si ^ 1) : si; break; // toggle on majority-1
            case 10: nsi = (deg0[i] > deg1[i]) ? (si ^ 1) : si; break;
            case 11: nsi = ((deg1[i] == deg0[i]) && d > 0) ? (si ^ 1) : ((deg1[i] > deg0[i]) ? 1 : 0); break;
        }
        if (nsi) ns |= (1U << i);
    }
    // erule: 6-bit LUT indexed by (edge_present << 2) | (si + sj)  -- wait si+sj in {0,1,2} -> 6 bits:
    // bit 0..2 for e=0 and sum=0,1,2; bit 3..5 for e=1 and sum=0,1,2
    uint32_t su = (mode == 0) ? s : ns;
    uint64_t ne = 0;
    idx = 0;
    for (int i = 0; i < n; i++) {
        int si = (su >> i) & 1;
        for (int j = i + 1; j < n; j++) {
            int sj = (su >> j) & 1;
            int cur_e = (int)((e >> idx) & 1);
            int bit = cur_e * 3 + (si + sj);
            if ((erule >> bit) & 1) ne |= (1ULL << idx);
            idx++;
        }
    }
    return (ne << n) | ns;
}

static void eval_undir(int n, int vrule, int erule, int mode, int samples, Stats *out) {
    memset(out, 0, sizeof(*out));
    out->min_per = 1000000;
    int max_steps = 4000;
    uint64_t rng = 0xabcdef987654321ULL ^ ((uint64_t)n << 32) ^ ((uint64_t)vrule << 16) ^ (erule << 4) ^ mode;
    int total_bits = n + n * (n - 1) / 2;
    uint64_t mask = (total_bits == 64) ? ~0ULL : ((1ULL << total_bits) - 1);
    int exhaustive = (total_bits <= 11 && samples == 0);
    int count = exhaustive ? (1 << total_bits) : samples;

    for (int k = 0; k < count; k++) {
        uint64_t cur = exhaustive ? (uint64_t)k : (splitmix64(&rng) & mask);
        uint64_t tort = cur, hare = step_undir(n, cur, vrule, erule, mode);
        int power = 1, lam = 1;
        while (tort != hare && lam < max_steps) {
            if (power == lam) { tort = hare; power *= 2; lam = 0; }
            hare = step_undir(n, hare, vrule, erule, mode);
            lam++;
        }
        if (tort != hare) { out->max_per = -1; return; }
        int per = lam, trans = 0;
        tort = cur; hare = cur;
        for (int i = 0; i < per; i++) hare = step_undir(n, hare, vrule, erule, mode);
        while (tort != hare) {
            tort = step_undir(n, tort, vrule, erule, mode);
            hare = step_undir(n, hare, vrule, erule, mode);
            trans++;
        }
        if (trans > out->max_trans) out->max_trans = trans;
        if (per > out->max_per) out->max_per = per;
        if (per < out->min_per) out->min_per = per;
        int seen = 0;
        for (int i = 0; i < out->distinct_pers; i++) if (out->pers[i] == per) { seen = 1; break; }
        if (!seen && out->distinct_pers < 32) out->pers[out->distinct_pers++] = per;

        uint64_t c0 = tort;
        uint32_t s0 = (uint32_t)(c0 & ((1ULL << n) - 1));
        uint64_t e0 = c0 >> n;
        int e_chg = 0, v_chg = 0, v_nontriv = 0;
        uint64_t tmp = c0;
        for (int i = 0; i < per && i < 200; i++) {
            uint32_t si = (uint32_t)(tmp & ((1ULL << n) - 1));
            uint64_t ei = tmp >> n;
            if (ei != e0) e_chg = 1;
            if (si != s0) v_chg = 1;
            if (si != 0 && si != ((1U << n) - 1)) v_nontriv = 1;
            tmp = step_undir(n, tmp, vrule, erule, mode);
        }
        if (e_chg) out->edge_active_cycles++;
        if (v_chg) out->v_active_cycles++;
        if (v_nontriv) out->non_const_v++;
    }
}

static void print_pers(Stats *st) {
    // sort pers
    for (int i = 0; i < st->distinct_pers; i++)
        for (int j = i + 1; j < st->distinct_pers; j++)
            if (st->pers[i] > st->pers[j]) { int t = st->pers[i]; st->pers[i] = st->pers[j]; st->pers[j] = t; }
    printf("{");
    for (int i = 0; i < st->distinct_pers && i < 12; i++) {
        if (i) printf(",");
        printf("%d", st->pers[i]);
    }
    if (st->distinct_pers > 12) printf(",...");
    printf("}");
}

int main() {
    printf("=== SWEEP 1A: CO-EVOLVING TOURNAMENTS (K_4..K_8) ===\n");
    // 20 vrules * 16 erules * 2 modes = 640 systems
    #pragma omp parallel for schedule(dynamic)
    for (int id = 0; id < 20 * 16 * 2; id++) {
        int vrule = id / 32;
        int erule = (id / 2) % 16;
        int mode = id % 2;
        if (erule == 0 || erule == 15) continue; // static or always-flip edges
        // Also skip erules that don't depend on vertex states (only 0 and 15 don't)
        Stats s4, s5, s6, s7;
        eval_tourn(4, vrule, erule, mode, 0, &s4);
        if (s4.max_per < 0) continue;
        // Filter interesting:
        // (i) High quantized period with active edges (max_per >= 3 and distinct_pers <= 4 across K4..K7!)
        // (ii) Universal convergence (max_per <= 2) with long transient or non-trivial transitive/structural freezing
        // (iii) Weird period scaling across n=4,5,6,7
        int interesting = 0;
        if (s4.edge_active_cycles > 0 && s4.v_active_cycles > 0 && s4.distinct_pers <= 5 && s4.max_per >= 3) interesting = 1;
        if (s4.max_per <= 2 && s4.max_trans >= 6 && s4.non_const_v > 100) interesting = 1;
        if (s4.trans_frozen == 1024 && s4.max_trans >= 3) interesting = 1;
        if (!interesting) continue;

        eval_tourn(5, vrule, erule, mode, 400, &s5);
        eval_tourn(6, vrule, erule, mode, 400, &s6);
        eval_tourn(7, vrule, erule, mode, 400, &s7);
        if (s5.max_per < 0 || s6.max_per < 0 || s7.max_per < 0) continue;

        // Check if genuinely striking across n=4,5,6,7
        int hit = 0;
        // Quantized non-trivial active periods across ALL n=4..7
        if (s7.edge_active_cycles > 50 && s7.v_active_cycles > 50 && s7.max_per >= 3 && s7.distinct_pers <= 4 && s6.distinct_pers <= 4 && s5.distinct_pers <= 4) hit = 1;
        // Universal exact single period >= 3 for all n or clean scaling
        if (s5.distinct_pers == 1 && s6.distinct_pers == 1 && s7.distinct_pers == 1 && s7.max_per >= 3) hit = 2;
        // Universal convergence to fixed/2-cycle with non-trivial freezing & growing transients
        if (s7.max_per <= 2 && s7.max_trans >= 10 && s7.non_const_v > 50 && s7.edge_active_cycles == 0) hit = 3;
        // Universal transitive tournament freezing!
        if (s4.trans_frozen == 1024 && s5.trans_frozen == 400 && s6.trans_frozen == 400 && s7.trans_frozen == 400) hit = 4;
        // Edge-active cycles with huge quantized period
        if (s7.edge_active_cycles > 50 && s7.max_per >= 5 && s7.min_per >= 3 && s7.distinct_pers <= 6) hit = 5;

        if (hit) {
            #pragma omp critical
            {
                printf("[1A hit=%d] v=%d e=0x%x m=%d | n4:T=%d P=", hit, vrule, erule, mode, s4.max_trans);
                print_pers(&s4);
                printf(" tf=%d ea=%d | n5:T=%d P=", s4.trans_frozen, s4.edge_active_cycles, s5.max_trans);
                print_pers(&s5);
                printf(" | n6:T=%d P=", s6.max_trans);
                print_pers(&s6);
                printf(" | n7:T=%d P=", s7.max_trans);
                print_pers(&s7);
                printf(" ea=%d va=%d tf=%d\n", s7.edge_active_cycles, s7.v_active_cycles, s7.trans_frozen);
            }
        }
    }

    printf("\n=== SWEEP 1B: CO-EVOLVING UNDIRECTED GRAPHS (K_4..K_7) ===\n");
    // 12 vrules * 64 erules * 2 modes = 1536 systems
    #pragma omp parallel for schedule(dynamic)
    for (int id = 0; id < 12 * 64 * 2; id++) {
        int vrule = id / 128;
        int erule = (id / 2) % 64;
        int mode = id % 2;
        // Skip erules that ignore current edge (bits 0..2 == bits 3..5)
        if ((erule & 7) == ((erule >> 3) & 7)) continue;
        // Skip erules that ignore vertex states (bits 0..2 all equal AND bits 3..5 all equal)
        int b0 = erule & 7, b1 = (erule >> 3) & 7;
        if ((b0 == 0 || b0 == 7) && (b1 == 0 || b1 == 7)) continue;

        Stats s4, s5, s6, s7;
        eval_undir(4, vrule, erule, mode, 0, &s4);
        if (s4.max_per < 0) continue;
        int interesting = 0;
        if (s4.edge_active_cycles > 100 && s4.v_active_cycles > 100 && s4.distinct_pers <= 4 && s4.max_per >= 3) interesting = 1;
        if (s4.max_per <= 2 && s4.max_trans >= 8 && s4.non_const_v > 100) interesting = 1;
        if (!interesting) continue;

        eval_undir(5, vrule, erule, mode, 400, &s5);
        eval_undir(6, vrule, erule, mode, 400, &s6);
        eval_undir(7, vrule, erule, mode, 400, &s7);
        if (s5.max_per < 0 || s6.max_per < 0 || s7.max_per < 0) continue;

        int hit = 0;
        if (s7.edge_active_cycles > 50 && s7.v_active_cycles > 50 && s7.max_per >= 3 && s7.distinct_pers <= 4 && s6.distinct_pers <= 4 && s5.distinct_pers <= 4) hit = 1;
        if (s7.max_per <= 2 && s7.max_trans >= 12 && s7.non_const_v > 50) hit = 2;
        if (s7.edge_active_cycles > 50 && s7.min_per >= 3 && s7.distinct_pers <= 5) hit = 3;
        if (hit) {
            #pragma omp critical
            {
                printf("[1B hit=%d] v=%d e=0x%02x m=%d | n4:T=%d P=", hit, vrule, erule, mode, s4.max_trans);
                print_pers(&s4);
                printf(" ea=%d | n5:T=%d P=", s4.edge_active_cycles, s5.max_trans);
                print_pers(&s5);
                printf(" | n6:T=%d P=", s6.max_trans);
                print_pers(&s6);
                printf(" | n7:T=%d P=", s7.max_trans);
                print_pers(&s7);
                printf(" ea=%d va=%d ncv=%d\n", s7.edge_active_cycles, s7.v_active_cycles, s7.non_const_v);
            }
        }
    }
    return 0;
}
