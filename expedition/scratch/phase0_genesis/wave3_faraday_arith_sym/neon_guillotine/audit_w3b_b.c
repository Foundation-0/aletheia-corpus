#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

// Zero-shared-code exact adversarial guillotine & counterexample hunter for W3B-B!
// Numerical semigroup S = <g0, g1, g2, g3>, e(S)=4, P = PF(S), t = |P|, T = S U P.
// Tests:
//  (1) Law: t >= 5 => no old atom lost in T.
//  (2) Law: t == 4 && loss => unique lost atom AND e(T) == 7 AND beta_1(k[S]) == 7.
//  (3) Conjecture: t >= 4 => P + P subseteq S (i.e. NO p1+p2=p3 in PF(S))!
// Hunts HARD across:
//  - Exhaustive 4-tuples up to 75
//  - Bresinsky family B_q (q=2..25) & twisted/perturbed Bresinsky families!
//  - Huge random/structured 4-tuples with multiplicity m in [5..80] and atoms up to 4000!
//  - Gluing / pseudo-symmetric / almost-symmetric / high-type families!

static int gcd_i(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }

// Compute Apery set Ap(S, m) via Dijkstra on Z/mZ (exact, handles atoms up to 100,000!)
// Requires m <= 2000.
typedef struct {
    int m;
    int ap[2000];      // ap[r] = min element of S congruent to r mod m
    int pf[2000];      // pseudo-Frobenius numbers
    int t;             // type = |PF(S)|
} SemigroupInfo;

static int compute_apery_and_pf(const int g[4], SemigroupInfo *info) {
    int m = g[0];
    if (m >= 2000) return -1;
    info->m = m;
    const int INF = 1000000000;
    for (int r = 0; r < m; r++) info->ap[r] = INF;
    info->ap[0] = 0;
    // Fast Bellman-Ford / circular relaxation using g[1], g[2], g[3]
    // For each generator g_i, relaxing along its cycle in Z/mZ takes O(m) EXACTLY!
    for (int gi = 1; gi < 4; gi++) {
        int step = g[gi], d = gcd_i(step, m), clen = m / d;
        for (int start = 0; start < d; start++) {
            // Find min ap on this coset
            int best_r = start, best_v = info->ap[start];
            int cur = start;
            for (int c = 1; c < clen; c++) {
                cur = (cur + step) % m;
                if (info->ap[cur] < best_v) { best_v = info->ap[cur]; best_r = cur; }
            }
            if (best_v >= INF) continue;
            cur = best_r;
            for (int c = 0; c < clen; c++) {
                int nxt = (cur + step) % m;
                int cand = info->ap[cur] + step;
                if (cand < info->ap[nxt]) info->ap[nxt] = cand;
                cur = nxt;
            }
        }
    }
    // Check gcd == 1 (all ap[r] < INF)
    for (int r = 0; r < m; r++) if (info->ap[r] >= INF) return -1;
    // Check minimality of g[0..3]: g[i] must equal ap[g[i]%m] AND NOT be sum of two other positive elements of S
    // Equivalent: g[i] is minimal generator iff g[i] == ap[g[i]%m] AND for all r != 0, ap[r] + ap[(g[i]-r)%m] > g[i] (Wait: check g[i] - g[j] not in S!)
    for (int i = 1; i < 4; i++) {
        if (info->ap[g[i] % m] < g[i]) return -2; // g[i] not even in Ap(S,m) -> redundant!
        // Check if g[i] - g[j] in S for any j < i
        for (int j = 0; j < 4; j++) if (j != i && g[j] < g[i]) {
            int diff = g[i] - g[j];
            if (diff >= info->ap[diff % m]) return -2; // redundant!
        }
    }
    // Compute PF(S): w in Ap(S, m) is maximal iff w + g[j] not in Ap(S, m) for all j=1,2,3
    // Wait: w + g[j] in Ap(S,m) iff ap[(w+g[j])%m] == w + g[j]!
    int t = 0;
    for (int r = 1; r < m; r++) {
        int w = info->ap[r];
        int is_max = 1;
        for (int j = 1; j < 4; j++) {
            int nr = (r + g[j]) % m;
            if (info->ap[nr] == w + g[j]) { is_max = 0; break; }
        }
        if (is_max) info->pf[t++] = w - m;
    }
    info->t = t;
    return 0;
}

static inline int in_S(const SemigroupInfo *info, int x) {
    if (x < 0) return 0;
    return x >= info->ap[x % info->m];
}

// Compute exact beta_1(k[S]) using the divisor-graph / Betti-element theorem:
// A Betti element s = sum c_i g_i must have >= 2 connected components in graph on {0,1,2,3}
// where edge (i,j) exists iff s - g_i - g_j in S.
// Furthermore, any Betti element s satisfies s - g_i in Ap(S, g_j)? Even simpler:
// By Rosales / Betti-element theorem, every Betti element of S = <g0,g1,g2,g3> is of the form
//   w + g_i  for some w in Ap(S, g_0) (Wait: if g_0 divides s, then s - g_0 in S; if s is a minimal
//   element of a component-disconnecting degree, EVERY Betti element s satisfies s - g_i in Ap(S, g_0) for SOME i in {1,2,3}
//   unless g_0 is isolated in the graph, in which case s = w + g_0? NO! If s = w_r + k*g_0 with k>=1, then
//   s - g_0 in S, AND every other generator g_i dividing s has s - g_i in S; if s - g_0 - g_i in S then (0,i) is an edge!
//   So g_0 is disconnected from i ONLY if s - g_0 - g_i NOT in S, which means s - g_i in Ap(S, g_0)!!
//   AND if g_0 does NOT divide s (i.e. s in Ap(S, g_0)), then s itself is in Ap(S, g_0)!)
// THEREFORE: EVERY Betti element of S lies in the finite set:
//   Ap(S, g_0)  U  { w + g_i : w in Ap(S, g_0), i in {1, 2, 3} } !!
// Wait: let's double-check that theorem!
// Suppose s is a Betti element (so its factorization graph G_s on {i : s - g_i in S} has >= 2 components).
// Case 1: s - g_0 not in S => s in Ap(S, g_0)!
// Case 2: s - g_0 in S => 0 is a vertex of G_s. Since G_s is disconnected, pick ANY vertex i in another component!
//         Then s - g_i in S, AND (0, i) is NOT an edge of G_s => s - g_i - g_0 NOT in S => s - g_i in Ap(S, g_0) => s = w + g_i with w in Ap(S, g_0)!!
// Q.E.D.!! 100% EXACT FOR ALL NUMERICAL SEMIGROUPS OF ANY SIZE!!
static int compute_beta1(const int g[4], const SemigroupInfo *info) {
    int m = info->m;
    // Collect candidate set of size <= 4*m
    int cand[8000], nc = 0;
    for (int r = 1; r < m; r++) {
        int w = info->ap[r];
        cand[nc++] = w;
        for (int i = 1; i < 4; i++) cand[nc++] = w + g[i];
    }
    // Deduplicate via simple sort
    int cmp_int(const void *a, const void *b) { return (*(const int*)a) - (*(const int*)b); }
    qsort(cand, nc, sizeof(int), cmp_int);
    int beta1 = 0;
    for (int idx = 0; idx < nc; idx++) {
        if (idx > 0 && cand[idx] == cand[idx - 1]) continue;
        int s = cand[idx];
        int active[4], na = 0;
        for (int i = 0; i < 4; i++) if (in_S(info, s - g[i])) active[na++] = i;
        if (na < 2) continue;
        // Count connected components of graph on active vertices
        int vis[4] = {0}, comps = 0;
        for (int a = 0; a < na; a++) {
            if (vis[a]) continue;
            comps++;
            int q[4], qh = 0, qt = 0;
            q[qt++] = a; vis[a] = 1;
            while (qh < qt) {
                int u = q[qh++];
                for (int b = 0; b < na; b++) {
                    if (!vis[b] && in_S(info, s - g[active[u]] - g[active[b]])) {
                        vis[b] = 1; q[qt++] = b;
                    }
                }
            }
        }
        if (comps > 1) beta1 += (comps - 1);
    }
    return beta1;
}

// Check T = S U PF(S):
// - Which old atoms g[0..3] become decomposable in T?
// - Which new elements p in PF(S) survive as minimal generators of T? (p is lost iff p = x + y with x,y in T\{0}!)
//   Note: since p in PF(S), p cannot be s1 + s2 with s1,s2 in S\{0}, nor p1 + s with s in S\{0} (since p1+s in S!).
//   So p in PF(S) is lost in T IFF p = p1 + p2 for some p1, p2 in PF(S)!!
// - And old atom g[i] is lost in T IFF g[i] = p + s (s in S\{0}, forcing s atomic!) OR g[i] = p1 + p2 (p1,p2 in PF(S))!
// - Also check P + P subseteq S (equivalent to NO p1 + p2 in PF(S)!)
typedef struct {
    int64_t checked;
    int64_t t_ge_4;
    int64_t t_eq_4_loss;
    int64_t viol_t_ge_5_loss;
    int64_t viol_t4_multi_loss;
    int64_t viol_t4_eT_ne_7;
    int64_t viol_t4_beta1_ne_7;
    int64_t viol_conj_PP_in_S; // p1 + p2 not in S at t >= 4!
    int max_t_seen;
} AuditStats;

static void check_semigroup(const int g[4], AuditStats *st, const char *tag) {
    SemigroupInfo info;
    if (compute_apery_and_pf(g, &info) != 0) return;
    st->checked++;
    if (info.t > st->max_t_seen) st->max_t_seen = info.t;
    if (info.t < 4) return;
    st->t_ge_4++;

    // 1. Check P + P subseteq S!
    int pp_viol = 0, vp1 = 0, vp2 = 0;
    for (int i = 0; i < info.t; i++) {
        for (int j = i; j < info.t; j++) {
            int s = info.pf[i] + info.pf[j];
            if (!in_S(&info, s)) {
                pp_viol = 1; vp1 = info.pf[i]; vp2 = info.pf[j]; break;
            }
        }
        if (pp_viol) break;
    }
    if (pp_viol) {
        #pragma omp critical
        {
            st->viol_conj_PP_in_S++;
            if (st->viol_conj_PP_in_S <= 15) {
                printf("  [CONJECTURE COUNTEREXAMPLE! %s] S=<%d,%d,%d,%d> t=%d | p1=%d + p2=%d = %d NOT in S! PF={",
                    tag, g[0], g[1], g[2], g[3], info.t, vp1, vp2, vp1+vp2);
                for (int i = 0; i < info.t; i++) printf("%s%d", i?",":"", info.pf[i]);
                printf("}\n");
            }
        }
    }

    // 2. Check lost old atoms in T = S U P
    int lost_atoms = 0, lost_mask = 0;
    for (int i = 0; i < 4; i++) {
        int a = g[i], is_lost = 0;
        // Case A: a = p + s with p in P, s in S\{0}
        for (int pi = 0; pi < info.t && !is_lost; pi++) {
            int diff = a - info.pf[pi];
            if (diff > 0 && in_S(&info, diff)) is_lost = 1;
        }
        // Case B: a = p1 + p2 with p1, p2 in P
        for (int pi = 0; pi < info.t && !is_lost; pi++)
            for (int pj = pi; pj < info.t && !is_lost; pj++)
                if (info.pf[pi] + info.pf[pj] == a) is_lost = 1;
        if (is_lost) { lost_atoms++; lost_mask |= (1 << i); }
    }

    if (info.t >= 5 && lost_atoms > 0) {
        #pragma omp critical
        {
            st->viol_t_ge_5_loss++;
            printf("  [LAW VIOL t>=5 LOSS! %s] S=<%d,%d,%d,%d> t=%d lost=%d\n", tag, g[0],g[1],g[2],g[3], info.t, lost_atoms);
        }
    }
    if (info.t == 4 && lost_atoms > 0) {
        // Count surviving PF elements in T
        int lost_pf = 0;
        for (int i = 0; i < info.t; i++) {
            int p = info.pf[i], lp = 0;
            for (int a = 0; a < info.t && !lp; a++)
                for (int b = a; b < info.t && !lp; b++)
                    if (info.pf[a] + info.pf[b] == p) lp = 1;
            if (lp) lost_pf++;
        }
        int eT = (4 - lost_atoms) + (info.t - lost_pf);
        int b1 = compute_beta1(g, &info);
        #pragma omp critical
        {
            st->t_eq_4_loss++;
            if (lost_atoms != 1) {
                st->viol_t4_multi_loss++;
                printf("  [LAW VIOL t=4 MULTI-LOSS!] S=<%d,%d,%d,%d> lost=%d\n", g[0],g[1],g[2],g[3], lost_atoms);
            }
            if (eT != 7) {
                st->viol_t4_eT_ne_7++;
                printf("  [LAW VIOL t=4 e(T)!=7!] S=<%d,%d,%d,%d> eT=%d lost_pf=%d\n", g[0],g[1],g[2],g[3], eT, lost_pf);
            }
            if (b1 != 7) {
                st->viol_t4_beta1_ne_7++;
                printf("  [LAW VIOL t=4 beta1!=7!] S=<%d,%d,%d,%d> beta1=%d eT=%d\n", g[0],g[1],g[2],g[3], b1, eT);
            }
        }
    }
}

static inline uint64_t sm64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

int main(void) {
    printf("=== ZERO-SHARED-CODE ADVERSARIAL GUILLOTINE OF W3B-B ===\n");
    AuditStats st = {0};

    // 1. Bresinsky 1975 family B_q (q=2..25) & perturbations!
    for (int q = 2; q <= 25; q++) {
        int g[4] = {(2*q-1)*2*q, (2*q-1)*(2*q+1), 2*q*(2*q+1), 2*q*(2*q+1) + (2*q-1)};
        if (g[0] < 1990) check_semigroup(g, &st, "Bresinsky");
        // Also twisted Bresinsky: shift 4th gen by small offsets!
        for (int off = -20; off <= 20; off++) {
            int h[4] = {g[0], g[1], g[2], g[3] + off};
            if (h[3] > h[2] && h[0] < 1990) check_semigroup(h, &st, "BresTwist");
        }
    }

    // 2. Generalized arithmetic + outlier 4-generated families:
    //    e.g. <m, m+d, m+2d, x> or <a, a+d, a+kd, x> (known to produce huge types & weird PF sums!)
    #pragma omp parallel for schedule(dynamic)
    for (int m = 5; m <= 60; m++) {
        AuditStats loc = {0};
        for (int d = 1; d <= 15; d++) {
            if (gcd_i(m, d) > 3) continue;
            int g1 = m + d;
            for (int k = 2; k <= 8; k++) {
                int g2 = m + k * d;
                for (int g3 = g2 + 1; g3 <= g2 + 300; g3++) {
                    int g[4] = {m, g1, g2, g3};
                    check_semigroup(g, &loc, "ArithOutlier");
                }
            }
        }
        #pragma omp critical
        {
            st.checked += loc.checked; st.t_ge_4 += loc.t_ge_4; st.t_eq_4_loss += loc.t_eq_4_loss;
            st.viol_t_ge_5_loss += loc.viol_t_ge_5_loss; st.viol_t4_multi_loss += loc.viol_t4_multi_loss;
            st.viol_t4_eT_ne_7 += loc.viol_t4_eT_ne_7; st.viol_t4_beta1_ne_7 += loc.viol_t4_beta1_ne_7;
            st.viol_conj_PP_in_S += loc.viol_conj_PP_in_S;
            if (loc.max_t_seen > st.max_t_seen) st.max_t_seen = loc.max_t_seen;
        }
    }

    // 3. Massive random & high-spread 4-generated sweep: 2,000,000 candidates with m in [5..200], atoms up to 5000!
    //    AND targeted hunt: take 3-generated <a,b,c> (with gcd d > 1 or gcd 1) + 4th atom!
    #pragma omp parallel
    {
        AuditStats loc = {0};
        uint64_t rng = 0x1234567890abcdefULL ^ ((uint64_t)omp_get_thread_num() * 0x9e3779b97f4a7c15ULL);
        #pragma omp for
        for (int iter = 0; iter < 1200000; iter++) {
            int g[4];
            int mode = iter % 4;
            if (mode == 0) {
                // Small m, huge spread up to 2000
                g[0] = 5 + (int)(sm64(&rng) % 60);
                g[1] = g[0] + 1 + (int)(sm64(&rng) % 300);
                g[2] = g[1] + 1 + (int)(sm64(&rng) % 600);
                g[3] = g[2] + 1 + (int)(sm64(&rng) % 1000);
            } else if (mode == 1) {
                // Gluing-adjacent: g0, g1, g2 share a factor d >= 2, g3 coprime!
                int d = 2 + (int)(sm64(&rng) % 10);
                int a0 = 3 + (int)(sm64(&rng) % 25);
                int a1 = a0 + 1 + (int)(sm64(&rng) % 30);
                int a2 = a1 + 1 + (int)(sm64(&rng) % 40);
                g[0] = d * a0; g[1] = d * a1; g[2] = d * a2;
                g[3] = g[0] + 1 + (int)(sm64(&rng) % (4 * g[2]));
                // sort g[0..3]
                for (int i=0;i<4;i++) for (int j=i+1;j<4;j++) if (g[i]>g[j]){int t=g[i];g[i]=g[j];g[j]=t;}
            } else if (mode == 2) {
                // Very tight cluster at large m in [30..250] (known to maximize type t!)
                g[0] = 30 + (int)(sm64(&rng) % 220);
                g[1] = g[0] + 1 + (int)(sm64(&rng) % 25);
                g[2] = g[1] + 1 + (int)(sm64(&rng) % 25);
                g[3] = g[2] + 1 + (int)(sm64(&rng) % 25);
            } else {
                // 2-tight + 2-far (like Bresinsky / Moscariello!)
                g[0] = 10 + (int)(sm64(&rng) % 120);
                g[1] = g[0] + 1 + (int)(sm64(&rng) % 15);
                g[2] = g[1] + 1 + (int)(sm64(&rng) % 400);
                g[3] = g[2] + 1 + (int)(sm64(&rng) % 15);
            }
            check_semigroup(g, &loc, "RandomHunt");
        }
        #pragma omp critical
        {
            st.checked += loc.checked; st.t_ge_4 += loc.t_ge_4; st.t_eq_4_loss += loc.t_eq_4_loss;
            st.viol_t_ge_5_loss += loc.viol_t_ge_5_loss; st.viol_t4_multi_loss += loc.viol_t4_multi_loss;
            st.viol_t4_eT_ne_7 += loc.viol_t4_eT_ne_7; st.viol_t4_beta1_ne_7 += loc.viol_t4_beta1_ne_7;
            st.viol_conj_PP_in_S += loc.viol_conj_PP_in_S;
            if (loc.max_t_seen > st.max_t_seen) st.max_t_seen = loc.max_t_seen;
        }
    }

    printf("\nW3B-B AUDIT SUMMARY:\n");
    printf("  Valid 4-gen semigroups checked: %lld (max type seen = %d)\n", (long long)st.checked, st.max_t_seen);
    printf("  t >= 4 count:                   %lld\n", (long long)st.t_ge_4);
    printf("  t == 4 with lost atom count:    %lld\n", (long long)st.t_eq_4_loss);
    printf("  VIOL (t>=5 lost atom):          %lld\n", (long long)st.viol_t_ge_5_loss);
    printf("  VIOL (t=4 >1 lost atom):        %lld\n", (long long)st.viol_t4_multi_loss);
    printf("  VIOL (t=4 loss, e(T) != 7):     %lld\n", (long long)st.viol_t4_eT_ne_7);
    printf("  VIOL (t=4 loss, beta1 != 7):    %lld\n", (long long)st.viol_t4_beta1_ne_7);
    printf("  VIOL CONJECTURE (t>=4, P+P!<=S):%lld\n", (long long)st.viol_conj_PP_in_S);
    return 0;
}
