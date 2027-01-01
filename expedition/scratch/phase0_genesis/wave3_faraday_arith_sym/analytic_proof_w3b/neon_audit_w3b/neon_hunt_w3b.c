/* Zero-shared-code adversarial hunter for Wave 3B numerical semigroups (B1, B2, B3).
 * Pure C99 stdlib, exact integer arithmetic, zero floats, CPU-only.
 * Compile: gcc -O3 -Wall -Wextra -o neon_hunt_w3b neon_hunt_w3b.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define MAX_M 2048
#define MAX_E 6
#define INF64 ((int64_t)1 << 60)

static int64_t gcd64(int64_t a, int64_t b) {
    while (b) { int64_t t = a % b; a = b; b = t; }
    return a < 0 ? -a : a;
}

/* Min-heap for Dijkstra on residues mod m */
typedef struct { int64_t d; int r; } Node;
static Node heap[MAX_M * 16];

static int compute_apery(const int64_t *g, int e, int64_t *ap) {
    int m = (int)g[0];
    if (m <= 1 || m >= MAX_M) return 0;
    for (int r = 0; r < m; r++) ap[r] = INF64;
    ap[0] = 0;
    int hsz = 0;
    heap[hsz++] = (Node){0, 0};
    while (hsz > 0) {
        Node top = heap[0];
        heap[0] = heap[--hsz];
        int i = 0;
        while (1) {
            int l = 2 * i + 1, r = 2 * i + 2, s = i;
            if (l < hsz && heap[l].d < heap[s].d) s = l;
            if (r < hsz && heap[r].d < heap[s].d) s = r;
            if (s == i) break;
            Node tmp = heap[i]; heap[i] = heap[s]; heap[s] = tmp;
            i = s;
        }
        if (top.d != ap[top.r]) continue;
        for (int k = 1; k < e; k++) {
            int64_t nd = top.d + g[k];
            int nr = (int)(nd % m);
            if (nd < ap[nr]) {
                ap[nr] = nd;
                int c = hsz++;
                heap[c] = (Node){nd, nr};
                while (c > 0) {
                    int p = (c - 1) >> 1;
                    if (heap[p].d <= heap[c].d) break;
                    Node tmp = heap[p]; heap[p] = heap[c]; heap[c] = tmp;
                    c = p;
                }
            }
        }
    }
    for (int r = 0; r < m; r++) if (ap[r] == INF64) return 0;
    return 1;
}

static inline int in_semigroup(int64_t x, int m, const int64_t *ap) {
    if (x < 0) return 0;
    return x >= ap[x % m];
}

/* Check minimal generating set of size e (g sorted strictly increasing) */
static int is_minimal_gens(const int64_t *g, int e, const int64_t *ap) {
    int m = (int)g[0];
    for (int i = 1; i < e; i++) {
        /* g[i] is minimal iff g[i] - g[j] not in S for all j < i (equivalently g[i] in Ap(S,m) and not sum of other atoms) */
        if (ap[g[i] % m] != g[i]) return 0;
        for (int j = 1; j < i; j++) {
            if (in_semigroup(g[i] - g[j], m, ap)) return 0;
        }
    }
    return 1;
}

/* Compute exact beta_1(k[S]) via Rosales-Garcia-Sanchez Betti-element graphs */
static int compute_beta1(const int64_t *g, int e, const int64_t *ap) {
    int m = (int)g[0];
    /* Every Betti element n has a component avoiding g[0], so n - g[k] in Ap(S, m) for some k >= 1 */
    static int64_t cands[MAX_M * MAX_E];
    int nc = 0;
    for (int r = 0; r < m; r++) {
        for (int k = 1; k < e; k++) {
            cands[nc++] = ap[r] + g[k];
        }
    }
    /* Sort & deduplicate cands */
    /* Insertion/quicksort */
    for (int i = 1; i < nc; i++) {
        int64_t v = cands[i];
        int j = i - 1;
        while (j >= 0 && cands[j] > v) { cands[j + 1] = cands[j]; j--; }
        cands[j + 1] = v;
    }
    int beta = 0;
    for (int idx = 0; idx < nc; idx++) {
        if (idx > 0 && cands[idx] == cands[idx - 1]) continue;
        int64_t n = cands[idx];
        int present[MAX_E], np = 0;
        for (int i = 0; i < e; i++) {
            if (in_semigroup(n - g[i], m, ap)) present[np++] = i;
        }
        if (np <= 1) continue;
        int vis[MAX_E] = {0}, comps = 0;
        for (int i = 0; i < np; i++) {
            if (vis[i]) continue;
            comps++;
            int q[MAX_E], qh = 0, qt = 0;
            q[qt++] = i; vis[i] = 1;
            while (qh < qt) {
                int u = q[qh++];
                for (int v = 0; v < np; v++) {
                    if (!vis[v] && in_semigroup(n - g[present[u]] - g[present[v]], m, ap)) {
                        vis[v] = 1;
                        q[qt++] = v;
                    }
                }
            }
        }
        if (comps > 1) beta += (comps - 1);
    }
    return beta;
}

/* Global stats */
static uint64_t tot_valid = 0, tot_t3_b3hit = 0, tot_t4 = 0, tot_t5p = 0;
static uint64_t tot_t4_loss = 0, tot_b1_viol = 0, tot_b2_viol = 0, tot_b3_viol = 0;
static uint64_t tot_t4_pairs = 0;
static int max_t_seen = 0, max_beta_seen = 0;
static int t4_loss_nonmax_b = 0, t4_loss_nonmin_a = 0, t4_loss_2z_eq_b = 0;

/* Store interesting t=3 B3-hit seeds for mutation search */
#define MAX_SEEDS 4096
static int64_t b3_seeds[MAX_SEEDS][4];
static int n_b3_seeds = 0;

static void check_semigroup_e4(const int64_t g_in[4], int record_seeds, int verbose_viol) {
    int64_t g[4] = {g_in[0], g_in[1], g_in[2], g_in[3]};
    /* sort g */
    for (int i = 0; i < 4; i++)
        for (int j = i + 1; j < 4; j++)
            if (g[j] < g[i]) { int64_t t = g[i]; g[i] = g[j]; g[j] = t; }
    if (g[0] < 4 || g[0] >= MAX_M) return;
    if (g[0] == g[1] || g[1] == g[2] || g[2] == g[3]) return;
    int64_t d = gcd64(gcd64(g[0], g[1]), gcd64(g[2], g[3]));
    if (d != 1) return;

    int64_t ap[MAX_M];
    if (!compute_apery(g, 4, ap)) return;
    if (!is_minimal_gens(g, 4, ap)) return;

    tot_valid++;
    int m = (int)g[0];
    int64_t pf[MAX_M];
    int t = 0;
    for (int r = 1; r < m; r++) {
        int64_t w = ap[r];
        int is_max = 1;
        for (int k = 1; k < 4; k++) {
            int64_t s = w + g[k];
            if (ap[s % m] == s) { is_max = 0; break; }
        }
        if (is_max) pf[t++] = w - m;
    }
    /* Sort pf */
    for (int i = 1; i < t; i++) {
        int64_t v = pf[i]; int j = i - 1;
        while (j >= 0 && pf[j] > v) { pf[j + 1] = pf[j]; j--; }
        pf[j + 1] = v;
    }
    if (t > max_t_seen) max_t_seen = t;

    /* Check B3 pair sums */
    int has_b3_pair = 0;
    int64_t bad_x = 0, bad_y = 0;
    for (int i = 0; i < t; i++) {
        for (int j = i; j < t; j++) {
            int64_t s = pf[i] + pf[j];
            if (!in_semigroup(s, m, ap)) {
                has_b3_pair = 1;
                bad_x = pf[i]; bad_y = pf[j];
                break;
            }
        }
        if (has_b3_pair) break;
    }
    if (t == 3 && has_b3_pair) {
        tot_t3_b3hit++;
        if (record_seeds && n_b3_seeds < MAX_SEEDS) {
            for (int i = 0; i < 4; i++) b3_seeds[n_b3_seeds][i] = g[i];
            n_b3_seeds++;
        }
    }
    if (t >= 4) {
        tot_t4_pairs += (uint64_t)t * (t + 1) / 2;
        if (t == 4) tot_t4++; else tot_t5p++;
        if (has_b3_pair) {
            tot_b3_viol++;
            if (verbose_viol && tot_b3_viol <= 20) {
                printf("!!! B3 COUNTEREXAMPLE: <%lld,%lld,%lld,%lld> t=%d pair (%lld+%lld=%lld)\n",
                       (long long)g[0], (long long)g[1], (long long)g[2], (long long)g[3],
                       t, (long long)bad_x, (long long)bad_y, (long long)(bad_x + bad_y));
            }
        }
        /* Build Ap(T, m): since T = S U PF(S), each p in PF lowers ap[p%m] from p+m to p */
        int64_t tap[MAX_M];
        memcpy(tap, ap, sizeof(int64_t) * m);
        for (int i = 0; i < t; i++) tap[pf[i] % m] = pf[i];
        /* Check which old atoms are lost in T: g[i] is lost iff g[i] - x in T for some x in T^+ with x < g[i],
         * equivalently g[i] - p in T for some p in PF(S) (since g[i] is minimal in S)!
         * Wait: check ALL candidates c in {g U PF} with c < g[i]: if g[i] - c in T! */
        int lost_cnt = 0, lost_idx = -1;
        for (int i = 0; i < 4; i++) {
            int lost = 0;
            for (int j = 0; j < t; j++) {
                if (pf[j] < g[i] && in_semigroup(g[i] - pf[j], m, tap)) { lost = 1; break; }
            }
            if (lost) { lost_cnt++; lost_idx = i; }
        }
        if (t >= 5 && lost_cnt > 0) {
            tot_b1_viol++;
            if (verbose_viol && tot_b1_viol <= 20) {
                printf("!!! B1 COUNTEREXAMPLE: <%lld,%lld,%lld,%lld> t=%d lost_cnt=%d\n",
                       (long long)g[0], (long long)g[1], (long long)g[2], (long long)g[3],
                       t, lost_cnt);
            }
        }
        if (t == 4 && lost_cnt > 0) {
            tot_t4_loss++;
            /* Also check minimal generators of T among g U pf */
            int64_t candT[8];
            int ncT = 0;
            for (int i = 0; i < 4; i++) candT[ncT++] = g[i];
            for (int i = 0; i < t; i++) candT[ncT++] = pf[i];
            int eT = 0;
            for (int i = 0; i < ncT; i++) {
                int min_flag = 1;
                for (int j = 0; j < ncT; j++) {
                    if (candT[j] < candT[i] && in_semigroup(candT[i] - candT[j], m, tap)) {
                        min_flag = 0; break;
                    }
                }
                if (min_flag) eT++;
            }
            int beta = compute_beta1(g, 4, ap);
            if (beta > max_beta_seen) max_beta_seen = beta;
            if (lost_cnt != 1 || eT != 7 || beta != 7) {
                tot_b2_viol++;
                if (verbose_viol && tot_b2_viol <= 20) {
                    printf("!!! B2 COUNTEREXAMPLE: <%lld,%lld,%lld,%lld> lost=%d eT=%d beta=%d\n",
                           (long long)g[0], (long long)g[1], (long long)g[2], (long long)g[3],
                           lost_cnt, eT, beta);
                }
            }
            /* Track structural edge cases */
            if (lost_idx != 3) t4_loss_nonmax_b++;
            int64_t b = g[lost_idx];
            int found_min_a = 0, found_nonmin_a = 0;
            for (int j = 0; j < 4; j++) {
                for (int k = 0; k < 4; k++) {
                    if (b - g[k] == pf[j]) {
                        if (k == 0) found_min_a = 1; else found_nonmin_a = 1;
                    }
                }
            }
            if (!found_min_a && found_nonmin_a) t4_loss_nonmin_a++;
            for (int j = 0; j < 4; j++) if (2 * pf[j] == b) t4_loss_2z_eq_b++;
        }
    }
}

/* PRNG xorshift64* */
static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static uint64_t xrnd(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

/* Also find minimal e=5 counterexample to B3 as a sharpness sanity check */
static void check_e5_b3_sharpness(void) {
    int found = 0;
    for (int a = 5; a <= 18 && !found; a++)
    for (int b = a + 1; b <= 24 && !found; b++)
    for (int c = b + 1; c <= 26 && !found; c++)
    for (int d = c + 1; d <= 28 && !found; d++)
    for (int f = d + 1; f <= 30 && !found; f++) {
        int64_t g[5] = {a, b, c, d, f};
        if (gcd64(gcd64(gcd64(a, b), gcd64(c, d)), f) != 1) continue;
        int64_t ap[MAX_M];
        if (!compute_apery(g, 5, ap)) continue;
        if (!is_minimal_gens(g, 5, ap)) continue;
        int64_t pf[MAX_M]; int t = 0;
        for (int r = 1; r < a; r++) {
            int64_t w = ap[r]; int ok = 1;
            for (int k = 1; k < 5; k++) if (ap[(w + g[k]) % a] == w + g[k]) { ok = 0; break; }
            if (ok) pf[t++] = w - a;
        }
        if (t < 4) continue;
        for (int i = 0; i < t && !found; i++)
        for (int j = i; j < t && !found; j++) {
            if (!in_semigroup(pf[i] + pf[j], a, ap)) {
                printf("e=5 B3-sharpness witness: <%d,%d,%d,%d,%d> t=%d pair (%lld+%lld=%lld in PF)\n",
                       a, b, c, d, f, t, (long long)pf[i], (long long)pf[j], (long long)(pf[i]+pf[j]));
                found = 1;
            }
        }
    }
}

int main(void) {
    /* 1. Exhaustive box 4 <= g1 < g2 < g3 < g4 <= 74 (1,028,790 tuples) */
    for (int a = 4; a <= 74; a++)
        for (int b = a + 1; b <= 74; b++)
            for (int c = b + 1; c <= 74; c++)
                for (int d = c + 1; d <= 74; d++) {
                    int64_t g[4] = {a, b, c, d};
                    check_semigroup_e4(g, 1, 1);
                }
    printf("[1. Box <=74] valid=%llu t3_b3hit=%llu t4=%llu t5+=%llu t4_loss=%llu viol=(B1:%llu B2:%llu B3:%llu)\n",
           (unsigned long long)tot_valid, (unsigned long long)tot_t3_b3hit,
           (unsigned long long)tot_t4, (unsigned long long)tot_t5p,
           (unsigned long long)tot_t4_loss, (unsigned long long)tot_b1_viol,
           (unsigned long long)tot_b2_viol, (unsigned long long)tot_b3_viol);

    /* 2. Targeted mutation & lifting from t=3 B3-hit seeds */
    for (int s = 0; s < n_b3_seeds; s++) {
        int64_t base[4];
        memcpy(base, b3_seeds[s], sizeof(base));
        /* Local perturbations +-1, +-2, +-3 */
        for (int iter = 0; iter < 60; iter++) {
            int64_t g[4] = {base[0], base[1], base[2], base[3]};
            int idx = (int)(xrnd() % 4);
            int delta = (int)(xrnd() % 11) - 5;
            g[idx] += delta;
            if (g[idx] >= 4) check_semigroup_e4(g, 0, 1);
        }
        /* Residue-preserving shifts g_i + k*g_0 */
        for (int k1 = 0; k1 <= 4; k1++)
        for (int k2 = 0; k2 <= 4; k2++)
        for (int k3 = 0; k3 <= 4; k3++) {
            int64_t g[4] = {base[0], base[1] + k1*base[0], base[2] + k2*base[0], base[3] + k3*base[0]};
            check_semigroup_e4(g, 0, 1);
        }
        /* Scaling 3 generators by D in {2,3,5} and replacing 4th */
        for (int D = 2; D <= 4; D++) {
            for (int r = 1; r <= 30; r++) {
                int64_t g[4] = {D*base[0], D*base[1], D*base[2], base[3]*D + r};
                check_semigroup_e4(g, 0, 1);
            }
        }
    }
    printf("[2. Seed-mutated] valid=%llu t4=%llu t5+=%llu t4_loss=%llu viol=(B1:%llu B2:%llu B3:%llu)\n",
           (unsigned long long)tot_valid, (unsigned long long)tot_t4, (unsigned long long)tot_t5p,
           (unsigned long long)tot_t4_loss, (unsigned long long)tot_b1_viol,
           (unsigned long long)tot_b2_viol, (unsigned long long)tot_b3_viol);

    /* 3. High-multiplicity, skew, clustered, Bresinsky/Backelin-perturbed, 3-gen+1 */
    for (int iter = 0; iter < 300000; iter++) {
        int64_t g[4];
        int mode = iter % 6;
        if (mode == 0) {
            /* Moderate multiplicity, wide skew */
            int64_t m = 8 + (int64_t)(xrnd() % 80);
            g[0] = m;
            g[1] = m + 1 + (int64_t)(xrnd() % (4 * m));
            g[2] = g[1] + 1 + (int64_t)(xrnd() % (8 * m));
            g[3] = g[2] + 1 + (int64_t)(xrnd() % (16 * m));
        } else if (mode == 1) {
            /* High multiplicity clustered (often high type!) */
            int64_t m = 50 + (int64_t)(xrnd() % 450);
            g[0] = m;
            g[1] = m + 1 + (int64_t)(xrnd() % (m / 2 + 1));
            g[2] = m + 1 + (int64_t)(xrnd() % m);
            g[3] = m + 1 + (int64_t)(xrnd() % (2 * m));
        } else if (mode == 2) {
            /* Arithmetic-progression + perturbation (known near-symmetric / high-type locus) */
            int64_t m = 7 + (int64_t)(xrnd() % 200);
            int64_t d = 1 + (int64_t)(xrnd() % 40);
            int64_t k1 = 1 + (int64_t)(xrnd() % 5);
            int64_t k2 = k1 + 1 + (int64_t)(xrnd() % 5);
            int64_t k3 = k2 + 1 + (int64_t)(xrnd() % 5);
            int64_t pert = (int64_t)(xrnd() % 9) - 4;
            g[0] = m; g[1] = m + k1 * d; g[2] = m + k2 * d; g[3] = m + k3 * d + pert;
        } else if (mode == 3) {
            /* Backelin-like high-type + perturbation */
            int64_t n = 2 + (int64_t)(xrnd() % 25);
            int64_t k = 3 * n + 2;
            int64_t r = 1 + (int64_t)(xrnd() % 20);
            int64_t s = r * k + 3;
            int64_t p0 = (int64_t)(xrnd() % 5) - 2;
            int64_t p1 = (int64_t)(xrnd() % 5) - 2;
            g[0] = s; g[1] = s + 3 + p0; g[2] = s + k - 1 + p1; g[3] = s + k;
        } else if (mode == 4) {
            /* Non-coprime 3-gen scaled by D + 4th atom (gluing / near-gluing) */
            int64_t D = 2 + (int64_t)(xrnd() % 12);
            int64_t a = 3 + (int64_t)(xrnd() % 30);
            int64_t b = a + 1 + (int64_t)(xrnd() % 30);
            int64_t c = b + 1 + (int64_t)(xrnd() % 30);
            g[0] = D * a; g[1] = D * b; g[2] = D * c;
            g[3] = 5 + (int64_t)(xrnd() % (D * c * 2));
        } else {
            /* Very high multiplicity up to 1500 */
            int64_t m = 300 + (int64_t)(xrnd() % 1200);
            g[0] = m;
            g[1] = m + 1 + (int64_t)(xrnd() % (3 * m));
            g[2] = m + 1 + (int64_t)(xrnd() % (3 * m));
            g[3] = m + 1 + (int64_t)(xrnd() % (3 * m));
        }
        check_semigroup_e4(g, 0, 1);
    }

    /* 4. Exhaustive 3-gen H=<a,c,d> + EVERY gap b (for small H) */
    for (int a = 5; a <= 25; a++)
        for (int c = a + 1; c <= 35; c++)
            for (int d = c + 1; d <= 45; d++) {
                if (gcd64(gcd64(a, c), d) != 1) continue;
                int64_t h[3] = {a, c, d}, hap[MAX_M];
                if (!compute_apery(h, 3, hap)) continue;
                if (!is_minimal_gens(h, 3, hap)) continue;
                int64_t maxw = 0;
                for (int r = 0; r < a; r++) if (hap[r] > maxw) maxw = hap[r];
                int64_t frob = maxw - a;
                if (frob > 200) continue;
                for (int64_t b = 4; b <= frob; b++) {
                    if (in_semigroup(b, a, hap)) continue;
                    int64_t g[4] = {a, b, c, d};
                    check_semigroup_e4(g, 0, 1);
                }
            }

    printf("[FINAL SUMMARY] valid=%llu t4=%llu t5+=%llu t4_loss=%llu t4_pairs=%llu max_t=%d max_beta=%d\n",
           (unsigned long long)tot_valid, (unsigned long long)tot_t4, (unsigned long long)tot_t5p,
           (unsigned long long)tot_t4_loss, (unsigned long long)tot_t4_pairs,
           max_t_seen, max_beta_seen);
    printf("[EDGE CASES] t4_loss_nonmax_b=%d t4_loss_nonmin_a=%d t4_loss_2z_eq_b=%d\n",
           t4_loss_nonmax_b, t4_loss_nonmin_a, t4_loss_2z_eq_b);
    printf("[VIOLATIONS] B1=%llu B2=%llu B3=%llu\n",
           (unsigned long long)tot_b1_viol, (unsigned long long)tot_b2_viol, (unsigned long long)tot_b3_viol);

    check_e5_b3_sharpness();
    return 0;
}
