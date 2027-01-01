#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

// SNIPER COUNTEREXAMPLE HUNTER for W3B-B Conjecture:
//   "In embedding dimension 4, t >= 4 => P + P subseteq S" (i.e. NO p1+p2 = p3 in PF(S))!
// Strategy:
//  1. Analyze ALL t=3 violations of P+P <= S with m > 4 to understand the anatomy of p1+p2=p3!
//  2. Targeted search over semigroups with SMALL min(PF) relative to F(S):
//     - (A) 2-gen/3-gen scaled by d>=2 + perturbations: <d*a, d*b, d*c+r, g3>
//     - (B) Exhaustive small-m with HUGE spread: m in [5..14], g1,g2,g3 up to 250!
//     - (C) Evolutionary / hill-climbing sniper starting from t>=4 semigroups minimizing
//           score = min_{p1<=p2 in PF} dist(p1+p2, PF) or minimizing (min_PF / F(S))!
//     - (D) Semigroups of the form <a, b, c, d> with gcd(a,b) >= 2 and c,d large!
//     - (E) ALSO test whether t >= 4 + min(PF) <= F(S)/2 EVER EVEN OCCURS in e(S)=4!

static int gcd_i(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }

typedef struct {
    int m, t, F, min_pf;
    int ap[1024];
    int pf[1024];
} SG;

static int eval_sg(const int g_in[4], SG *s) {
    int g[4] = {g_in[0], g_in[1], g_in[2], g_in[3]};
    for (int i=0;i<4;i++) for (int j=i+1;j<4;j++) if (g[i]>g[j]){int t=g[i];g[i]=g[j];g[j]=t;}
    if (g[0] < 4 || g[0] >= 1024) return -1;
    if (g[0]==g[1] || g[1]==g[2] || g[2]==g[3]) return -1;
    int m = g[0]; s->m = m;
    const int INF = 1000000000;
    for (int r = 0; r < m; r++) s->ap[r] = INF;
    s->ap[0] = 0;
    for (int gi = 1; gi < 4; gi++) {
        int step = g[gi], d = gcd_i(step, m), clen = m / d;
        for (int st = 0; st < d; st++) {
            int br = st, bv = s->ap[st], cur = st;
            for (int c = 1; c < clen; c++) { cur = (cur + step) % m; if (s->ap[cur] < bv) { bv = s->ap[cur]; br = cur; } }
            if (bv >= INF) continue;
            cur = br;
            for (int c = 0; c < clen; c++) {
                int nxt = (cur + step) % m, cand = s->ap[cur] + step;
                if (cand < s->ap[nxt]) s->ap[nxt] = cand;
                cur = nxt;
            }
        }
    }
    for (int r = 0; r < m; r++) if (s->ap[r] >= INF) return -1;
    for (int i = 1; i < 4; i++) {
        if (s->ap[g[i] % m] < g[i]) return -2;
        for (int j = 0; j < 4; j++) if (j != i && g[j] < g[i]) {
            int diff = g[i] - g[j];
            if (diff >= s->ap[diff % m]) return -2;
        }
    }
    int t = 0, F = -1, mpf = INF;
    for (int r = 1; r < m; r++) {
        int w = s->ap[r], is_max = 1;
        for (int j = 1; j < 4; j++) if (s->ap[(r + g[j]) % m] == w + g[j]) { is_max = 0; break; }
        if (is_max) {
            int p = w - m;
            s->pf[t++] = p;
            if (p > F) F = p;
            if (p < mpf) mpf = p;
        }
    }
    s->t = t; s->F = F; s->min_pf = mpf;
    return 0;
}

static inline int in_S(const SG *s, int x) { return x >= 0 && x >= s->ap[x % s->m]; }

static int check_pp(const SG *s, int *out_p1, int *out_p2) {
    for (int i = 0; i < s->t; i++)
        for (int j = i; j < s->t; j++)
            if (!in_S(s, s->pf[i] + s->pf[j])) {
                *out_p1 = s->pf[i]; *out_p2 = s->pf[j];
                return 1;
            }
    return 0;
}

static inline uint64_t sm64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

int main(void) {
    printf("=== SNIPER COUNTEREXAMPLE HUNT FOR W3B-B CONJECTURE (t>=4 => P+P<=S) ===\n");
    int64_t t4_cnt = 0, t4_half_cnt = 0, t4_pp_viol = 0;
    double best_ratio = 1.0;
    int best_g[4] = {0}, best_t = 0, best_mpf = 0, best_F = 1;

    // 1. First inspect non-MED t=3 violations (m > 4) up to 40!
    printf("--- Non-MED (m>=5) t=3 violations of P+P <= S (sample) ---\n");
    int shown_t3 = 0;
    for (int m = 5; m <= 25 && shown_t3 < 8; m++) {
        for (int g1 = m+1; g1 <= 45 && shown_t3 < 8; g1++)
            for (int g2 = g1+1; g2 <= 60 && shown_t3 < 8; g2++)
                for (int g3 = g2+1; g3 <= 80 && shown_t3 < 8; g3++) {
                    int g[4] = {m, g1, g2, g3}; SG s;
                    if (eval_sg(g, &s) == 0 && s.t == 3) {
                        int p1, p2;
                        if (check_pp(&s, &p1, &p2)) {
                            printf("  t=3 viol: <%d,%d,%d,%d> PF={%d,%d,%d} (%d+%d=%d)\n",
                                m,g1,g2,g3, s.pf[0],s.pf[1],s.pf[2], p1,p2,p1+p2);
                            shown_t3++;
                        }
                    }
                }
    }

    // 2. Targeted sniper: gcd(g0,g1)=d >= 2, g2,g3 large (gives HUGE F(S) & TINY min_pf!)
    printf("\n--- Sniper A: gcd(g0,g1)=d>=2 with large g2,g3 (forcing min(PF) << F(S)/2) ---\n");
    #pragma omp parallel
    {
        uint64_t rng = 0xabcdef9876543210ULL ^ ((uint64_t)omp_get_thread_num() * 0xbf58476d1ce4e5b9ULL);
        int64_t lt4 = 0, lhalf = 0, lviol = 0;
        double lbest = 1.0; int lbg[4] = {0}, lbt = 0, lbm = 0, lbF = 1;

        #pragma omp for
        for (int iter = 0; iter < 4000000; iter++) {
            int g[4];
            int mode = iter % 5;
            if (mode == 0) {
                // gcd(g0,g1) = d >= 2, g2,g3 up to 4000
                int d = 2 + (int)(sm64(&rng) % 12);
                int a = 2 + (int)(sm64(&rng) % 20);
                int b = a + 1 + (int)(sm64(&rng) % 25);
                g[0] = d * a; g[1] = d * b;
                g[2] = g[1] + 1 + (int)(sm64(&rng) % 2500);
                g[3] = g[2] + 1 + (int)(sm64(&rng) % 2500);
            } else if (mode == 1) {
                // gcd(g0,g1,g2) = d >= 2, then perturb g2 by small delta, plus large g3!
                int d = 2 + (int)(sm64(&rng) % 10);
                int a = 3 + (int)(sm64(&rng) % 15);
                int b = a + 1 + (int)(sm64(&rng) % 15);
                int c = b + 1 + (int)(sm64(&rng) % 15);
                g[0] = d * a; g[1] = d * b; g[2] = d * c + (int)(sm64(&rng) % 5) - 2;
                g[3] = g[2] + 1 + (int)(sm64(&rng) % 3000);
            } else if (mode == 2) {
                // Very small m in [5..15], HUGE g1,g2,g3 up to 3000!
                g[0] = 5 + (int)(sm64(&rng) % 11);
                g[1] = g[0] + 1 + (int)(sm64(&rng) % 500);
                g[2] = g[1] + 1 + (int)(sm64(&rng) % 1500);
                g[3] = g[2] + 1 + (int)(sm64(&rng) % 3000);
            } else if (mode == 3) {
                // Almost-MED / m in [5..12], g1..g3 in [m+1..60]
                g[0] = 5 + (int)(sm64(&rng) % 8);
                g[1] = g[0] + 1 + (int)(sm64(&rng) % 30);
                g[2] = g[1] + 1 + (int)(sm64(&rng) % 40);
                g[3] = g[2] + 1 + (int)(sm64(&rng) % 50);
            } else {
                // 3 small + 1 HUGE (creates a tiny 3-gen subsemigroup Frobenius gap + huge 4th!)
                // Actually 3 small + 1 huge makes huge redundant; instead 1 small + 1 small + 2 medium-huge!
                g[0] = 6 + (int)(sm64(&rng) % 30);
                g[1] = g[0] + 1 + (int)(sm64(&rng) % 10);
                g[2] = g[1] + 50 + (int)(sm64(&rng) % 1500);
                g[3] = g[2] + 1 + (int)(sm64(&rng) % 50);
            }
            SG s;
            if (eval_sg(g, &s) != 0) continue;
            if (s.t >= 4) {
                lt4++;
                double rat = (double)s.min_pf / (double)s.F;
                if (2 * s.min_pf <= s.F) {
                    lhalf++;
                    int p1, p2;
                    if (check_pp(&s, &p1, &p2)) {
                        lviol++;
                        #pragma omp critical
                        {
                            if (lviol <= 10) {
                                int sg[4] = {g[0],g[1],g[2],g[3]};
                                for(int i=0;i<4;i++) for(int j=i+1;j<4;j++) if(sg[i]>sg[j]){int t=sg[i];sg[i]=sg[j];sg[j]=t;}
                                printf("  *** COUNTEREXAMPLE FOUND! *** S=<%d,%d,%d,%d> t=%d F=%d | %d+%d=%d NOT in S! PF={",
                                    sg[0],sg[1],sg[2],sg[3], s.t, s.F, p1, p2, p1+p2);
                                for (int i = 0; i < s.t && i < 12; i++) printf("%s%d", i?",":"", s.pf[i]);
                                printf("}\n");
                            }
                        }
                    }
                }
                if (rat < lbest) {
                    lbest = rat; lbt = s.t; lbm = s.min_pf; lbF = s.F;
                    memcpy(lbg, g, sizeof(lbg));
                }
            }
        }
        #pragma omp critical
        {
            t4_cnt += lt4; t4_half_cnt += lhalf; t4_pp_viol += lviol;
            if (lbest < best_ratio) {
                best_ratio = lbest; best_t = lbt; best_mpf = lbm; best_F = lbF;
                memcpy(best_g, lbg, sizeof(best_g));
            }
        }
    }
    printf("Sniper A summary: t>=4 checked=%lld | with 2*min(PF)<=F(S): %lld | P+P!<=S VIOLATIONS=%lld\n",
        (long long)t4_cnt, (long long)t4_half_cnt, (long long)t4_pp_viol);
    printf("  Smallest ratio min(PF)/F(S) at t>=4: %.6f (%d / %d) at <%d,%d,%d,%d> t=%d\n",
        best_ratio, best_mpf, best_F, best_g[0], best_g[1], best_g[2], best_g[3], best_t);

    // 3. Hill-climbing / Evolutionary Sniper starting from small-ratio t>=4 seeds & from t=3 violations!
    printf("\n--- Sniper B: Evolutionary Sniper mutating seeds toward P+P !<= S at t>=4 ---\n");
    int64_t evo_viol = 0, evo_t4 = 0, evo_half = 0;
    #pragma omp parallel for schedule(dynamic)
    for (int run = 0; run < 200; run++) {
        uint64_t rng = 0x55aa33cc11eeULL ^ ((uint64_t)run * 0x9e3779b97f4a7c15ULL);
        // Start from a valid t>=4 semigroup with small min_pf/F, or random seed
        int cur[4] = {best_g[0], best_g[1], best_g[2], best_g[3]};
        if (run >= 50) {
            int d = 2 + (run % 7);
            cur[0] = d * (3 + (run % 5));
            cur[1] = cur[0] + d * (1 + (run % 4));
            cur[2] = cur[1] + 5 + (int)(sm64(&rng) % 200);
            cur[3] = cur[2] + 1 + (int)(sm64(&rng) % 300);
        }
        SG cs;
        while (eval_sg(cur, &cs) != 0 || cs.t < 4) {
            cur[0] = 5 + (int)(sm64(&rng) % 40);
            cur[1] = cur[0] + 1 + (int)(sm64(&rng) % 80);
            cur[2] = cur[1] + 1 + (int)(sm64(&rng) % 150);
            cur[3] = cur[2] + 1 + (int)(sm64(&rng) % 250);
        }
        double cur_sc = (double)cs.min_pf / (double)cs.F;
        for (int step = 0; step < 3000; step++) {
            int nxt[4] = {cur[0], cur[1], cur[2], cur[3]};
            int idx = (int)(sm64(&rng) % 4);
            int delta = (int)(sm64(&rng) % 21) - 10;
            if (delta == 0) delta = 1;
            nxt[idx] += delta;
            if (nxt[idx] < 5 || nxt[idx] > 4000) continue;
            SG ns;
            if (eval_sg(nxt, &ns) != 0 || ns.t < 4) continue;
            #pragma omp atomic
            evo_t4++;
            if (2 * ns.min_pf <= ns.F) {
                #pragma omp atomic
                evo_half++;
                int p1, p2;
                if (check_pp(&ns, &p1, &p2)) {
                    #pragma omp critical
                    {
                        evo_viol++;
                        if (evo_viol <= 15) {
                            int sg[4] = {nxt[0],nxt[1],nxt[2],nxt[3]};
                            for(int i=0;i<4;i++) for(int j=i+1;j<4;j++) if(sg[i]>sg[j]){int t=sg[i];sg[i]=sg[j];sg[j]=t;}
                            printf("  *** EVO COUNTEREXAMPLE! *** S=<%d,%d,%d,%d> t=%d F=%d | %d+%d=%d NOT in S! PF={",
                                sg[0],sg[1],sg[2],sg[3], ns.t, ns.F, p1, p2, p1+p2);
                            for (int i = 0; i < ns.t && i < 12; i++) printf("%s%d", i?",":"", ns.pf[i]);
                            printf("}\n");
                        }
                    }
                }
            }
            double nsc = (double)ns.min_pf / (double)ns.F;
            if (nsc <= cur_sc || (sm64(&rng) % 100) < 5) {
                memcpy(cur, nxt, sizeof(cur)); cur_sc = nsc;
            }
        }
    }
    printf("Sniper B summary: evo_t4=%lld | 2*min(PF)<=F: %lld | VIOLATIONS=%lld\n",
        (long long)evo_t4, (long long)evo_half, (long long)evo_viol);
    return 0;
}
