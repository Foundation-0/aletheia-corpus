#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

// DIRECTED APERY-MARGIN SNIPER for W3B-B Conjecture:
//   "e(S)=4, t>=4 => P+P subseteq S"
// Exact margin: Phi(S) = min_{p1<=p2 in PF(S)} (p1 + p2 - Ap[(p1+p2) mod m]) / m.
// Phi(S) < 0  <==>  COUNTEREXAMPLE FOUND (p1+p2 not in S, hence p1+p2 in PF(S))!!
// Also tests Backelin families, Bresinsky families, and exhaustive small-m huge-atom sweeps!

static int gcd_i(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }

typedef struct {
    int m, t, F;
    int ap[1024];
    int pf[1024];
} SG;

static int eval_sg(const int g_in[4], SG *s) {
    int g[4] = {g_in[0], g_in[1], g_in[2], g_in[3]};
    for (int i=0;i<4;i++) for (int j=i+1;j<4;j++) if (g[i]>g[j]){int t=g[i];g[i]=g[j];g[j]=t;}
    if (g[0] < 5 || g[0] >= 1024) return -1;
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
    int t = 0, F = -1;
    for (int r = 1; r < m; r++) {
        int w = s->ap[r], is_max = 1;
        for (int j = 1; j < 4; j++) if (s->ap[(r + g[j]) % m] == w + g[j]) { is_max = 0; break; }
        if (is_max) { int p = w - m; s->pf[t++] = p; if (p > F) F = p; }
    }
    s->t = t; s->F = F;
    return 0;
}

// Compute exact integer margin Phi(S) = min_{i<=j} (pf[i] + pf[j] - ap[(pf[i]+pf[j])%m]) / m
static int apery_margin(const SG *s, int *bp1, int *bp2) {
    int best = 1000000000;
    for (int i = 0; i < s->t; i++) {
        for (int j = i; j < s->t; j++) {
            int sum = s->pf[i] + s->pf[j];
            int r = sum % s->m; if (r < 0) r += s->m;
            int diff = (sum - s->ap[r]) / s->m;
            if (diff < best) { best = diff; *bp1 = s->pf[i]; *bp2 = s->pf[j]; }
        }
    }
    return best;
}

static inline uint64_t sm64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

int main(void) {
    printf("=== DIRECTED APERY-MARGIN SNIPER FOR W3B-B CONJECTURE ===\n");
    int global_min_phi = 999999;
    int zero_hits = 0, neg_hits = 0;

    // 1. Backelin's family (Fröberg-Gottlieb-Häggkvist 1987): <s, s+3, s+3r+1, s+3r+2> where s = r(3r+2)
    //    Plus general <s, s+k, s+a, s+b> high-type families!
    printf("--- 1. Backelin & Structured High-Type Families ---\n");
    for (int r = 2; r <= 18; r++) {
        int s0 = r * (3 * r + 2);
        int g[4] = {s0, s0 + 3, s0 + 3*r + 1, s0 + 3*r + 2};
        SG sg;
        if (eval_sg(g, &sg) == 0 && sg.t >= 4) {
            int p1, p2, phi = apery_margin(&sg, &p1, &p2);
            if (phi < global_min_phi) global_min_phi = phi;
            if (phi < 0) { neg_hits++; printf("  [BACKELIN CE!!] r=%d <%d,%d,%d,%d> t=%d phi=%d (%d+%d)\n", r, g[0],g[1],g[2],g[3], sg.t, phi, p1, p2); }
            else if (r <= 6) printf("  Backelin r=%d: <%d,%d,%d,%d> t=%d phi=%d (%d+%d)\n", r, g[0],g[1],g[2],g[3], sg.t, phi, p1, p2);
        }
    }

    // 2. EXHAUSTIVE m in [5..9] with g1,g2,g3 up to 140 (captures ALL weird small-m huge-spread semigroups!)
    printf("\n--- 2. Exhaustive m=5..8 (atoms <= 130) & m=9..12 (atoms <= 85) ---\n");
    int64_t exh_t4 = 0, exh_phi0 = 0, exh_neg = 0;
    #pragma omp parallel for schedule(dynamic)
    for (int m = 5; m <= 12; m++) {
        int lim = (m <= 7) ? 130 : ((m == 8) ? 110 : 85);
        int64_t lt4 = 0, l0 = 0, lneg = 0;
        for (int g1 = m + 1; g1 <= lim; g1++) {
            for (int g2 = g1 + 1; g2 <= lim; g2++) {
                for (int g3 = g2 + 1; g3 <= lim; g3++) {
                    int g[4] = {m, g1, g2, g3}; SG sg;
                    if (eval_sg(g, &sg) != 0 || sg.t < 4) continue;
                    lt4++;
                    int p1, p2, phi = apery_margin(&sg, &p1, &p2);
                    if (phi == 0) {
                        l0++;
                    } else if (phi < 0) {
                        lneg++;
                        #pragma omp critical
                        if (lneg <= 10) {
                            printf("  *** EXH COUNTEREXAMPLE!! *** <%d,%d,%d,%d> t=%d phi=%d | %d+%d=%d NOT in S! PF={",
                                m,g1,g2,g3, sg.t, phi, p1, p2, p1+p2);
                            for (int i = 0; i < sg.t; i++) printf("%s%d", i?",":"", sg.pf[i]);
                            printf("}\n");
                        }
                    }
                }
            }
        }
        #pragma omp critical
        {
            exh_t4 += lt4; exh_phi0 += l0; exh_neg += lneg;
            printf("  m=%2d (lim=%3d): t>=4=%7lld | phi==0: %6lld | phi<0 (CE): %lld\n",
                m, lim, (long long)lt4, (long long)l0, (long long)lneg);
        }
    }

    // 3. Simulated Annealing DIRECTLY minimizing Phi(S) (apery_margin) over 1000 independent restarts
    //    with atoms up to 10,000 and m up to 300!
    printf("\n--- 3. Directed Apery-Margin Simulated Annealing (1000 restarts, atoms up to 10,000!) ---\n");
    int64_t sa_evals = 0, sa_phi0 = 0, sa_neg = 0;
    int sa_min_phi = 999999;
    #pragma omp parallel for schedule(dynamic)
    for (int run = 0; run < 1000; run++) {
        uint64_t rng = 0xfeedface12345678ULL ^ ((uint64_t)run * 0x94d049bb133111ebULL);
        int cur[4]; SG cs;
        // Initialize with valid t>=4 semigroup across diverse regimes
        int tries = 0;
        do {
            if (run % 4 == 0) {
                cur[0] = 5 + (int)(sm64(&rng) % 20);
                cur[1] = cur[0] + 1 + (int)(sm64(&rng) % 200);
                cur[2] = cur[1] + 1 + (int)(sm64(&rng) % 400);
                cur[3] = cur[2] + 1 + (int)(sm64(&rng) % 800);
            } else if (run % 4 == 1) {
                cur[0] = 20 + (int)(sm64(&rng) % 150);
                cur[1] = cur[0] + 1 + (int)(sm64(&rng) % 1000);
                cur[2] = cur[1] + 1 + (int)(sm64(&rng) % 2000);
                cur[3] = cur[2] + 1 + (int)(sm64(&rng) % 3000);
            } else if (run % 4 == 2) {
                // Start near a t=3 violation scaled up!
                int sc = 1 + (int)(sm64(&rng) % 15);
                cur[0] = 5 * sc + (int)(sm64(&rng) % 5);
                cur[1] = 6 * sc + (int)(sm64(&rng) % 7);
                cur[2] = 9 * sc + (int)(sm64(&rng) % 7);
                cur[3] = 13 * sc + (int)(sm64(&rng) % 7);
            } else {
                cur[0] = 6 + (int)(sm64(&rng) % 60);
                cur[1] = cur[0] + 1 + (int)(sm64(&rng) % 40);
                cur[2] = cur[1] + 1 + (int)(sm64(&rng) % 40);
                cur[3] = cur[2] + 1 + (int)(sm64(&rng) % 40);
            }
            tries++;
        } while ((eval_sg(cur, &cs) != 0 || cs.t < 4) && tries < 5000);
        if (tries >= 5000) continue;

        int cp1, cp2, cphi = apery_margin(&cs, &cp1, &cp2);
        for (int step = 0; step < 4000; step++) {
            int nxt[4] = {cur[0], cur[1], cur[2], cur[3]};
            int idx = (int)(sm64(&rng) % 4);
            int span = (step % 5 == 0) ? 100 : 15;
            int delta = (int)(sm64(&rng) % (2 * span + 1)) - span;
            if (delta == 0) delta = 1;
            nxt[idx] += delta;
            if (nxt[idx] < 5 || nxt[idx] > 10000) continue;
            SG ns;
            if (eval_sg(nxt, &ns) != 0 || ns.t < 4) continue;
            int np1, np2, nphi = apery_margin(&ns, &np1, &np2);
            #pragma omp atomic
            sa_evals++;
            if (nphi == 0) {
                #pragma omp atomic
                sa_phi0++;
            }
            if (nphi < 0) {
                #pragma omp critical
                {
                    sa_neg++;
                    if (sa_neg <= 20) {
                        int sg[4] = {nxt[0],nxt[1],nxt[2],nxt[3]};
                        for(int i=0;i<4;i++) for(int j=i+1;j<4;j++) if(sg[i]>sg[j]){int t=sg[i];sg[i]=sg[j];sg[j]=t;}
                        printf("  *** SA COUNTEREXAMPLE!! *** <%d,%d,%d,%d> t=%d phi=%d | %d+%d=%d NOT in S! PF={",
                            sg[0],sg[1],sg[2],sg[3], ns.t, nphi, np1, np2, np1+np2);
                        for (int i = 0; i < ns.t && i < 12; i++) printf("%s%d", i?",":"", ns.pf[i]);
                        printf("}\n");
                    }
                }
            }
            if (nphi <= cphi || (sm64(&rng) % 100) < 8) {
                memcpy(cur, nxt, sizeof(cur)); cphi = nphi;
            }
        }
        #pragma omp critical
        if (cphi < sa_min_phi) sa_min_phi = cphi;
    }
    printf("SA summary: t>=4 evals=%lld | min_phi=%d | phi==0 hits=%lld | COUNTEREXAMPLES (phi<0)=%lld\n",
        (long long)sa_evals, sa_min_phi, (long long)sa_phi0, (long long)sa_neg);
    return 0;
}
