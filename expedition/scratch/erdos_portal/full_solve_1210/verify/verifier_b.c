/* Verifier B for Erdos #1210 claims.  Independent of verifier_a.py (no shared code).
 *
 * Exact arithmetic: GMP integers scaled by D = lcm(1..n); fixed point K = 2^40 with
 * directed rounding for the long-range UBOUND claims.  No floating point anywhere.
 *
 * M(n) is computed by branch and bound over the small primes (p*p < n) in increasing
 * order: for each small prime p, either no chosen element has least prime factor p, or
 * exactly one element with least prime factor p is chosen.  Large primes q (q*q >= n)
 * that are not consumed by a chosen element contribute the singleton {q}.  Elements are
 * compressed per radical (largest representative).  An element's gain is its weight
 * minus the weight of the singleton of its large prime (if any); elements with gain <= 0
 * are dropped (replacing them by that singleton never decreases the sum).  Pruning uses
 * the sum over remaining small primes of the best positive gain.
 *
 * Usage: ./verifier_b CLAIMS_FILE
 */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define NMAX 1000005
static int spf[NMAX];

static void sieve(void) {
    for (int i = 0; i < NMAX; i++) spf[i] = 0;
    for (int i = 2; i < NMAX; i++)
        if (!spf[i])
            for (long j = i; j < NMAX; j += i)
                if (!spf[j]) spf[j] = i;
}
static int isprime(int a) { return a >= 2 && spf[a] == a; }

static void lcm_upto(mpz_t d, int n) {
    mpz_set_ui(d, 1);
    for (int k = 2; k <= n; k++) mpz_lcm_ui(d, d, (unsigned long)k);
}

/* ---------------- exact M(n) ---------------- */
typedef struct { int a, mask, large; mpz_t gain; } Elem;

static int nsmall;
static int smallp[64];
static Elem *elist[64];
static int ecount[64];
static mpz_t bestsuf[65];
static char *usedL;
static mpz_t curv[70];
static mpz_t gbest;

static void rec(int i, int used) {
    if (i == nsmall) {
        if (mpz_cmp(curv[i], gbest) > 0) mpz_set(gbest, curv[i]);
        return;
    }
    mpz_t bound;
    mpz_init(bound);
    mpz_add(bound, curv[i], bestsuf[i]);
    int prune = mpz_cmp(bound, gbest) <= 0;
    mpz_clear(bound);
    if (prune) return;
    if (used & (1 << i)) {
        mpz_set(curv[i + 1], curv[i]);
        rec(i + 1, used);
        return;
    }
    for (int t = 0; t < ecount[i]; t++) {
        Elem *e = &elist[i][t];
        if (e->mask & used) continue;
        if (e->large && usedL[e->large]) continue;
        if (e->large) usedL[e->large] = 1;
        mpz_add(curv[i + 1], curv[i], e->gain);
        rec(i + 1, used | e->mask);
        if (e->large) usedL[e->large] = 0;
    }
    mpz_set(curv[i + 1], curv[i]);
    rec(i + 1, used);
}

/* M(n) * D written into out (D = lcm(1..n)) */
static void exact_M_scaled(mpz_t out, mpz_t D, int n) {
    lcm_upto(D, n);
    if (n == 2) { mpz_set(out, D); return; }
    nsmall = 0;
    for (int p = 2; (long)p * p < n; p++) if (isprime(p)) smallp[nsmall++] = p;
    char *seenrad = calloc((size_t)n + 1, 1);
    usedL = calloc((size_t)n + 1, 1);
    for (int i = 0; i < nsmall; i++) { elist[i] = malloc(sizeof(Elem) * (size_t)n); ecount[i] = 0; }
    mpz_t base, w, wl;
    mpz_inits(base, w, wl, NULL);
    /* base = D/(n-1) [a=1] + sum over large primes q<n of D/(n-q) */
    mpz_divexact_ui(base, D, (unsigned long)(n - 1));
    for (int q = 2; q < n; q++)
        if (isprime(q) && (long)q * q >= n) { mpz_divexact_ui(w, D, (unsigned long)(n - q)); mpz_add(base, base, w); }
    for (int a = n - 1; a >= 2; a--) {
        int x = a, rad = 1, mask = 0, large = 0, minf = spf[a];
        while (x > 1) {
            int p = spf[x];
            rad *= p;
            while (x % p == 0) x /= p;
            if ((long)p * p < n) {
                int k;
                for (k = 0; k < nsmall; k++) if (smallp[k] == p) break;
                mask |= 1 << k;
            } else large = p;
        }
        if (seenrad[rad]) continue;
        seenrad[rad] = 1;
        if ((long)minf * minf >= n) continue; /* a is a large prime: singleton, in base */
        mpz_divexact_ui(w, D, (unsigned long)(n - a));
        if (large) { mpz_divexact_ui(wl, D, (unsigned long)(n - large)); mpz_sub(w, w, wl); }
        if (mpz_sgn(w) <= 0) continue;
        int k;
        for (k = 0; k < nsmall; k++) if (smallp[k] == minf) break;
        Elem *e = &elist[k][ecount[k]++];
        e->a = a; e->mask = mask; e->large = large;
        mpz_init_set(e->gain, w);
    }
    /* sort each list by gain descending (insertion sort) */
    for (int i = 0; i < nsmall; i++)
        for (int s = 1; s < ecount[i]; s++)
            for (int t = s; t > 0 && mpz_cmp(elist[i][t].gain, elist[i][t - 1].gain) > 0; t--) {
                Elem tmp = elist[i][t]; elist[i][t] = elist[i][t - 1]; elist[i][t - 1] = tmp;
            }
    mpz_set_ui(bestsuf[nsmall], 0);
    for (int i = nsmall - 1; i >= 0; i--) {
        mpz_set(bestsuf[i], bestsuf[i + 1]);
        if (ecount[i] > 0) mpz_add(bestsuf[i], bestsuf[i], elist[i][0].gain);
    }
    mpz_set(curv[0], base);
    mpz_set(gbest, base);
    rec(0, 0);
    mpz_set(out, gbest);
    for (int i = 0; i < nsmall; i++) { for (int t = 0; t < ecount[i]; t++) mpz_clear(elist[i][t].gain); free(elist[i]); }
    free(seenrad); free(usedL);
    mpz_clears(base, w, wl, NULL);
}

/* cache of M(n) as reduced rationals */
static mpq_t Mq[2105];
static char Mhave[2105];
static int getM(mpq_t r, int n) {
    if (n < 2 || n > 2100) return 0;
    if (!Mhave[n]) {
        mpz_t D, v;
        mpz_inits(D, v, NULL);
        exact_M_scaled(v, D, n);
        mpq_init(Mq[n]);
        mpq_set_num(Mq[n], v); mpq_set_den(Mq[n], D); mpq_canonicalize(Mq[n]);
        Mhave[n] = 1;
        mpz_clears(D, v, NULL);
    }
    mpq_set(r, Mq[n]);
    return 1;
}

static void Sq(mpq_t r, int n) {
    mpq_t t; mpq_init(t);
    mpq_set_ui(r, 0, 1);
    for (int p = 2; p < n; p++) if (isprime(p)) { mpq_set_ui(t, 1, (unsigned long)p); mpq_add(r, r, t); }
    mpq_clear(t);
}

static int gcdi(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }

static int check_exact(int n, const char *num, const char *den) {
    mpq_t m, c; mpq_inits(m, c, NULL);
    int ok = getM(m, n);
    if (ok) {
        mpz_set_str(mpq_numref(c), num, 10); mpz_set_str(mpq_denref(c), den, 10);
        if (mpz_sgn(mpq_denref(c)) == 0) ok = 0; else { mpq_canonicalize(c); ok = mpq_equal(m, c); }
    }
    mpq_clears(m, c, NULL);
    return ok;
}

static int check_witness(int n, char *list) {
    int el[2000], k = 0;
    for (char *tok = strtok(list, ","); tok; tok = strtok(NULL, ",")) { if (k >= 2000) return 0; el[k++] = atoi(tok); }
    for (int i = 0; i < k; i++) {
        if (el[i] < 1 || el[i] >= n) return 0;
        for (int j = i + 1; j < k; j++) { if (el[i] == el[j]) return 0; if (gcdi(el[i], el[j]) != 1) return 0; }
    }
    mpq_t s, t, m; mpq_inits(s, t, m, NULL);
    for (int i = 0; i < k; i++) { mpq_set_ui(t, 1, (unsigned long)(n - el[i])); mpq_add(s, s, t); }
    int ok = getM(m, n) && mpq_equal(s, m);
    mpq_clears(s, t, m, NULL);
    return ok;
}

/* L(n) <= M(n) <= U(n) and self-rough set pairwise coprime, all 2<=n<=N */
static int check_sandwich(int N) {
    if (N > 2100) return 0;
    mpq_t L, U, M, t; mpq_inits(L, U, M, t, NULL);
    int ok = 1;
    int *last = malloc(sizeof(int) * (size_t)(N + 1));
    int *R = malloc(sizeof(int) * (size_t)(N + 1));
    for (int n = 2; n <= N && ok; n++) {
        int r = 0;
        mpq_set_ui(L, 0, 1);
        for (int m = 1; m < n; m++) {
            int a = n - m;
            if (a == 1 || spf[a] > m) { R[r++] = a; mpq_set_ui(t, 1, (unsigned long)m); mpq_add(L, L, t); }
        }
        for (int i = 0; i < r && ok; i++) for (int j = i + 1; j < r; j++) if (gcdi(R[i], R[j]) != 1) { ok = 0; break; }
        for (int i = 0; i <= n; i++) last[i] = 0;
        for (int a = 2; a < n; a++) last[spf[a]] = a;
        mpq_set_ui(U, 1, (unsigned long)(n - 1));
        for (int p = 2; p < n; p++) if (last[p]) { mpq_set_ui(t, 1, (unsigned long)(n - last[p])); mpq_add(U, U, t); }
        getM(M, n);
        if (mpq_cmp(L, M) > 0 || mpq_cmp(M, U) > 0) ok = 0;
    }
    free(last); free(R);
    mpq_clears(L, U, M, t, NULL);
    return ok;
}

/* defect d(n) = M(n) - S(n) */
static void defect(mpq_t d, int n) { mpq_t s; mpq_init(s); getM(d, n); Sq(s, n); mpq_sub(d, d, s); mpq_clear(s); }

static int check_defect_max(int N0, int N, int nstar, const char *num, const char *den) {
    if (N > 2100 || N0 < 2 || N0 > N) return 0;
    mpq_t best, d, c; mpq_inits(best, d, c, NULL);
    int arg = -1;
    for (int n = N0; n <= N; n++) {
        defect(d, n);
        if (arg < 0 || mpq_cmp(d, best) > 0) { mpq_set(best, d); arg = n; }
    }
    mpz_set_str(mpq_numref(c), num, 10); mpz_set_str(mpq_denref(c), den, 10);
    int ok = 0;
    if (mpz_sgn(mpq_denref(c)) != 0) { mpq_canonicalize(c); ok = mpq_equal(best, c) && arg == nstar; }
    mpq_clears(best, d, c, NULL);
    return ok;
}

static int check_defect_le(int N, const char *num, const char *den) {
    if (N > 2100) return 0;
    mpq_t d, c; mpq_inits(d, c, NULL);
    mpz_set_str(mpq_numref(c), num, 10); mpz_set_str(mpq_denref(c), den, 10);
    int ok = mpz_sgn(mpq_denref(c)) != 0;
    if (ok) mpq_canonicalize(c);
    for (int n = 2; n <= N && ok; n++) { defect(d, n); if (mpq_cmp(d, c) > 0) ok = 0; }
    mpq_clears(d, c, NULL);
    return ok;
}

static int check_eqset(int N, const char *num, const char *den, char *list) {
    if (N > 2100) return 0;
    char want[2105]; memset(want, 0, sizeof want);
    for (char *tok = strtok(list, ","); tok; tok = strtok(NULL, ",")) { int v = atoi(tok); if (v < 2 || v > N) return 0; want[v] = 1; }
    mpq_t d, c; mpq_inits(d, c, NULL);
    mpz_set_str(mpq_numref(c), num, 10); mpz_set_str(mpq_denref(c), den, 10);
    int ok = mpz_sgn(mpq_denref(c)) != 0;
    if (ok) mpq_canonicalize(c);
    for (int n = 2; n <= N && ok; n++) { defect(d, n); if ((mpq_equal(d, c) != 0) != (want[n] != 0)) ok = 0; }
    mpq_clears(d, c, NULL);
    return ok;
}

/* U(n)-S(n) <= num/den for N0<=n<=N, fixed point K=2^40, U rounded up, S rounded down. */
static int check_ubound(int N0, int N, long long num, long long den) {
    if (N >= NMAX || N < 2 || den <= 0) return 0;
    const int64_t K = (int64_t)1 << 40;
    int64_t *cup = malloc(sizeof(int64_t) * (size_t)(N + 1));
    for (int d = 1; d <= N; d++) cup[d] = (K + d - 1) / d;
    int *slot = malloc(sizeof(int) * (size_t)(N + 1));
    int *lastv = malloc(sizeof(int) * (size_t)(N + 1));
    int np = 0, ok = 1;
    int64_t S = 0;
    for (int n = 2; n <= N; n++) {
        int a = n - 1;
        if (a >= 2) {
            int p = spf[a];
            if (p == a) { slot[p] = np; lastv[np++] = a; S += K / p; }
            else lastv[slot[p]] = a;
        }
        if (n < N0) continue;
        int64_t U = cup[n - 1];
        for (int i = 0; i < np; i++) U += cup[n - lastv[i]];
        __int128 lhs = (__int128)(U - S) * den, rhs = (__int128)num * K;
        if (lhs > rhs) ok = 0;
    }
    free(cup); free(slot); free(lastv);
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: verifier_b CLAIMS\n"); return 2; }
    sieve();
    for (int i = 0; i < 65; i++) mpz_init(bestsuf[i]);
    for (int i = 0; i < 70; i++) mpz_init(curv[i]);
    mpz_init(gbest);
    FILE *f = fopen(argv[1], "r");
    if (!f) return 2;
    static char line[1 << 16];
    int npass = 0, ntot = 0;
    while (fgets(line, sizeof line, f)) {
        line[strcspn(line, "\r\n")] = 0;
        if (line[0] == 0 || line[0] == '#') continue;
        char kind[32], a1[64], a2[64], a3[256], a4[256], a5[256];
        static char big[1 << 16];
        a1[0] = a2[0] = a3[0] = a4[0] = a5[0] = big[0] = 0;
        int nt = sscanf(line, "%31s %63s %63s %255s %255s %255s", kind, a1, a2, a3, a4, a5);
        int ok = 0;
        if (!strcmp(kind, "EXACT") && nt == 4) ok = check_exact(atoi(a1), a2, a3);
        else if (!strcmp(kind, "WITNESS") && nt >= 3) { sscanf(line, "%*s %*s %65535s", big); ok = check_witness(atoi(a1), big); }
        else if (!strcmp(kind, "SANDWICH") && nt == 2) ok = check_sandwich(atoi(a1));
        else if (!strcmp(kind, "DEFECT_MAX") && nt == 6) ok = check_defect_max(atoi(a1), atoi(a2), atoi(a3), a4, a5);
        else if (!strcmp(kind, "DEFECT_LE") && nt == 4) ok = check_defect_le(atoi(a1), a2, a3);
        else if (!strcmp(kind, "EQSET") && nt == 5) { sscanf(line, "%*s %*s %*s %*s %65535s", big); ok = check_eqset(atoi(a1), a2, a3, big); }
        else if (!strcmp(kind, "UBOUND") && nt == 5) ok = check_ubound(atoi(a1), atoi(a2), atoll(a3), atoll(a4));
        printf("%s %s %s\n", ok ? "PASS" : "FAIL", kind, a1);
        ntot++; npass += ok;
    }
    fclose(f);
    printf("SUMMARY pass=%d fail=%d total=%d\n", npass, ntot - npass, ntot);
    return 0;
}
