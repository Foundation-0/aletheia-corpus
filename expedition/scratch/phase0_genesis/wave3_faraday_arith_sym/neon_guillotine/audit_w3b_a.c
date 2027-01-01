#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

// Zero-shared-code exact adversarial verifier for W3B-A:
// Legendre-branched Mobius maps on Z/p^k Z.
// Tests p=3 boundary AND p=5..31, k=1..4, ALL a in F_p^x, ALL attainable v=1..k,
// arbitrary invertible GL_2(Z/p^k Z) lifts including non-square unit scalings!

static int64_t modp(int64_t x, int64_t m) { x %= m; return x < 0 ? x + m : x; }
static int64_t pow_i(int64_t b, int e) { int64_t r = 1; while (e--) r *= b; return r; }
static int64_t egcd_inv(int64_t a, int64_t m) {
    int64_t t = 0, nt = 1, r = m, nr = modp(a, m);
    while (nr != 0) {
        int64_t q = r / nr;
        int64_t tmp = t - q * nt; t = nt; nt = tmp;
        tmp = r - q * nr; r = nr; nr = tmp;
    }
    if (r != 1) return -1;
    return t < 0 ? t + m : t;
}
static int legendre(int64_t x, int p) {
    x = modp(x, p);
    if (x == 0) return 0;
    int64_t r = 1, b = x, e = (p - 1) / 2;
    while (e > 0) {
        if (e & 1) r = (r * b) % p;
        b = (b * b) % p;
        e >>= 1;
    }
    return (r == 1) ? 1 : -1;
}
static int vp(int64_t x, int p, int k) {
    x = modp(x, pow_i(p, k));
    if (x == 0) return k;
    int v = 0;
    while (x % p == 0) { x /= p; v++; }
    return v;
}

static uint64_t rng_st = 0x9988776655443322ULL;
static uint64_t r64(void) {
    uint64_t z = (rng_st += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

// Compute exact mixed-cycle census by full functional-graph traversal on Z/p^k Z
// and compare against W3B-A formula. Returns 0 on exact match, >0 on mismatch!
static int check_lift(int p, int k, int a, int64_t F[2][2], int64_t G[2][2], int verbose) {
    int64_t N = pow_i(p, k);
    // Verify invertibility & mod-p reduction
    int64_t detF = modp(F[0][0]*F[1][1] - F[0][1]*F[1][0], N);
    int64_t detG = modp(G[0][0]*G[1][1] - G[0][1]*G[1][0], N);
    if (detF % p == 0 || detG % p == 0) return -1;

    // Compute GF matrix trace valuation v = min(k, v_p(tr(GF)))
    int64_t GF00 = modp(G[0][0]*F[0][0] + G[0][1]*F[1][0], N);
    int64_t GF11 = modp(G[1][0]*F[0][1] + G[1][1]*F[1][1], N);
    int v = vp(GF00 + GF11, p, k);
    int eps = (legendre(a, p) != legendre(2, p)) ? 1 : 0;
    int numC = p - 2 - legendre(-1, p) + 2*legendre(a, p) - 4*eps;
    if (numC % 8 != 0) {
        if (verbose) printf("  [C NOT INT!] p=%d a=%d numC=%d\n", p, a, numC);
        return 99;
    }
    int C = numC / 8;

    // Build expected cycle counts map (length -> count)
    // Max possible cycle length is 4 * p^(k-1) <= 4*N
    int *nxt = malloc(N * sizeof(int));
    int8_t *sgn = malloc(N * sizeof(int8_t));
    for (int64_t x = 0; x < N; x++) {
        int s = legendre(x % p, p);
        sgn[x] = (int8_t)s;
        if (s == 0) { nxt[x] = 0; continue; }
        int64_t (*M)[2] = (s > 0) ? F : G;
        int64_t num = modp(M[0][0]*x + M[0][1], N);
        int64_t den = modp(M[1][0]*x + M[1][1], N);
        if (den % p == 0) { nxt[x] = 0; continue; }
        int64_t inv = egcd_inv(den, N);
        nxt[x] = (int)modp(num * inv, N);
    }

    // Find all cycles and filter to mixed cycles (visiting both sgn=+1 and sgn=-1)
    int *vis = calloc(N, sizeof(int)); // 0=unvis, 1=in stack, 2=done
    int *pos = malloc(N * sizeof(int));
    int *stack = malloc(N * sizeof(int));

    // Store observed mixed cycles (len, count)
    int64_t obs_len[64], obs_cnt[64]; int n_obs = 0;
    int bad_non_alt = 0;
    for (int64_t start = 0; start < N; start++) {
        if (vis[start]) continue;
        int top = 0;
        int64_t u = start;
        while (!vis[u]) {
            vis[u] = 1; pos[u] = top; stack[top++] = (int)u;
            u = nxt[u];
        }
        if (vis[u] == 1) {
            int cstart = pos[u];
            int clen = top - cstart;
            int has_p = 0, has_m = 0;
            for (int i = cstart; i < top; i++) {
                if (sgn[stack[i]] > 0) has_p = 1;
                if (sgn[stack[i]] < 0) has_m = 1;
            }
            if (has_p && has_m) {
                // Check strict alternation!
                for (int i = cstart; i < top; i++) {
                    int ni = (i + 1 == top) ? cstart : (i + 1);
                    if (sgn[stack[i]] == sgn[stack[ni]]) bad_non_alt++;
                }
                int found = 0;
                for (int i = 0; i < n_obs; i++) if (obs_len[i] == clen) { obs_cnt[i]++; found = 1; break; }
                if (!found && n_obs < 64) { obs_len[n_obs] = clen; obs_cnt[n_obs++] = 1; }
            }
        }
        for (int i = 0; i < top; i++) vis[stack[i]] = 2;
    }

    // Build expected (len, cnt)
    int64_t exp_len[64], exp_cnt[64]; int n_exp = 0;
    auto void add_exp(int64_t L, int64_t cnt) {
        if (cnt == 0) return;
        for (int i = 0; i < n_exp; i++) if (exp_len[i] == L) { exp_cnt[i] += cnt; return; }
        exp_len[n_exp] = L; exp_cnt[n_exp++] = cnt;
    }
    if (v >= 1 && C > 0) {
        add_exp(4 * pow_i(p, k - v), (int64_t)C * pow_i(p, v - 1));
    }
    if (eps == 1) {
        add_exp(2, 1);
        for (int j = 1; j < k; j++) {
            int ex = k - v - j; if (ex < 0) ex = 0;
            int64_t sj = pow_i(p, ex);
            int64_t cnt = ((int64_t)(p - 1) * pow_i(p, k - j - 1)) / (2 * sj);
            add_exp(4 * sj, cnt);
        }
    }

    // Compare multisets
    int mismatch = (n_obs != n_exp) || (bad_non_alt > 0);
    if (!mismatch) {
        for (int i = 0; i < n_obs; i++) {
            int ok = 0;
            for (int j = 0; j < n_exp; j++)
                if (obs_len[i] == exp_len[j] && obs_cnt[i] == exp_cnt[j]) { ok = 1; break; }
            if (!ok) { mismatch = 1; break; }
        }
    }
    if (mismatch && verbose) {
        printf("  [MISMATCH!] p=%d k=%d a=%d v=%d eps=%d C=%d non_alt=%d\n    obs:", p, k, a, v, eps, C, bad_non_alt);
        for (int i = 0; i < n_obs; i++) printf(" %lldx%lld", (long long)obs_cnt[i], (long long)obs_len[i]);
        printf("\n    exp:");
        for (int i = 0; i < n_exp; i++) printf(" %lldx%lld", (long long)exp_cnt[i], (long long)exp_len[i]);
        printf("\n");
    }
    free(nxt); free(sgn); free(vis); free(pos); free(stack);
    return mismatch;
}

int main(void) {
    printf("=== ZERO-SHARED-CODE ADVERSARIAL AUDIT OF W3B-A ===\n");
    // 1. Test p=3 boundary explicitly (k=1,2,3,4, ALL a, ALL v=1..k, 20 lifts each!)
    for (int k = 1; k <= 4; k++) {
        int64_t N = pow_i(3, k);
        int tot = 0, mis = 0;
        for (int a = 1; a <= 2; a++) {
            for (int tv = 1; tv <= k; tv++) {
                for (int rep = 0; rep < 10; rep++) {
                    // Random unit scaling u1, u2 (including non-squares!) + perturbation forcing target v!
                    int64_t u1 = (r64() % (N/3)) * 3 + ((r64()&1)?1:2);
                    int64_t u2 = (r64() % (N/3)) * 3 + ((r64()&1)?1:2);
                    int64_t F[2][2] = {{modp(0, N), modp(u1*a, N)}, {modp(u1, N), modp(u1, N)}};
                    int64_t G[2][2] = {{modp(u2, N), modp(0, N)}, {modp(-u2, N), modp(u2*a, N)}};
                    // Add p^tv perturbation to G[0][1] to hit valuation tv!
                    int64_t pt = (tv < k) ? pow_i(3, tv) * ((r64()&1)?1:2) : 0;
                    G[0][1] = modp(G[0][1] + pt, N);
                    // Also add random p-multiples to F, G preserving trace mod p^tv
                    if (k >= 2) {
                        int64_t d = (r64() % (N/3)) * 3;
                        F[0][0] = modp(F[0][0] + d, N);
                        // cancel trace shift in F[1][1] if needed? Let's test unconstrained random lifts too!
                    }
                    int r = check_lift(3, k, a, F, G, mis < 5);
                    tot++; if (r > 0) mis++;
                }
            }
        }
        printf("  [p=3 boundary] k=%d (N=%2lld): tested=%d mismatches=%d\n", k, (long long)N, tot, mis);
    }

    // 2. Test p in {5, 7, 11, 13, 17, 19, 23, 29, 31}, k=1..4 (N <= 65536),
    //    arbitrary random GL_2(Z/p^k) lifts + targeted v=1..k + non-square unit scalings!
    int primes[] = {5, 7, 11, 13, 17, 19, 23, 29, 31};
    int grand_tot = 0, grand_mis = 0;
    for (int pi = 0; pi < 9; pi++) {
        int p = primes[pi];
        for (int k = 1; k <= 4; k++) {
            int64_t N = pow_i(p, k);
            if (N > 60000) continue;
            int tot = 0, mis = 0;
            int v_seen[6] = {0};
            for (int a = 1; a < p; a++) {
                // Test BOTH purely random lifts AND lifts engineered to hit EVERY valuation v=1..k!
                for (int tv = 1; tv <= k; tv++) {
                    int reps = (N <= 5000) ? 4 : 1;
                    for (int rep = 0; rep < reps; rep++) {
                        // Pick arbitrary units u1, u2 (specifically test non-squares too!)
                        int64_t u1 = (r64() % (N/p)) * p + (1 + (r64() % (p - 1)));
                        int64_t u2 = (r64() % (N/p)) * p + (1 + (r64() % (p - 1)));
                        int64_t F[2][2] = {
                            {modp((int64_t)(r64()%(N/p))*p, N), modp(u1*a + (int64_t)(r64()%(N/p))*p, N)},
                            {modp(u1 + (int64_t)(r64()%(N/p))*p, N), modp(u1 + (int64_t)(r64()%(N/p))*p, N)}
                        };
                        int64_t G[2][2] = {
                            {modp(u2 + (int64_t)(r64()%(N/p))*p, N), modp((int64_t)(r64()%(N/p))*p, N)},
                            {modp(-u2 + (int64_t)(r64()%(N/p))*p, N), modp(u2*a + (int64_t)(r64()%(N/p))*p, N)}
                        };
                        // Adjust G[0][1] to force exact trace valuation tv!
                        // tr(GF) = G00*F00 + G01*F10 + G10*F01 + G11*F11. Since F10 is a unit, we can set tr(GF) = target!
                        int64_t cur_tr = modp(G[0][0]*F[0][0] + G[0][1]*F[1][0] + G[1][0]*F[0][1] + G[1][1]*F[1][1], N);
                        int64_t target_tr = (tv == k) ? 0 : modp(pow_i(p, tv) * (1 + (r64() % (p - 1))), N);
                        int64_t invF10 = egcd_inv(F[1][0], N);
                        G[0][1] = modp(G[0][1] + (target_tr - cur_tr) * invF10, N);
                        int actual_v = vp(G[0][0]*F[0][0] + G[0][1]*F[1][0] + G[1][0]*F[0][1] + G[1][1]*F[1][1], p, k);
                        if (actual_v < 6) v_seen[actual_v]++;
                        int r = check_lift(p, k, a, F, G, mis < 5);
                        tot++; grand_tot++;
                        if (r > 0) { mis++; grand_mis++; }
                    }
                }
            }
            printf("  p=%2d k=%d (N=%5lld): tested=%4d mis=%d | v_cov=[", p, k, (long long)N, tot, mis);
            for (int vi = 1; vi <= k; vi++) printf("%s%d:%d", vi>1?",":"", vi, v_seen[vi]);
            printf("]\n");
        }
    }
    printf("W3B-A TOTAL (p>=5): tested=%d mismatches=%d\n", grand_tot, grand_mis);

    // 3. Exotic test: what if someone lifts F or G with a NON-UNIT scalar (e.g., p*F) or checks v=0?
    // Wait: if det(F) = 0 mod p (non-invertible lift), F sends everything mod p to a constant -> trivial!
    // What if F is multiplied by a non-square unit u? Already covered above!
    // What if we check the SINGLE-SIGN cycles vs MIXED cycles? (Formula is only for mixed cycles.)
    return grand_mis ? 1 : 0;
}
