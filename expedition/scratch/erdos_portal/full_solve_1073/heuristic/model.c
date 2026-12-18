/* NON-CORE heuristic (uses long double).  Not part of the exact verification.
 *
 * Random-residue model for Erdos #1073: for a composite u with least prime
 * p = P^-(u), u = p*m, the admissible n are those with n < p and p | n!+1
 * (the set S_p); the model treats n! mod m as uniform, so
 *     E_emp(x)   = sum_{m >= 2} (1/m) * sum_{p prime, p <= min(P^-(m), (x-1)/m)} |S_p|
 *     E_ideal(x) = same with |S_p| replaced by 2   (Wilson's n=p-1 plus one random hit)
 * Prints "x E_ideal E_emp" for x = 10^k, k = 4..K.
 * Usage: model K
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef uint64_t u64;

int main(int argc, char **argv) {
  if (argc != 2) return 2;
  int K = atoi(argv[1]);
  if (K < 4 || K > 12) return 2;
  u64 xs[16]; int nx = 0;
  u64 t = 10000;
  for (int k = 4; k <= K; k++) { xs[nx++] = t; t *= 10; }
  u64 X = xs[nx - 1];
  u64 R = 1; while ((R + 1) * (R + 1) <= X) R++;
  /* primes up to R, |S_p|, prefix sums */
  unsigned char *c = calloc(R + 2, 1);
  long double *cntS = calloc(R + 2, sizeof(long double)); /* prefix sum of |S_p| over primes <= t */
  u64 *pi = calloc(R + 2, sizeof(u64));
  for (u64 i = 2; i <= R; i++) if (!c[i]) for (u64 j = i * i; j <= R; j += i) c[j] = 1;
  for (u64 i = 1; i <= R; i++) {
    long double add = 0; u64 isp = 0;
    if (i >= 2 && !c[i]) {
      isp = 1; u64 r = 1, s = 0;
      for (u64 n = 1; n < i; n++) { r = r * n % i; if (r == i - 1) s++; }
      add = (long double)s;
    }
    cntS[i] = cntS[i - 1] + add;
    pi[i] = pi[i - 1] + isp;
  }
  /* smallest prime factor of m, segmented, m in [2, X/2] */
  u64 top = X / 2 + 1;
  u64 r2 = 1; while ((r2 + 1) * (r2 + 1) <= top) r2++;
  u64 *bp = malloc(sizeof(u64) * (r2 + 1)); u64 nb = 0;
  unsigned char *c2 = calloc(r2 + 1, 1);
  for (u64 i = 2; i <= r2; i++) if (!c2[i]) { bp[nb++] = i; for (u64 j = i * i; j <= r2; j += i) c2[j] = 1; }
  long double Ei[16] = {0}, Ee[16] = {0};
  const u64 SEG = 1 << 20;
  u64 nseg = top / SEG + 1;
  #pragma omp parallel
  {
    long double li[16] = {0}, le[16] = {0};
    u64 *spf = malloc(sizeof(u64) * SEG);
    #pragma omp for schedule(dynamic, 4)
    for (u64 s = 0; s < nseg; s++) {
      u64 lo = s * SEG, hi = lo + SEG; if (hi > top + 1) hi = top + 1;
      if (lo >= hi) continue;
      for (u64 i = 0; i < hi - lo; i++) spf[i] = 0;
      for (u64 b = 0; b < nb; b++) {
        u64 p = bp[b]; if (p * p >= hi) break;
        u64 st = ((lo + p - 1) / p) * p; if (st < p * p) st = p * p;
        for (u64 j = st; j < hi; j += p) if (!spf[j - lo]) spf[j - lo] = p;
      }
      for (u64 m = (lo < 2 ? 2 : lo); m < hi; m++) {
        u64 f = spf[m - lo] ? spf[m - lo] : m;
        for (int k = 0; k < nx; k++) {
          u64 lim = (xs[k] - 1) / m;
          if (lim < 2) continue;
          u64 b = f < lim ? f : lim;
          if (b > R) b = R;
          li[k] += 2.0L * (long double)pi[b] / (long double)m;
          le[k] += cntS[b] / (long double)m;
        }
      }
    }
    #pragma omp critical
    for (int k = 0; k < nx; k++) { Ei[k] += li[k]; Ee[k] += le[k]; }
    free(spf);
  }
  for (int k = 0; k < nx; k++) printf("%llu %.1Lf %.1Lf\n", (unsigned long long)xs[k], Ei[k], Ee[k]);
  return 0;
}
