/* Erdos #1073 census, oracle A (prime-major factorial sweep).
 *
 * Usage: hits X  > hits.txt
 * For every prime q < X/2 and every n with 1 <= n <= min(q-1, (X-1)/q - 1),
 * computes n! mod q^k (q^k the largest power of q that is <= X-1) and prints
 * "n q v" whenever q | n!+1, where v = min(k, v_q(n!+1)).
 *
 * Completeness: if u < X is composite and u | n!+1, every prime q | u has
 * q > n (else q | n!), and u >= q*(n+1) because u has a second prime factor
 * (with multiplicity) that is > n. Hence n <= (X-1)/q - 1 and n <= q-1, so
 * every prime factor of every counted u is reported together with n.
 * Integer arithmetic only.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64;
typedef unsigned __int128 u128;

static u64 X;

static int emit(FILE *out, u64 n, u64 q, u64 v) {
  return fprintf(out, "%llu %llu %llu\n", (unsigned long long)n,
                 (unsigned long long)q, (unsigned long long)v) < 0;
}

static int do_prime(FILE *out, u64 q) {
  u64 lim = (X - 1) / q;
  if (lim < 2) return 0;
  lim -= 1;
  if (lim > q - 1) lim = q - 1;
  u64 m = q, k = 1;
  while ((u128)m * q <= (u128)(X - 1)) { m *= q; k++; }
  if (k == 1) {
    /* r < q and n <= (X-1)/q so r*n < X fits in 64 bits for X < 2^63 */
    u64 r = 1;
    for (u64 n = 1; n <= lim; n++) {
      r = (r * n) % q;
      if (r == q - 1) { if (emit(out, n, q, 1)) return 1; }
    }
  } else {
    u64 r = 1;
    for (u64 n = 1; n <= lim; n++) {
      r = (u64)(((u128)r * n) % m);
      if ((r + 1) % q == 0) {
        u64 s = r + 1, v = 0;
        while (v < k && s % q == 0) { s /= q; v++; }
        if (emit(out, n, q, v)) return 1;
      }
    }
  }
  return 0;
}

int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: hits X\n"); return 2; }
  char *end = NULL;
  unsigned long long xv = strtoull(argv[1], &end, 10);
  if (!end || *end || xv < 4 || xv > (1ULL << 50)) { fprintf(stderr, "bad X\n"); return 2; }
  X = xv;
  u64 top = X / 2 + 1; /* primes q with q*(1+1) <= X-1 */
  u64 root = 1;
  while ((root + 1) * (root + 1) <= top) root++;
  /* base primes up to root */
  unsigned char *small = calloc(root + 1, 1);
  if (!small) return 3;
  u64 nb = 0;
  u64 *base = malloc(sizeof(u64) * (root + 1));
  if (!base) return 3;
  for (u64 i = 2; i <= root; i++) {
    if (!small[i]) { base[nb++] = i; for (u64 j = i * i; j <= root; j += i) small[j] = 1; }
  }
  free(small);
  const u64 SEG = 1ULL << 22;
  u64 nseg = top / SEG + 1;
  int fail = 0;
  #pragma omp parallel for schedule(dynamic, 1) reduction(|:fail)
  for (u64 s = 0; s < nseg; s++) {
    u64 lo = s * SEG, hi = lo + SEG; /* [lo, hi) */
    if (hi > top + 1) hi = top + 1;
    if (lo >= hi) continue;
    unsigned char *comp = calloc(hi - lo, 1);
    char *buf = NULL; size_t blen = 0;
    FILE *mem = open_memstream(&buf, &blen);
    if (!comp || !mem) { fail |= 1; continue; }
    for (u64 b = 0; b < nb; b++) {
      u64 p = base[b];
      if (p * p >= hi) break;
      u64 st = p * p;
      if (st < lo) st = ((lo + p - 1) / p) * p;
      for (u64 j = st; j < hi; j += p) comp[j - lo] = 1;
    }
    for (u64 i = lo; i < hi; i++) {
      if (i < 2 || comp[i - lo]) continue;
      if (do_prime(mem, i)) { fail |= 1; break; }
    }
    fclose(mem);
    free(comp);
    #pragma omp critical
    { if (fwrite(buf, 1, blen, stdout) != blen) fail |= 1; }
    free(buf);
  }
  free(base);
  if (fflush(stdout)) fail = 1;
  return fail ? 1 : 0;
}
