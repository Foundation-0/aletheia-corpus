#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Exact zero-float Erdős-Straus verifier:
   For prime p == r (mod 840) with r in {1, 121, 169, 289, 361, 529},
   find positive integers (x, y, z) with 4/p = 1/x + 1/y + 1/z,
   i.e., 4*x*y*z == p*(y*z + x*z + x*y), verified in exact __uint128_t!
   Algorithm (exact divisor search on 4/p = 1/x + 1/y + 1/z):
   For x = ceil(p/4) .. ceil(3p/4):
     rem = 4*x - p > 0.
     We need rem / (p*x) = 1/y + 1/z  <=>  (rem*y - p*x)*(rem*z - p*x) = (p*x)^2.
     Case A (p | y and p | z, i.e. y = p*y', z = p*z'):
       rem / x = 1/y' + 1/z' <=> (rem*y' - x)*(rem*z' - x) = x^2.
       Try small divisors d | x^2 with d <= x and (x + d) % rem == 0!
     Case B (p | z only, i.e. z = p*z'):
       rem / (p*x) = 1/y + 1/(p*z') <=> y = (p*x + d) / rem where d | p*x*y?
       Actually: (rem*y - p*x) | p*x*y! Specifically let t = rem*y - p*x >= 1;
       if p | t -> Case A; if gcd(p, t) = 1 -> t | x*y and y = (p*x + t)/rem,
       so let y = ceil(p*x / rem) .. floor(2*p*x / rem):
       fast equivalent: let a = x, try y = (p*x + t)/rem for small t = (rem - (p*x)%rem) % rem + k*rem!
*/

static int verify_es_exact(uint64_t n, uint64_t x, uint64_t y, uint64_t z) {
    if (n < 2 || x == 0 || y == 0 || z == 0) return 0;
    __uint128_t lhs = (__uint128_t)4 * x * y * z;
    __uint128_t rhs = (__uint128_t)n * ((__uint128_t)y * z + (__uint128_t)x * z + (__uint128_t)x * y);
    return lhs == rhs;
}

static int find_es_prime(uint64_t p, uint64_t *ox, uint64_t *oy, uint64_t *oz) {
    uint64_t x0 = (p + 3) / 4;
    /* Fast pass: try x = x0 + k for small k (rem = 4x - p = 3 + 4k) */
    for (uint64_t k = 0; k < 20000; k++) {
        uint64_t x = x0 + k;
        uint64_t rem = 4 * x - p; /* 3, 7, 11, ... */
        /* Method 1: split rem/(p*x) = 1/y + 1/z with y = (p*x + t)/rem where t | p*x!
           Since p is prime and t < p*x: either t | x, or t = p*d with d | x!
           Wait: first check t = rem*m - (p*x % rem) for m = 1..small!
           Even faster: try y = (p*x + rem - 1) / rem + j for j = 0..8 (covers >99.9% of primes immediately!): */
        uint64_t y_min = (p * x + rem - 1) / rem;
        for (uint64_t j = 0; j < 16; j++) {
            uint64_t y = y_min + j;
            __uint128_t num = (__uint128_t)rem * y - (__uint128_t)p * x;
            if (num == 0) continue;
            __uint128_t prod = (__uint128_t)p * x * y;
            if (prod % num == 0) {
                __uint128_t z = prod / num;
                if (z <= UINT64_MAX && verify_es_exact(p, x, y, (uint64_t)z)) {
                    *ox = x; *oy = y; *oz = (uint64_t)z;
                    return 1;
                }
            }
        }
        /* Method 2: Case A (y = p*y', z = p*z'): rem/x = 1/y' + 1/z' => y'_min = (x + rem - 1)/rem */
        uint64_t yp_min = (x + rem - 1) / rem;
        for (uint64_t j = 0; j < 16; j++) {
            uint64_t yp = yp_min + j;
            __uint128_t num = (__uint128_t)rem * yp - (__uint128_t)x;
            if (num == 0) continue;
            __uint128_t prod = (__uint128_t)x * yp;
            if (prod % num == 0) {
                __uint128_t zp = prod / num;
                __uint128_t y = (__uint128_t)p * yp;
                __uint128_t z = (__uint128_t)p * zp;
                if (y <= UINT64_MAX && z <= UINT64_MAX && verify_es_exact(p, x, (uint64_t)y, (uint64_t)z)) {
                    *ox = x; *oy = (uint64_t)y; *oz = (uint64_t)z;
                    return 1;
                }
            }
        }
    }
    /* Exhaustive fallback for rare hard primes */
    for (uint64_t x = x0; x <= (3 * p + 3) / 4; x++) {
        uint64_t rem = 4 * x - p;
        uint64_t y_min = (p * x + rem - 1) / rem;
        uint64_t y_max = (2 * p * x) / rem;
        for (uint64_t y = y_min; y <= y_max; y++) {
            __uint128_t num = (__uint128_t)rem * y - (__uint128_t)p * x;
            if (num == 0) continue;
            __uint128_t prod = (__uint128_t)p * x * y;
            if (prod % num == 0) {
                __uint128_t z = prod / num;
                if (z <= UINT64_MAX && verify_es_exact(p, x, y, (uint64_t)z)) {
                    *ox = x; *oy = y; *oz = (uint64_t)z;
                    return 1;
                }
            }
        }
    }
    return 0;
}

int main(int argc, char **argv) {
    uint64_t limit = (argc > 1) ? strtoull(argv[1], NULL, 10) : 10000000ULL;
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    /* Sieve of Eratosthenes up to limit using bitset (limit/16 bytes -> 6.25 MB for 10^8!) */
    size_t nbits = (size_t)(limit / 2 + 1);
    uint8_t *comp = (uint8_t *)calloc((nbits + 7) / 8, 1);
    if (!comp) return 2;
    for (uint64_t i = 3; i * i <= limit; i += 2) {
        if (!((comp[i >> 4] >> ((i >> 1) & 7)) & 1)) {
            for (uint64_t j = i * i; j <= limit; j += 2 * i) {
                comp[j >> 4] |= (uint8_t)(1u << ((j >> 1) & 7));
            }
        }
    }

    uint64_t primes_checked = 0;
    uint64_t hard_p = 0, hard_x = 0, hard_y = 0, hard_z = 0, max_k = 0;
    uint64_t xor_digest = 0;
    uint64_t failures = 0;

    for (uint64_t p = 3; p <= limit; p += 2) {
        if ((comp[p >> 4] >> ((p >> 1) & 7)) & 1) continue;
        uint64_t r = p % 840;
        if (r != 1 && r != 121 && r != 169 && r != 289 && r != 361 && r != 529) continue;
        uint64_t x = 0, y = 0, z = 0;
        if (!find_es_prime(p, &x, &y, &z)) {
            printf("COUNTEREXAMPLE CANDIDATE: p=%llu\n", (unsigned long long)p);
            failures++;
        } else {
            primes_checked++;
            uint64_t k = x - (p + 3) / 4;
            if (k >= max_k) {
                max_k = k; hard_p = p; hard_x = x; hard_y = y; hard_z = z;
            }
            uint64_t h = p * 0x9e3779b97f4a7c15ULL ^ x * 0xbf58476d1ce4e5b9ULL ^ y * 0x94d049bb133111ebULL ^ z;
            xor_digest ^= h;
        }
    }
    free(comp);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
    printf("ERDOS_STRAUS_SCAN limit=%llu | hard_residue_primes=%llu | failures=%llu | max_k=%llu (p=%llu: x=%llu y=%llu z=%llu) | digest=%016llx | time=%.3fs\n",
           (unsigned long long)limit, (unsigned long long)primes_checked, (unsigned long long)failures,
           (unsigned long long)max_k, (unsigned long long)hard_p,
           (unsigned long long)hard_x, (unsigned long long)hard_y, (unsigned long long)hard_z,
           (unsigned long long)xor_digest, elapsed);
    return failures ? 1 : 0;
}
