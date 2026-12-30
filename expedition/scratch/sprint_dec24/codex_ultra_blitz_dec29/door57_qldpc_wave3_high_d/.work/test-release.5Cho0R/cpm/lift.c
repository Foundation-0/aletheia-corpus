/* Search companion, single-thread C11. Read row supports, a basis of allowed
   shifts, target d as a function of k. Only the selected block supports are searched.
   After the rank and cycle filters, elimination in shuffled orders rejects candidates with explicit
   shorter logicals. DFS checks all survivors using translation symmetry. The full certifiers rerun
   on the expanded matrices. */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define NMAX 192
#define RMAX 96
#define EMAX 160
#define DMAX 16
typedef struct {
    uint64_t x[3];
} mask;
typedef unsigned __int128 syn;
static int p, l, r, w, m, n, dim, edges;
static int plus[64][64], minus[64][64], A, B, C;
/* The shift index x + A(y + Bz) represents a group element in
   Z_A x Z_B x Z_C. Setting A=B=1 gives ordinary circulant shifts. */
static void tables(void) {
    for (int i = 0; i < p; i++)
        for (int j = 0; j < p; j++) {
            int x = i % A, y = (i / A) % B, z = (i / A) / B, u = j % A, v = (j / A) % B,
                t = (j / A) / B;
            plus[i][j] = (x + u) % A + A * ((y + v) % B + B * ((z + t) % C));
            minus[i][j] = (x - u + A) % A + A * ((y - v + B) % B + B * ((z - t + C) % C));
        }
}

static int degree[2], nr[32], column[EMAX], coeff[EMAX][DMAX], target[193];
static uint64_t seed = 20261229;
static inline unsigned rnd(void) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return (unsigned)(seed >> 32);
}
static inline int pc(mask x) {
    return __builtin_popcountll(x.x[0]) + __builtin_popcountll(x.x[1]) +
           __builtin_popcountll(x.x[2]);
}
static inline mask add(mask a, mask b) {
    for (int i = 0; i < 3; i++)
        a.x[i] ^= b.x[i];
    return a;
}
static inline void flip(mask *a, int q) { a->x[q >> 6] ^= UINT64_C(1) << (q & 63); }
static inline int at(mask a, int q) { return (a.x[q >> 6] >> (q & 63)) & 1; }
static inline int first(mask a) {
    if (a.x[0])
        return __builtin_ctzll(a.x[0]);
    if (a.x[1])
        return 64 + __builtin_ctzll(a.x[1]);
    if (a.x[2])
        return 128 + __builtin_ctzll(a.x[2]);
    return -1;
}
static mask H[2][RMAX], basis[2][NMAX];
static syn check[2][NMAX];
static int addrow(mask *B, mask y, int insert) {
    for (;;) {
        int q = first(y);
        if (q < 0)
            return 0;
        if (!at(B[q], q)) {
            if (insert)
                B[q] = y;
            return 1;
        }
        y = add(y, B[q]);
    }
}
static int fill(int *sh) {
    memset(H, 0, sizeof(H));
    memset(basis, 0, sizeof(basis));
    memset(check, 0, sizeof(check));
    int rank = 0;
    for (int i = 0, k = 0; i < 2 * r; i++) {
        int side = i >= r;
        for (int col = 0; col < nr[i]; col++, k++) {
            int b = column[k] * p;
            for (int t = 0; t < p; t++) {
                int q = b + plus[t][sh[k]];
                int j = (i % r) * p + t;
                flip(&H[side][j], q);
                check[side][q] ^= (syn)1 << j;
            }
        }
    }
    for (int s = 0; s < 2; s++)
        for (int i = 0; i < m; i++)
            rank += addrow(basis[s], H[s][i], 1);
    return n - rank;
}
/* Column elimination in random order. Only a genuine smaller kernel
   element outside the stabilizer space causes rejection. */
static int short_word(int d, int s) {
    syn table[RMAX] = {0};
    mask witness[RMAX];
    int order[NMAX];
    for (int i = 0; i < n; i++)
        order[i] = i;
    for (int i = 0; i < n; i++) {
        int j = i + rnd() % (n - i), q = order[j];
        order[j] = order[i];
        syn v = check[s][q];
        mask a = {{0}};
        flip(&a, q);
        for (;;) {
            if (!v) {
                if (pc(a) < d && addrow(basis[1 - s], a, 0))
                    return 1;
                break;
            }
            int bit = (uint64_t)v ? __builtin_ctzll(v) : 64 + __builtin_ctzll(v >> 64);
            if (!table[bit]) {
                table[bit] = v;
                witness[bit] = a;
                break;
            }
            a = add(a, witness[bit]);
            v ^= table[bit];
        }
    }
    return 0;
}
/* A minimal nontrivial kernel word has no nonempty proper kernel
   subword. At each nonzero syndrome pick an odd check and branch on every
   unused qubit that can repair it. One additional bit flips at most
   degree[s] rows. */
static int bad(syn z, mask chosen, int s, int left) {
    if (!z)
        return addrow(basis[1 - s], chosen, 0);
    if (left == 0 || __builtin_popcountll(z) + __builtin_popcountll(z >> 64) > degree[s] * left)
        return 0;
    int bit = (uint64_t)z ? __builtin_ctzll(z) : 64 + __builtin_ctzll(z >> 64);
    mask u = H[s][bit];
    for (int j = 0; j < 3; j++)
        u.x[j] &= ~chosen.x[j];
    while (1) {
        int q = first(u);
        if (q < 0)
            break;
        flip(&u, q);
        mask next = chosen;
        flip(&next, q);
        if (bad(z ^ check[s][q], next, s, left - 1))
            return 1;
    }
    return 0;
}
/* The full CPM checks are invariant as sets under simultaneous group
   translation, so a minimal support may be translated to residue zero
   in one of the block columns. */
static int shorter(int d) {
    for (int s = 0; s < 2; s++)
        for (int q = 0; q < n; q += p) {
            mask a = {{0}};
            flip(&a, q);
            if (bad(check[s][q], a, s, d - 2))
                return 1;
        }
    return 0;
}
static int gcd(int a, int b) {
    while (b) {
        int t = a % b;
        a = b;
        b = t;
    }
    return a;
}
/* Limit repeated shift differences on the same side to favor lifts
   with few length-four cycles. This is a design filter only. */
static int valid_c4(int *sh, int maxbad) {
    int start[33] = {0};
    for (int i = 0; i < 2 * r; i++)
        start[i + 1] = start[i] + nr[i];
    for (int i = 0; i < 2 * r; i++)
        for (int j = i + 1; j < (i < r ? r : 2 * r); j++) {
            uint64_t seen = 0;
            for (int a = start[i], b = start[j]; a < start[i + 1] && b < start[j + 1];) {
                if (column[a] != column[b]) {
                    if (column[a] < column[b])
                        a++;
                    else
                        b++;
                    continue;
                }
                int v = minus[sh[a++]][sh[b++]];
                uint64_t bit = UINT64_C(1) << v;
                if ((seen & bit) && --maxbad < 0)
                    return 0;
                seen |= bit;
            }
        }
    return 1;
}
/* Normalize the first unit in each cyclic coordinate by multiplication
   by its inverse. Exclude coordinates generating only proper subgroups. */
static int shifts(long z, int *sh) {
    int v[3][DMAX];
    int radix[3] = {A, B, C};
    int unit[3] = {0}, span[3] = {A, B, C};
    for (int i = 0; i < dim; i++) {
        for (int t = 0; t < 3; t++) {
            int m0 = radix[t], a = z % m0;
            z /= m0;
            v[t][i] = a;
            if (!unit[t] && gcd(m0, a) == 1) {
                if (a > 1)
                    return 0;
                unit[t] = 1;
            }
            span[t] = gcd(span[t], a);
        }
    }
    if (span[0] * span[1] * span[2] != 1)
        return 0;
    for (int e = 0; e < edges; e++) {
        int value = 0;
        for (int t = 2; t >= 0; t--) {
            int u = 0;
            for (int i = 0; i < dim; i++)
                u += v[t][i] * coeff[e][i];
            int m0 = radix[t];
            value = value * m0 + (u % m0 + m0) % m0;
        }
        sh[e] = value;
    }
    return 1;
}

static void run(char *slug, int maxbad, int rounds) {
    long total = 1, good = 0, rankok = 0;
    int survive = 0;
    for (int i = 0; i < dim; i++) {
        if (total > LONG_MAX / p)
            exit(2);
        total *= p;
    }
    for (long z = 0; z < total; z++) {
        int sh[EMAX];
        if (!shifts(z, sh))
            continue;
        if (!valid_c4(sh, maxbad))
            continue;
        good++;
        int k = fill(sh);
        if (k < 0)
            exit(2);
        int d = target[k];
        if (!d)
            continue;
        rankok++;
        int pass = 1;
        for (int i = 0; i < rounds; i++)
            if (short_word(d, i & 1)) {
                pass = 0;
                break;
            }
        if (!pass || shorter(d))
            continue;
        for (int i = 0; i < m; i++)
            for (int j = 0; j < m; j++) {
                mask both = H[0][i];
                for (int h = 0; h < 3; h++)
                    both.x[h] &= H[1][j].x[h];
                if (pc(both) & 1)
                    exit(2);
            }
        survive++;
        printf("%s %d %d %d %d %d %d", slug, p, n, k, d, w, r);
        int e = 0;
        for (int i = 0; i < 2 * r; i++) {
            printf(" /");
            for (int b = 0; b < nr[i]; b++, e++)
                printf(" %d:%d", column[e], sh[e]);
        }
        puts("");
        fflush(stdout);
        break; /* First survivor of the focused replay. */
    }
    fprintf(stderr, "%s %d %d %ld %ld %d\n", slug, p, dim, good, rankok, survive);
}
static int number(int low, int high) {
    int a;
    if (scanf("%d", &a) != 1 || a < low || a > high)
        exit(2);
    return a;
}
int main(void) {
    char slug[100];
    while (scanf("%99s", slug) == 1) {
        p = number(2, 63);
        l = number(1, NMAX / p);
        r = number(1, 16);
        w = number(1, 8);
        dim = number(1, DMAX);
        A = number(1, p);
        B = number(1, p);
        C = number(1, p);
        if (A * B * C != p)
            return 2;
        tables();
        n = p * l;
        m = p * r;
        if (m > RMAX || r * 2 * w > EMAX)
            return 2;
        int maxbad = number(0, 1000), rounds = number(0, 100000);
        for (int i = 0; i <= n; i++) {
            target[i] = number(0, 14);
            if (target[i] == 1)
                return 2;
        }
        int counts[2][NMAX] = {{0}};
        degree[0] = degree[1] = edges = 0;
        for (int i = 0; i < 2 * r; i++) {
            nr[i] = number(1, w);
            int prev = -1, s = i >= r;
            for (int j = 0; j < nr[i]; j++) {
                prev = number(prev + 1, l - 1);
                column[edges++] = prev;
                if (++counts[s][prev] > degree[s])
                    degree[s] = counts[s][prev];
            }
        }
        for (int i = 0; i < dim; i++)
            for (int e = 0; e < edges; e++)
                coeff[e][dim - 1 - i] = number(-100000, 100000);
        run(slug, maxbad, rounds);
    }
    return ferror(stdin) ? 2 : 0;
}
