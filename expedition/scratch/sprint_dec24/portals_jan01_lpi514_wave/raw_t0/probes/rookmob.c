/* rookmob.c — brute-force max rook mobility M(h,w) over all board subsets.
 * Usage: rookmob h w [identity_check]
 * Move model: a rook may move to any EMPTY cell in its row/column with no
 * rook strictly between (rooks block, no capture). V = total moves.
 * With identity_check=1, also verifies 4hw - V = 4q + P on every subset
 * (P = number of empty directed prefixes from each end of each row/column).
 * Prints: M <value> <argmax subset bitmask> and IDENTITY OK/FAIL.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int h, w, N;
static uint64_t full;

static int moves_of(uint64_t S, int *qp, int *Pp) {
    /* returns V; optionally q and P */
    int V = 0, q = 0, P = 0;
    for (int r = 0; r < h; r++) {
        for (int c = 0; c < w; c++) {
            int idx = r * w + c;
            if (!((S >> idx) & 1)) continue;
            q++;
            /* four directions */
            /* left */
            for (int cc = c - 1; cc >= 0; cc--) {
                int j = r * w + cc;
                if ((S >> j) & 1) break;
                V++;
            }
            for (int cc = c + 1; cc < w; cc++) {
                int j = r * w + cc;
                if ((S >> j) & 1) break;
                V++;
            }
            for (int rr = r - 1; rr >= 0; rr--) {
                int j = rr * w + c;
                if ((S >> j) & 1) break;
                V++;
            }
            for (int rr = r + 1; rr < h; rr++) {
                int j = rr * w + c;
                if ((S >> j) & 1) break;
                V++;
            }
        }
    }
    if (Pp) {
        /* empty directed prefixes: from each end of each row and column,
           all nonempty prefixes; count those containing no rook */
        for (int r = 0; r < h; r++) {
            /* row r, from left: prefixes of length 1..w */
            int seen = 0;
            for (int c = 0; c < w; c++) {
                if ((S >> (r * w + c)) & 1) seen = 1;
                if (!seen) P++;
            }
            seen = 0;
            for (int c = w - 1; c >= 0; c--) {
                if ((S >> (r * w + c)) & 1) seen = 1;
                if (!seen) P++;
            }
        }
        for (int c = 0; c < w; c++) {
            int seen = 0;
            for (int r = 0; r < h; r++) {
                if ((S >> (r * w + c)) & 1) seen = 1;
                if (!seen) P++;
            }
            seen = 0;
            for (int r = h - 1; r >= 0; r--) {
                if ((S >> (r * w + c)) & 1) seen = 1;
                if (!seen) P++;
            }
        }
        *qp = q; *Pp = P;
    }
    return V;
}

int main(int argc, char **argv) {
    h = atoi(argv[1]); w = atoi(argv[2]);
    int idcheck = argc > 3 ? atoi(argv[3]) : 0;
    N = h * w;
    if (N > 63) { fprintf(stderr, "too many cells\n"); return 1; }
    full = (N == 64) ? ~0ULL : ((1ULL << N) - 1);
    int best = -1; uint64_t bestS = 0;
    int idfail = 0;
    for (uint64_t S = 0; ; S++) {
        int q, P;
        int V = moves_of(S, idcheck ? &q : NULL, idcheck ? &P : NULL);
        if (idcheck) {
            if (4 * h * w - V != 4 * q + P) {
                if (idfail < 5) printf("IDENTITY FAIL S=%llu V=%d q=%d P=%d lhs=%d rhs=%d\n",
                                       (unsigned long long)S, V, q, P, 4*h*w - V, 4*q + P);
                idfail++;
            }
        }
        if (V > best) { best = V; bestS = S; }
        if (S == full) break;
    }
    printf("M %d %llu\n", best, (unsigned long long)bestS);
    if (idcheck) printf("IDENTITY %s (%d failures)\n", idfail ? "FAIL" : "OK", idfail);
    return 0;
}
