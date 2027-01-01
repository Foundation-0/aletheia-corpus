#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

// Territory 2 Wild Miner:
// W1: Circular (Ring) 2-Rule Binary Semi-Thue Automata (width 3 on Z/L Z, leftmost-first from 0)
// W2: Context-Mutating Self-Modifying Binary Ring Rewriter!
//     State: (ring s of length L, active 3-bit pattern p, target 3-bit pattern q)
//     At each step: scan ring from i=0..L-1 for first match of p; replace with q;
//     mutate (p, q) deterministically using the adjacent bit s[(i+3)%L]!
// W3: Check if Rule C from 2E really is a 2-line homomorphism (GUILLOTINE CHECK) AND
//     hunt for NON-CONFLUENT 2-rule ternary (or 3-rule binary) string/combinator systems
//     with GENUINE non-homomorphic hidden invariants!

static void sweep_W1_ring_semithue() {
    printf("=== W1: CIRCULAR (RING) 2-RULE BINARY WIDTH-3 REWRITE AUTOMATA (L=6..10) ===\n");
    int ra[56], rb[56], nr = 0;
    for (int a = 0; a < 8; a++)
        for (int b = 0; b < 8; b++)
            if (a != b) { ra[nr] = a; rb[nr] = b; nr++; }

    #pragma omp parallel for schedule(dynamic)
    for (int idx = 0; idx < nr * (nr - 1) / 2; idx++) {
        int r0 = 0, rem = idx;
        while (rem >= nr - 1 - r0) { rem -= (nr - 1 - r0); r0++; }
        int r1 = r0 + 1 + rem;
        int a0 = ra[r0], b0 = rb[r0], a1 = ra[r1], b1 = rb[r1];
        // Skip trivial Hamming-monotone pairs (both increase or both decrease popcount)
        int d0 = __builtin_popcount(b0) - __builtin_popcount(a0);
        int d1 = __builtin_popcount(b1) - __builtin_popcount(a1);
        if ((d0 > 0 && d1 > 0) || (d0 < 0 && d1 < 0)) continue;
        // Skip direct inverse
        if (a0 == b1 && b0 == a1) continue;

        int maxT[11] = {0}, cycs[11] = {0}, maxP[11] = {0}, nP[11] = {0};
        int pers[11][32];
        int skip = 0;
        for (int L = 6; L <= 10; L++) {
            int N = 1 << L;
            uint32_t mask = (1U << L) - 1;
            static __thread int vis[2048], st[2048], stamp = 0;
            for (int s0 = 0; s0 < N; s0++) {
                stamp++;
                if (stamp > 1000000000) { memset(vis, 0, sizeof(vis)); stamp = 1; }
                uint32_t s = s0; int t = 0;
                while (1) {
                    if (vis[s] == stamp) {
                        int per = t - st[s];
                        cycs[L]++;
                        if (per > maxP[L]) maxP[L] = per;
                        int seen = 0; for (int k = 0; k < nP[L]; k++) if (pers[L][k] == per) seen = 1;
                        if (!seen && nP[L] < 32) pers[L][nP[L]++] = per;
                        if (t > maxT[L]) maxT[L] = t;
                        break;
                    }
                    vis[s] = stamp; st[s] = t;
                    int mv = 0;
                    for (int i = 0; i < L; i++) {
                        int w = ((s >> i) & 1) | (((s >> ((i+1)%L)) & 1) << 1) | (((s >> ((i+2)%L)) & 1) << 2);
                        int rep = -1;
                        if (w == a0) rep = b0;
                        else if (w == a1) rep = b1;
                        if (rep >= 0) {
                            for (int b = 0; b < 3; b++) {
                                int pos = (i + b) % L;
                                if ((rep >> b) & 1) s |= (1U << pos); else s &= ~(1U << pos);
                            }
                            mv = 1; break;
                        }
                    }
                    if (!mv) { if (t > maxT[L]) maxT[L] = t; break; }
                    t++;
                }
            }
            if (L == 7 && cycs[7] > 0 && (maxP[7] < 6 || nP[7] > 6) && maxT[7] < 40) { skip = 1; break; }
            if (L == 7 && cycs[7] == 0 && maxT[7] < 16) { skip = 1; break; }
        }
        if (skip) continue;

        int hit = 0;
        // (1) Universal termination on RINGS despite non-weight-monotone rules, with huge growing steps!
        if (cycs[6]==0 && cycs[7]==0 && cycs[8]==0 && cycs[9]==0 && cycs[10]==0 && maxT[10] >= 40) hit = 1;
        // (2) High exact quantized period across L=6..10 (e.g. period = f(L)!)
        if (cycs[10] >= 500 && maxP[10] >= 8 && nP[8] <= 4 && nP[9] <= 4 && nP[10] <= 4) hit = 2;
        // (3) Super-explosive transient (>= 200 on L=10!) with exact termination or quantized period!
        if (maxT[10] >= 200 && (cycs[10] == 0 || nP[10] <= 4)) hit = 3;
        if (hit) {
            #pragma omp critical
            {
                printf("[W1 hit=%d] (%d->%d, %d->%d) | L6:T=%d C=%d Pmax=%d | L8:T=%d C=%d P={",
                    hit, a0, b0, a1, b1, maxT[6], cycs[6], maxP[6], maxT[8], cycs[8]);
                for (int k=0;k<nP[8]&&k<6;k++) printf("%s%d",k?",":"",pers[8][k]);
                printf("} | L9:T=%d C=%d P={", maxT[9], cycs[9]);
                for (int k=0;k<nP[9]&&k<6;k++) printf("%s%d",k?",":"",pers[9][k]);
                printf("} | L10:T=%d C=%d P={", maxT[10], cycs[10]);
                for (int k=0;k<nP[10]&&k<6;k++) printf("%s%d",k?",":"",pers[10][k]);
                printf("}\n");
            }
        }
    }
}

// W2: Non-Erasing Combinator Algebra (Overlapping 2-rule SKI-like / Tree-String Rewriter on {0,1,2}^L):
//     2-rule width-2 on CIRCULAR RING {0,1,2}^L (L=4,5,6,7), hunting for exact period quantization or universal termination!
static void sweep_W2_ternary_ring() {
    printf("\n=== W2: CIRCULAR (RING) 2-RULE TERNARY WIDTH-2 REWRITE AUTOMATA (L=4..7) ===\n");
    int ra[72], rb[72], nr = 0;
    for (int a = 0; a < 9; a++)
        for (int b = 0; b < 9; b++)
            if (a != b) { ra[nr] = a; rb[nr] = b; nr++; }
    static const int P3[9] = {1, 3, 9, 27, 81, 243, 729, 2187, 6561};

    #pragma omp parallel for schedule(dynamic)
    for (int idx = 0; idx < nr * (nr - 1) / 2; idx++) {
        int r0 = 0, rem = idx;
        while (rem >= nr - 1 - r0) { rem -= (nr - 1 - r0); r0++; }
        int r1 = r0 + 1 + rem;
        int a0 = ra[r0], b0 = rb[r0], a1 = ra[r1], b1 = rb[r1];
        if (a0 % 3 != 0 && a0 / 3 != 0) continue; // symmetry
        if (a0 == b1 && b0 == a1) continue;
        // Skip trivial symbol-sum monotone
        int s0 = (b0%3 + b0/3) - (a0%3 + a0/3);
        int s1 = (b1%3 + b1/3) - (a1%3 + a1/3);
        if ((s0 > 0 && s1 > 0) || (s0 < 0 && s1 < 0)) continue;

        int maxT[8] = {0}, cycs[8] = {0}, maxP[8] = {0}, nP[8] = {0};
        int pers[8][32];
        int skip = 0;
        for (int L = 4; L <= 7; L++) {
            int N = P3[L];
            static __thread int vis[2500], st[2500], stamp = 0;
            for (int init = 0; init < N; init++) {
                stamp++;
                if (stamp > 1000000000) { memset(vis, 0, sizeof(vis)); stamp = 1; }
                int s = init, t = 0;
                while (1) {
                    if (vis[s] == stamp) {
                        int per = t - st[s];
                        cycs[L]++;
                        if (per > maxP[L]) maxP[L] = per;
                        int seen = 0; for (int k = 0; k < nP[L]; k++) if (pers[L][k] == per) seen = 1;
                        if (!seen && nP[L] < 32) pers[L][nP[L]++] = per;
                        if (t > maxT[L]) maxT[L] = t;
                        break;
                    }
                    vis[s] = stamp; st[s] = t;
                    int mv = 0;
                    for (int i = 0; i < L; i++) {
                        int j = (i + 1) % L;
                        int d0 = (s / P3[i]) % 3, d1 = (s / P3[j]) % 3;
                        int w = d0 + 3 * d1;
                        int rep = -1;
                        if (w == a0) rep = b0;
                        else if (w == a1) rep = b1;
                        if (rep >= 0) {
                            s += ((rep % 3) - d0) * P3[i] + ((rep / 3) - d1) * P3[j];
                            mv = 1; break;
                        }
                    }
                    if (!mv) { if (t > maxT[L]) maxT[L] = t; break; }
                    t++;
                }
            }
            if (L == 5 && cycs[5] > 0 && (maxP[5] < 5 || nP[5] > 5) && maxT[5] < 35) { skip = 1; break; }
            if (L == 5 && cycs[5] == 0 && maxT[5] < 18) { skip = 1; break; }
        }
        if (skip) continue;

        int hit = 0;
        if (cycs[4]==0 && cycs[5]==0 && cycs[6]==0 && cycs[7]==0 && maxT[7] >= 40) hit = 1;
        if (cycs[7] >= 1000 && maxP[7] >= 6 && nP[5] <= 4 && nP[6] <= 4 && nP[7] <= 4) hit = 2;
        if (maxT[7] >= 150 && (cycs[7] == 0 || nP[7] <= 4)) hit = 3;
        if (hit) {
            #pragma omp critical
            {
                printf("[W2 hit=%d] (%d%d->%d%d, %d%d->%d%d) | L5:T=%d C=%d P={",
                    hit, a0%3,a0/3,b0%3,b0/3, a1%3,a1/3,b1%3,b1/3, maxT[5], cycs[5]);
                for (int k=0;k<nP[5]&&k<6;k++) printf("%s%d",k?",":"",pers[5][k]);
                printf("} | L6:T=%d C=%d P={", maxT[6], cycs[6]);
                for (int k=0;k<nP[6]&&k<6;k++) printf("%s%d",k?",":"",pers[6][k]);
                printf("} | L7:T=%d C=%d P={", maxT[7], cycs[7]);
                for (int k=0;k<nP[7]&&k<6;k++) printf("%s%d",k?",":"",pers[7][k]);
                printf("}\n");
            }
        }
    }
}

int main() {
    sweep_W1_ring_semithue();
    sweep_W2_ternary_ring();
    return 0;
}
