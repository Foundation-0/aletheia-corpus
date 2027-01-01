#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

typedef __int128 i128;
static i128 iabs128(i128 x) { return x < 0 ? -x : x; }

// 1. C1 2-adic escape hunt: test ALL 2^15 = 32768 residue classes of (x2,x1,x0) mod 32
// Actually test a huge targeted search for longest primitive (not all even) transient of C1!
// Wait: in C1, how many steps until (b,c) odd with b+c == 2 mod 4?
static inline i128 step_c1(i128 x0, i128 x1, i128 x2) {
    return ((x0 & 1) == 0) ? (x0/2 - x1 - x2) : (x0 + x1);
}
static inline i128 step_c4(i128 x0, i128 x1, i128 x2) {
    return ((x0 & 1) == 0) ? (x0/2 - x2) : (x1 + 1);
}

// Check C1 on ALL primitive residue classes (a, b, c) mod 2^k?
// Wait: if we start at (c, 4v, -2v) with c odd, v odd, how does (c, v) evolve mod 2^m?!
// Let's simulate C1 on 2,000,000 random odd-primitive triples up to +-10^15 AND search for long transients!
static int run_c1_tr(i128 a, i128 b, i128 c, int max_steps, int *out_bounces) {
    i128 x2=a, x1=b, x0=c;
    int bounces = 0;
    for (int t=0; t<max_steps; t++) {
        // Check if ALREADY on the period-14 cycle:
        // Wait: (x2, x1, x0) = (-2k, k, -k) with k odd!
        if (x0 == -x1 && x2 == 2*x0 && (x0 & 1) != 0) { *out_bounces = bounces; return t; }
        // Check Case A trigger: x1 odd, x0 odd, ((x0+x1)/2) odd!
        if ((x1 & 1) && (x0 & 1) && (((x0 + x1) >> 1) & 1) == 0) bounces++;
        i128 nx = step_c1(x0, x1, x2);
        if (iabs128(nx) > ((i128)1 << 120)) return -2;
        x2=x1; x1=x0; x0=nx;
    }
    return -1;
}

static int run_c4_check(i128 a, i128 b, i128 c, int max_steps, int *out_tr) {
    i128 x2=a, x1=b, x0=c;
    if (a==0 && b==0 && c==0) { *out_tr = 0; return 1; }
    for (int t=0; t<max_steps; t++) {
        // Unique 7-cycle contains (0, 1, 1)
        if (x2==0 && x1==1 && x0==1) { *out_tr = t; return 7; }
        i128 nx = step_c4(x0, x1, x2);
        if (iabs128(nx) > ((i128)1 << 120)) return -2;
        x2=x1; x1=x0; x0=nx;
    }
    return -1;
}

int main(void) {
    // Part A: C1 2-adic exact search for HIGH-BOUNCE primitive triples!
    printf("=== A. C1 2-ADIC BOUNCE DISTRIBUTION (2,000,000 random primitive triples up to 10^15) ===\n");
    int bhist[64] = {0}, fails=0, maxT=0, maxB=0;
    i128 ba=0, bb=0, bc=0;
    #pragma omp parallel for reduction(+:fails) reduction(max:maxT,maxB)
    for (int i=0; i<2000000; i++) {
        uint64_t s = 0x517cc1b727220a95ULL * (uint64_t)(i + 1) ^ 0x9e3779b97f4a7c15ULL;
        i128 v[3];
        for (int j=0;j<3;j++) {
            s ^= s >> 30; s *= 0xbf58476d1ce4e5b9ULL; s ^= s >> 27; s *= 0x94d049bb133111ebULL; s ^= s >> 31;
            v[j] = (int64_t)(s % 2000000000000001ULL) - 1000000000000000LL;
        }
        v[2] |= 1; // force x0 odd so primitive!
        int bnc = 0;
        int tr = run_c1_tr(v[0], v[1], v[2], 5000, &bnc);
        if (tr < 0) fails++;
        else {
            if (tr > maxT) maxT = tr;
            if (bnc > maxB) {
                #pragma omp critical
                if (bnc > maxB) { maxB = bnc; ba=v[0]; bb=v[1]; bc=v[2]; }
            }
            if (bnc < 64) {
                #pragma omp atomic
                bhist[bnc]++;
            }
        }
    }
    printf("  fails=%d maxT=%d maxBounces=%d\n  bounces histogram:", fails, maxT, maxB);
    for (int b=0; b<=maxB && b<32; b++) if (bhist[b]) printf(" %d:%d", b, bhist[b]);
    printf("\n");

    // Part B: Can we CONSTRUCT an arbitrarily long bounce chain in C1 by 2-adic lifting?!
    // Test: starting from (c, 4v, -2v), check ALL (c, v) odd in [1..255]^2!
    printf("\n=== B. C1 EXHAUSTIVE 2-ADIC LIFT CHECK ON (c, 4v, -2v) ===\n");
    int bhist2[32] = {0}, maxB2 = 0, bc2=0, bv2=0;
    for (int c=1; c<512; c+=2) for (int v=1; v<512; v+=2) {
        int bnc=0;
        int tr = run_c1_tr(c, 4*v, -2*v, 5000, &bnc);
        if (tr < 0) { printf("  FAIL at c=%d v=%d!\n", c, v); }
        if (bnc < 32) bhist2[bnc]++;
        if (bnc > maxB2) { maxB2 = bnc; bc2 = c; bv2 = v; }
    }
    printf("  65536 odd (c,v) in [1..511]^2: maxBounces=%d (at c=%d,v=%d) hist:", maxB2, bc2, bv2);
    for (int b=0; b<=maxB2 && b<20; b++) if (bhist2[b]) printf(" %d:%d", b, bhist2[b]);
    printf("\n");

    // Part C: C4 2,000,000 adversarial tests up to +-10^15 + analyze exact parity cycles of C4!
    printf("\n=== C. C4 2,000,000 MASSIVE STRESS TEST (up to +-10^15) ===\n");
    int c4_fails = 0, c4_maxT = 0;
    #pragma omp parallel for reduction(+:c4_fails) reduction(max:c4_maxT)
    for (int i=0; i<2000000; i++) {
        uint64_t s = 0x2545f4914f6cdd1dULL * (uint64_t)(i + 1) ^ 0x94d049bb133111ebULL;
        i128 v[3];
        for (int j=0;j<3;j++) {
            s ^= s >> 30; s *= 0xbf58476d1ce4e5b9ULL; s ^= s >> 27; s *= 0x94d049bb133111ebULL; s ^= s >> 31;
            int mode = i % 4;
            if (mode == 0) v[j] = (int64_t)(s % 2000000000000001ULL) - 1000000000000000LL;
            else if (mode == 1) v[j] = ((s&1)?1:-1) * ((i128)1 << (s % 50));
            else if (mode == 2) v[j] = ((s&1)?1:-1) * (((i128)1 << (s % 50)) - 1);
            else v[j] = (int64_t)(s % 20000001ULL) - 10000000LL;
        }
        int tr = 0;
        int P = run_c4_check(v[0], v[1], v[2], 10000, &tr);
        if (P <= 0) c4_fails++;
        else if (tr > c4_maxT) c4_maxT = tr;
    }
    printf("  C4 (2,000,000 up to +-10^15): fails=%d maxT=%d\n", c4_fails, c4_maxT);

    // Part D: Check ALL possible 12-step parity words of C4!
    // Wait: in C4, state (x2,x1,x0):
    //   if x0 even: M_0 = [[0,1,0],[0,0,1],[-1,0,1/2]]  (det = 1/2? Wait: det([[0,1,0],[0,0,1],[-1,0,1/2]]) = -1!!)
    //   if x0 odd:  M_1 = [[0,1,0],[0,0,1],[0,1,0]]     (rank 2, det = 0!! Drops x2 AND x0!)
    // WAIT A SECOND! Look at the transition graph on 3-bit parities (p2,p1,p0) in C4:
    //   if p0 == 1 (odd): next p = (p1 + 1) mod 2! DETERMINISTIC!!
    //   if p0 == 0 (even): next p = (x0/2 - x2) mod 2 -> CAN BE 0 OR 1!
    // So any valid parity word can have at most TWO consecutive 1s?! Check:
    //   (*, 0, 1) -> (0, 1, 1) -> (1, 1, 0)! (2 consecutive 1s, then MUST be 0!)
    //   (*, 1, 1) -> (1, 1, 0)! (MUST be 0!)
    // Wait: what if we stay in ALL 0s forever?! M_0 = [[0,1,0],[0,0,1],[-1,0,1/2]]!
    // What are the eigenvalues of M_0?! lam^3 - (1/2)lam^2 + 1 = 0 -> 2*lam^3 - lam^2 + 2 = 0!
    // Check its roots: at lam=-1: -2-1+2=-1; at lam=-0.8: -1.024-0.64+2=+0.336 -> real root ~ -0.85,
    // product of roots = -1 -> complex roots have |lam| = 1/sqrt(0.85) = 1.084 > 1!!
    // SO M_0 ALONE EXPANDS OVER R, YET CONTRACTS 2-ADICALLY (v_2(x0) drops by 1 at every 0-step)!
    printf("\n=== D. C4 ALL-EVEN 2^m SCALING TEST ===\n");
    for (int m=1; m<=30; m+=5) {
        i128 s = (i128)1 << m;
        int tr = 0;
        int P = run_c4_check(s, s, s, 20000, &tr);
        printf("  (2^%2d, 2^%2d, 2^%2d) -> P=%d tr=%d\n", m, m, m, P, tr);
    }
    return 0;
}
