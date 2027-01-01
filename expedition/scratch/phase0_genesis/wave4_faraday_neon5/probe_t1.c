#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define MAXG 168
typedef struct {
    const char *name;
    int n;
    uint8_t mul[MAXG][MAXG];
    uint8_t inv[MAXG];
} Group;

static uint8_t comm(const Group *G, uint8_t a, uint8_t b) {
    return G->mul[G->mul[a][b]][G->mul[G->inv[a]][G->inv[b]]];
}

// Build S_k by permutation generation
static void build_Sn_An(Group *G, const char *name, int k, int only_even) {
    G->name = name;
    int p[6], perms[120][6], np = 0;
    for (int i=0;i<k;i++) p[i]=i;
    // Heap/next_permutation
    while (1) {
        int invc = 0;
        for (int i=0;i<k;i++) for (int j=i+1;j<k;j++) if (p[i]>p[j]) invc++;
        if (!only_even || (invc%2==0)) {
            memcpy(perms[np], p, sizeof(int)*k);
            np++;
        }
        int i = k-2;
        while (i>=0 && p[i]>p[i+1]) i--;
        if (i<0) break;
        int j = k-1;
        while (p[j]<p[i]) j--;
        int t=p[i]; p[i]=p[j]; p[j]=t;
        for (int a=i+1, b=k-1; a<b; a++, b--) { t=p[a]; p[a]=p[b]; p[b]=t; }
    }
    G->n = np;
    for (int a=0;a<np;a++) {
        for (int b=0;b<np;b++) {
            int c[6];
            for (int i=0;i<k;i++) c[i] = perms[a][perms[b][i]];
            int id=-1;
            for (int d=0;d<np;d++) if (memcmp(c, perms[d], sizeof(int)*k)==0) { id=d; break; }
            G->mul[a][b] = (uint8_t)id;
            if (id==0) G->inv[a] = (uint8_t)b;
        }
    }
}

// Build PSL(2, 7) of order 168: 2x2 matrices over F_7 with det=1 mod {+-I}
static void build_PSL2_7(Group *G) {
    G->name = "PSL2_7";
    int mats[168][4], nm = 0;
    for (int a=0;a<7;a++) for (int b=0;b<7;b++) for (int c=0;c<7;c++) for (int d=0;d<7;d++) {
        if ((a*d - b*c + 49)%7 != 1) continue;
        // canonical rep mod +-I: first nonzero entry in {1,2,3}
        int m[4]={a,b,c,d};
        int first=0;
        for (int i=0;i<4;i++) if (m[i]!=0) { first=m[i]; break; }
        if (first > 3) continue;
        memcpy(mats[nm], m, sizeof(m));
        nm++;
    }
    // ensure identity [1,0,0,1] is index 0
    for (int i=0;i<nm;i++) {
        if (mats[i][0]==1 && mats[i][1]==0 && mats[i][2]==0 && mats[i][3]==1) {
            int tmp[4]; memcpy(tmp, mats[0], sizeof(tmp));
            memcpy(mats[0], mats[i], sizeof(tmp)); memcpy(mats[i], tmp, sizeof(tmp));
            break;
        }
    }
    G->n = nm;
    for (int x=0;x<nm;x++) for (int y=0;y<nm;y++) {
        int m[4] = {
            (mats[x][0]*mats[y][0] + mats[x][1]*mats[y][2])%7,
            (mats[x][0]*mats[y][1] + mats[x][1]*mats[y][3])%7,
            (mats[x][2]*mats[y][0] + mats[x][3]*mats[y][2])%7,
            (mats[x][2]*mats[y][1] + mats[x][3]*mats[y][3])%7
        };
        int first=0;
        for (int i=0;i<4;i++) if (m[i]!=0) { first=m[i]; break; }
        if (first > 3) for (int i=0;i<4;i++) m[i] = (7-m[i])%7;
        int id=-1;
        for (int z=0;z<nm;z++) if (memcmp(m, mats[z], sizeof(m))==0) { id=z; break; }
        G->mul[x][y] = (uint8_t)id;
        if (id==0) G->inv[x] = (uint8_t)y;
    }
}

static uint64_t rng_s = 0x123456789abcdef1ULL;
static uint64_t xorshift64(void) {
    uint64_t x = rng_s;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_s = x;
}

static uint8_t apply_rule(const Group *G, int rule, uint8_t l, uint8_t c, uint8_t r) {
    switch (rule) {
        case 0: return G->mul[G->mul[l][G->inv[c]]][r]; // l*c^-1*r
        case 1: return G->mul[comm(G, l, c)][comm(G, c, r)]; // [l,c][c,r]
        case 2: return G->mul[comm(G, l, c)][r]; // [l,c]*r
        case 3: return G->mul[comm(G, l, r)][c]; // [l,r]*c
        case 4: return G->mul[G->mul[l][r]][G->inv[l]]; // l*r*l^-1 (quandle!)
        case 5: return G->mul[G->mul[c][r]][G->inv[l]]; // c*r*l^-1
        case 6: return G->mul[G->inv[c]][G->mul[l][r]]; // c^-1*l*r
    }
    return 0;
}

static int ord_elem(const Group *G, uint8_t x) {
    uint8_t cur = x; int o = 1;
    while (cur != 0) { cur = G->mul[cur][x]; o++; }
    return o;
}

// Test Rule 1 ([l,c][c,r] SYNC) and Rule 2 ([l,c]*r GS) on A5, S5, PSL(2,7)
static void test_deep(const Group *G, int rule, int mode, const char *label) {
    printf("\n=== %s on %s (|G|=%d) ===\n", label, G->name, G->n);
    int Ls[] = {4, 5, 6, 7, 8, 9, 10, 12, 16};
    for (int li=0; li<9; li++) {
        int L = Ls[li];
        int trials = (L <= 10) ? 200 : 100;
        int max_steps = 1500;
        int ov = 0, id_hits = 0, comm_cyc = 0, noncomm_cyc = 0, maxT = 0;
        int pers[64], np = 0;
        uint8_t hist[1505][16];
        for (int tr=0; tr<trials; tr++) {
            uint8_t st[16], nx[16];
            for (int i=0;i<L;i++) st[i] = (uint8_t)(xorshift64() % G->n);
            int found = 0;
            for (int t=0; t<max_steps; t++) {
                memcpy(hist[t], st, L);
                for (int s=0; s<t; s++) {
                    if (memcmp(hist[s], st, L)==0) {
                        int P = t - s;
                        if (s > maxT) maxT = s;
                        int all_id = 1, all_comm = 1;
                        for (int i=0;i<L;i++) {
                            if (st[i]!=0) all_id = 0;
                            if (comm(G, st[i], st[(i+1)%L]) != 0) all_comm = 0;
                        }
                        if (all_id) id_hits++;
                        if (all_comm) comm_cyc++; else noncomm_cyc++;
                        int seen = 0;
                        for (int k=0;k<np;k++) if (pers[k]==P) seen=1;
                        if (!seen && np<64) pers[np++] = P;
                        found = 1; break;
                    }
                }
                if (found) break;
                if (mode == 0) { // SYNC
                    for (int i=0;i<L;i++) nx[i] = apply_rule(G, rule, st[(i+L-1)%L], st[i], st[(i+1)%L]);
                    memcpy(st, nx, L);
                } else { // GS
                    for (int i=0;i<L;i++) st[i] = apply_rule(G, rule, st[(i+L-1)%L], st[i], st[(i+1)%L]);
                }
            }
            if (!found) ov++;
        }
        // sort pers
        for (int a=0;a<np;a++) for (int b=a+1;b<np;b++) if (pers[a]>pers[b]) { int t=pers[a]; pers[a]=pers[b]; pers[b]=t; }
        printf("  L=%2d: ov=%3d/%d maxT=%4d all_id=%3d adj_comm=%3d noncomm=%3d P={", L, ov, trials, maxT, id_hits, comm_cyc, noncomm_cyc);
        for (int k=0;k<np && k<10;k++) printf("%s%d", k?",":"", pers[k]);
        if (np>10) printf(",..");
        printf("}\n");
    }
}

// Verify exact formula for Rule 0 (l*c^-1*r) in GS and EVOD on PSL(2,7)
static void test_rule0_formula(const Group *G) {
    printf("\n=== RULE 0 (l*c^-1*r) EXACT PERIOD FORMULA CHECK on %s (|G|=%d) ===\n", G->name, G->n);
    // GS: check if P | (L-1) * ord(M^L) where M = ?
    // Compute M explicitly! In GS, check what g_i after L-1 steps equals!
    for (int L=4; L<=10; L++) {
        int bad_gs = 0, bad_evod = 0;
        for (int tr=0; tr<200; tr++) {
            uint8_t st[16], cur[16];
            for (int i=0;i<L;i++) st[i] = cur[i] = (uint8_t)(xorshift64() % G->n);
            // step L-1 times in GS
            for (int t=0; t<L-1; t++)
                for (int i=0;i<L;i++) cur[i] = apply_rule(G, 0, cur[(i+L-1)%L], cur[i], cur[(i+1)%L]);
            // check relation between cur and st: is cur[i] = A * st[i] * B?
            // compute A = cur[0] * st[0]^-1, check if A*st[i]*cur[i]^-1 is const? No, check cur[i]*st[i]^-1
            // Also find actual period of GS
            uint8_t run[16]; memcpy(run, st, L);
            int P = 0;
            for (int t=1; t<=2000; t++) {
                for (int i=0;i<L;i++) run[i] = apply_rule(G, 0, run[(i+L-1)%L], run[i], run[(i+1)%L]);
                if (memcmp(run, st, L)==0) { P = t; break; }
            }
            // Check exact candidate monodromy M for GS:
            // Try M = st[0] * st[1]^-1 * ... ? Wait: check order of cur[0]*st[0]^-1?
            // In fact, check if P / gcd(P, L-1) divides ord(x^L) for some element x in G
            // Better: compute exact monodromy M_gs = st[L-1]^-1 * st[0] ... wait, let's test the alternating/shift monodromy!
            if (P == 0) bad_gs++;
            else {
                // check if P divides (L-1) * exp_L where exp_L = lcm of ord(g^L) for g in G
                // Actually let's check cur[i] * st[i]^-1 vs st[i]^-1 * cur[i] on first trial!
                if (tr == 0 && L == 6) {
                    printf("  L=6 GS after 5 steps: ");
                    for (int i=0;i<L;i++) {
                        uint8_t left = G->mul[cur[i]][G->inv[st[i]]];
                        uint8_t right = G->mul[G->inv[st[i]]][cur[i]];
                        printf("[%d:L=%d(o%d),R=%d(o%d)] ", i, left, ord_elem(G,left), right, ord_elem(G,right));
                    }
                    printf("P=%d\n", P);
                }
            }
            // EVOD for even L
            if (L % 2 == 0) {
                memcpy(run, st, L);
                int Pe = 0;
                for (int t=1; t<=2000; t++) {
                    for (int i=0;i<L;i+=2) run[i] = apply_rule(G, 0, run[(i+L-1)%L], run[i], run[(i+1)%L]);
                    for (int i=1;i<L;i+=2) run[i] = apply_rule(G, 0, run[(i+L-1)%L], run[i], run[(i+1)%L]);
                    if (memcmp(run, st, L)==0) { Pe = t; break; }
                }
                // Alternating monodromy M_alt = st[0]^-1 * st[1] * st[2]^-1 * st[3] ... * st[L-1]
                uint8_t Malt = 0;
                for (int i=0;i<L;i+=2) {
                    Malt = G->mul[Malt][G->mul[G->inv[st[i]]][st[i+1]]];
                }
                uint8_t M2 = G->mul[Malt][Malt];
                int o2 = ord_elem(G, M2);
                int bound = (L/2) * o2;
                if (Pe == 0 || bound % Pe != 0) bad_evod++;
            }
        }
        printf("  L=%2d: bad_gs=%d bad_evod((L/2)*ord(M_alt^2))=%d\n", L, bad_gs, bad_evod);
    }
}

int main(void) {
    Group S4, A5, S5, PSL;
    build_Sn_An(&S4, "S4", 4, 0);
    build_Sn_An(&A5, "A5", 5, 1);
    build_Sn_An(&S5, "S5", 5, 0);
    build_PSL2_7(&PSL);

    test_rule0_formula(&PSL);
    test_deep(&A5, 1, 0, "RULE 1: [l,c][c,r] SYNC");
    test_deep(&PSL, 1, 0, "RULE 1: [l,c][c,r] SYNC");
    test_deep(&S4, 2, 1, "RULE 2: [l,c]*r GS");
    test_deep(&A5, 2, 1, "RULE 2: [l,c]*r GS");
    test_deep(&PSL, 2, 1, "RULE 2: [l,c]*r GS");
    test_deep(&A5, 3, 1, "RULE 3: [l,r]*c GS");
    test_deep(&A5, 4, 1, "RULE 4: l*r*l^-1 GS");
    return 0;
}
