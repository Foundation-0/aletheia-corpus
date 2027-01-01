#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define MAXG 360
typedef struct {
    const char *name;
    int n;
    uint16_t mul[MAXG][MAXG];
    uint16_t inv[MAXG];
} Group;

static uint16_t comm(const Group *G, uint16_t a, uint16_t b) {
    return G->mul[G->mul[a][b]][G->mul[G->inv[a]][G->inv[b]]];
}

static void build_Sn_An(Group *G, const char *name, int k, int only_even) {
    G->name = name;
    int p[6], perms[360][6], np = 0;
    for (int i=0;i<k;i++) p[i]=i;
    while (1) {
        int invc = 0;
        for (int i=0;i<k;i++) for (int j=i+1;j<k;j++) if (p[i]>p[j]) invc++;
        if (!only_even || (invc%2==0)) { memcpy(perms[np], p, sizeof(int)*k); np++; }
        int i = k-2;
        while (i>=0 && p[i]>p[i+1]) i--;
        if (i<0) break;
        int j = k-1;
        while (p[j]<p[i]) j--;
        int t=p[i]; p[i]=p[j]; p[j]=t;
        for (int a=i+1, b=k-1; a<b; a++, b--) { t=p[a]; p[a]=p[b]; p[b]=t; }
    }
    G->n = np;
    for (int a=0;a<np;a++) for (int b=0;b<np;b++) {
        int c[6];
        for (int i=0;i<k;i++) c[i] = perms[a][perms[b][i]];
        int id=-1;
        for (int d=0;d<np;d++) if (memcmp(c, perms[d], sizeof(int)*k)==0) { id=d; break; }
        G->mul[a][b] = (uint16_t)id;
        if (id==0) G->inv[a] = (uint16_t)b;
    }
}

static void build_PSL2_p(Group *G, const char *name, int p, int quotient_pm) {
    G->name = name;
    int mats[360][4], nm = 0;
    for (int a=0;a<p;a++) for (int b=0;b<p;b++) for (int c=0;c<p;c++) for (int d=0;d<p;d++) {
        if ((a*d - b*c + p*p)%p != 1) continue;
        int m[4]={a,b,c,d};
        if (quotient_pm) {
            int first=0;
            for (int i=0;i<4;i++) if (m[i]!=0) { first=m[i]; break; }
            if (first > p/2) continue;
        }
        memcpy(mats[nm], m, sizeof(m)); nm++;
    }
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
            (mats[x][0]*mats[y][0] + mats[x][1]*mats[y][2])%p,
            (mats[x][0]*mats[y][1] + mats[x][1]*mats[y][3])%p,
            (mats[x][2]*mats[y][0] + mats[x][3]*mats[y][2])%p,
            (mats[x][2]*mats[y][1] + mats[x][3]*mats[y][3])%p
        };
        if (quotient_pm) {
            int first=0;
            for (int i=0;i<4;i++) if (m[i]!=0) { first=m[i]; break; }
            if (first > p/2) for (int i=0;i<4;i++) m[i] = (p-m[i])%p;
        }
        int id=-1;
        for (int z=0;z<nm;z++) if (memcmp(m, mats[z], sizeof(m))==0) { id=z; break; }
        G->mul[x][y] = (uint16_t)id;
        if (id==0) G->inv[x] = (uint16_t)y;
    }
}

static int ord_elem(const Group *G, uint16_t x) {
    uint16_t cur = x; int o = 1;
    while (cur != 0) { cur = G->mul[cur][x]; o++; }
    return o;
}

static uint64_t rng_s = 0xabcdef1234567891ULL;
static uint64_t xorshift64(void) {
    uint64_t x = rng_s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return rng_s = x;
}

static void inspect_rule1(const Group *G, int L, int trials) {
    int max_steps = 400;
    uint16_t hist[405][40];
    int ov = 0, id_cnt = 0, maxT = 0;
    int pers[64], pcnt[64], np = 0;
    int printed = 0;
    for (int tr=0; tr<trials; tr++) {
        uint16_t st[40], nx[40];
        for (int i=0;i<L;i++) st[i] = (uint16_t)(xorshift64() % G->n);
        int found = 0;
        for (int t=0; t<max_steps; t++) {
            memcpy(hist[t], st, L*sizeof(uint16_t));
            for (int s=0; s<t; s++) {
                if (memcmp(hist[s], st, L*sizeof(uint16_t))==0) {
                    int P = t - s;
                    if (s > maxT) maxT = s;
                    int nz = 0;
                    for (int i=0;i<L;i++) if (st[i]!=0) nz++;
                    if (nz == 0) id_cnt++;
                    int idx = -1;
                    for (int k=0;k<np;k++) if (pers[k]==P) { idx=k; break; }
                    if (idx==-1 && np<64) { pers[np]=P; pcnt[np]=1; np++; }
                    else if (idx!=-1) pcnt[idx]++;
                    if (P > 1 && printed < 2) {
                        printed++;
                        printf("    sample cycle (%s, L=%d, T=%d, P=%d, nonzero=%d):\n", G->name, L, s, P, nz);
                        for (int step=0; step<P && step<4; step++) {
                            printf("      t+%d: [", step);
                            for (int i=0;i<L;i++) printf("%s%d(o%d)", i?",":"", hist[s+step][i], ord_elem(G, hist[s+step][i]));
                            printf("]\n");
                        }
                    }
                    found = 1; break;
                }
            }
            if (found) break;
            for (int i=0;i<L;i++) nx[i] = G->mul[comm(G, st[(i+L-1)%L], st[i])][comm(G, st[i], st[(i+1)%L])];
            memcpy(st, nx, L*sizeof(uint16_t));
        }
        if (!found) ov++;
    }
    printf("  %-8s L=%2d: ov=%3d/%d maxT=%3d id=%3d periods:", G->name, L, ov, trials, maxT, id_cnt);
    for (int k=0;k<np;k++) printf(" %d:%d", pers[k], pcnt[k]);
    printf("\n");
}

int main(void) {
    static Group A5, S5, SL2_5, PSL2_7, A6;
    build_Sn_An(&A5, "A5", 5, 1);
    build_Sn_An(&S5, "S5", 5, 0);
    build_PSL2_p(&SL2_5, "SL2_5", 5, 0);
    build_PSL2_p(&PSL2_7, "PSL2_7", 7, 1);
    build_Sn_An(&A6, "A6", 6, 1);

    printf("=== RULE 1: g_i' = [g_{i-1}, g_i][g_i, g_{i+1}] SYNC ON NON-SOLVABLE GROUPS ===\n");
    Group *Gs[] = {&A5, &S5, &SL2_5, &PSL2_7, &A6};
    for (int gi=0; gi<5; gi++) {
        int Ls[] = {6, 10, 20, 32};
        for (int li=0; li<4; li++) inspect_rule1(Gs[gi], Ls[li], (Ls[li]<=10)?100:40);
    }

    // ALSO check exact 2-element island map (x,y) -> (x[x,y]x^-1, [x,y]) on A5 and PSL(2,7)!
    printf("\n=== PURE 2-ELEMENT COMMUTATOR MAP (x,y) -> (x[x,y]x^-1, [x,y]) ===\n");
    Group *G2s[] = {&A5, &PSL2_7, &A6};
    for (int gi=0; gi<3; gi++) {
        Group *G = G2s[gi];
        int pers[64], pcnt[64], np = 0, ov = 0, maxT = 0;
        for (int tr=0; tr<2000; tr++) {
            uint16_t x = (uint16_t)(xorshift64()%G->n), y = (uint16_t)(xorshift64()%G->n);
            uint16_t hx[200], hy[200];
            int found = 0;
            for (int t=0; t<200; t++) {
                hx[t]=x; hy[t]=y;
                for (int s=0; s<t; s++) if (hx[s]==x && hy[s]==y) {
                    int P = t-s; if (s>maxT) maxT=s;
                    int idx=-1; for (int k=0;k<np;k++) if (pers[k]==P) { idx=k; break; }
                    if (idx==-1 && np<64) { pers[np]=P; pcnt[np]=1; np++; } else if (idx!=-1) pcnt[idx]++;
                    found=1; break;
                }
                if (found) break;
                uint16_t c = comm(G, x, y);
                x = G->mul[G->mul[x][c]][G->inv[x]];
                y = c;
            }
            if (!found) ov++;
        }
        printf("  %-8s (2000 pairs): ov=%d maxT=%d periods:", G->name, ov, maxT);
        for (int k=0;k<np;k++) printf(" %d:%d", pers[k], pcnt[k]);
        printf("\n");
    }
    return 0;
}
