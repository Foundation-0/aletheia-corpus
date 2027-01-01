#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

// Deep dissection of Wave-4 Territory 1 Group Ring Automata!
// Groups: C6, S3, Q8, D4, D5, A4, D8 (nilpotent class 3, ord 16!), Heis3 (nilpotent class 2, ord 27!), S4, A5!

typedef struct {
    const char *name;
    int ord;
    uint8_t mul[64][64];
    uint8_t inv[64];
} Group;

static Group G[10];

static void fin(Group *g) {
    for (int a=0;a<g->ord;a++) for (int b=0;b<g->ord;b++) if (g->mul[a][b]==0){g->inv[a]=(uint8_t)b; break;}
}
static void mk_C(Group *g, const char *nm, int m) {
    g->name=nm; g->ord=m;
    for(int a=0;a<m;a++) for(int b=0;b<m;b++) g->mul[a][b]=(uint8_t)((a+b)%m);
    fin(g);
}
static void mk_D(Group *g, const char *nm, int m) {
    g->name=nm; g->ord=2*m;
    for(int a=0;a<2*m;a++) for(int b=0;b<2*m;b++){
        int fa=a>=m, ka=a%m, fb=b>=m, kb=b%m;
        g->mul[a][b]=(uint8_t)((fa^fb)*m + (fb ? (kb-ka+m)%m : (ka+kb)%m));
    }
    fin(g);
}
static void mk_Q8(Group *g) {
    g->name="Q8"; g->ord=8;
    const int bm[4][4]={{0,1,2,3},{1,0,3,2},{2,3,0,1},{3,2,1,0}};
    const int bs[4][4]={{0,0,0,0},{0,1,0,1},{0,1,1,0},{0,0,1,1}};
    for(int a=0;a<8;a++) for(int b=0;b<8;b++) g->mul[a][b]=(uint8_t)((bm[a>>1][b>>1]<<1)|((a&1)^(b&1)^bs[a>>1][b>>1]));
    fin(g);
}
static void mk_Heis3(Group *g) {
    // Upper triangular 3x3 over F_3: (x, y, z) -> id = x + 3y + 9z; (x,y,z)(u,v,w)=(x+u, y+v, z+w+x*v) mod 3
    g->name="Heis3"; g->ord=27;
    for(int a=0;a<27;a++) for(int b=0;b<27;b++){
        int x=a%3, y=(a/3)%3, z=a/9, u=b%3, v=(b/3)%3, w=b/9;
        g->mul[a][b]=(uint8_t)(((x+u)%3) + 3*((y+v)%3) + 9*((z+w+x*v)%3));
    }
    fin(g);
}
static void mk_perm(Group *g, const char *nm, int deg, int even_only) {
    g->name=nm; int perms[120][5], np=0, p[5]={0,1,2,3,4};
    while(1){
        int ic=0; for(int i=0;i<deg;i++) for(int j=i+1;j<deg;j++) if(p[i]>p[j]) ic++;
        if(!even_only||(ic%2==0)){memcpy(perms[np],p,deg*sizeof(int)); np++;}
        int i=deg-2; while(i>=0&&p[i]>=p[i+1]) i--; if(i<0) break;
        int j=deg-1; while(p[j]<=p[i]) j--; int t=p[i];p[i]=p[j];p[j]=t;
        for(int l=i+1,r=deg-1;l<r;l++,r--){t=p[l];p[l]=p[r];p[r]=t;}
    }
    g->ord=np;
    for(int a=0;a<np;a++) for(int b=0;b<np;b++){
        int c[5]; for(int k=0;k<deg;k++) c[k]=perms[a][perms[b][k]];
        for(int idx=0;idx<np;idx++) if(!memcmp(c,perms[idx],deg*sizeof(int))){g->mul[a][b]=(uint8_t)idx;break;}
    }
    fin(g);
}

static inline uint8_t comm(const Group *g, uint8_t x, uint8_t y){
    return g->mul[g->mul[g->mul[x][y]][g->inv[x]]][g->inv[y]];
}
static inline uint64_t sm64(uint64_t *x){
    uint64_t z=(*x+=0x9e3779b97f4a7c15ULL);
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; return z^(z>>31);
}
static uint64_t hst(const uint8_t *s, int L){
    uint64_t h=1469598103934665603ULL; for(int i=0;i<L;i++){h^=s[i]; h*=1099511628211ULL;} return h;
}

static void probe_rule(const char *label, int rule, int mode, int Llist[], int nL) {
    printf("\n=== %s ===\n", label);
    for (int li = 0; li < nL; li++) {
        int L = Llist[li];
        printf("  L=%2d: ", L);
        for (int gi = 0; gi < 10; gi++) {
            const Group *g = &G[gi];
            uint64_t rng = 0x55aaULL ^ (L * 997ULL) ^ (gi * 31337ULL) ^ (rule * 131ULL);
            int pers[32], np = 0, over = 0, maxT = 0, non_id = 0;
            int trials = 100;
            for (int k = 0; k < trials; k++) {
                uint8_t s[20], ns[20];
                for (int i = 0; i < L; i++) s[i] = (uint8_t)(sm64(&rng) % g->ord);
                static uint8_t hist[605][20]; static uint64_t hh[605];
                int per = -1, tr = 0;
                for (int t = 0; t < 600; t++) {
                    memcpy(hist[t], s, L); hh[t] = hst(s, L);
                    for (int j = 0; j < t; j++) if (hh[j]==hh[t] && !memcmp(hist[j], s, L)) { per = t - j; tr = j; break; }
                    if (per > 0) break;
                    if (mode == 0) { // SYNC
                        for (int i = 0; i < L; i++) {
                            uint8_t l=s[(i+L-1)%L], c=s[i], r=s[(i+1)%L];
                            if (rule == 0) ns[i] = g->mul[g->mul[l][g->inv[c]]][r];
                            else if (rule == 1) ns[i] = g->mul[comm(g,l,c)][comm(g,c,r)];
                            else if (rule == 2) ns[i] = g->mul[g->mul[g->mul[l][c]][r]][g->inv[l]];
                            else ns[i] = g->mul[comm(g,l,c)][r];
                        }
                    } else if (mode == 1) { // GS
                        memcpy(ns, s, L);
                        for (int i = 0; i < L; i++) {
                            uint8_t l=ns[(i+L-1)%L], c=ns[i], r=ns[(i+1)%L];
                            if (rule == 0) ns[i] = g->mul[g->mul[l][g->inv[c]]][r];
                            else if (rule == 1) ns[i] = g->mul[comm(g,l,c)][comm(g,c,r)];
                            else if (rule == 2) ns[i] = g->mul[g->mul[g->mul[l][c]][r]][g->inv[l]];
                            else ns[i] = g->mul[comm(g,l,c)][r];
                        }
                    } else { // EVOD
                        uint8_t mid[20]; memcpy(mid, s, L);
                        for (int i = 0; i < L; i += 2) {
                            uint8_t l=s[(i+L-1)%L], c=s[i], r=s[(i+1)%L];
                            if (rule == 0) mid[i] = g->mul[g->mul[l][g->inv[c]]][r];
                            else if (rule == 2) mid[i] = g->mul[g->mul[g->mul[l][c]][r]][g->inv[l]];
                            else mid[i] = g->mul[comm(g,l,c)][r];
                        }
                        memcpy(ns, mid, L);
                        for (int i = 1; i < L; i += 2) {
                            uint8_t l=mid[(i+L-1)%L], c=mid[i], r=mid[(i+1)%L];
                            if (rule == 0) ns[i] = g->mul[g->mul[l][g->inv[c]]][r];
                            else if (rule == 2) ns[i] = g->mul[g->mul[g->mul[l][c]][r]][g->inv[l]];
                            else ns[i] = g->mul[comm(g,l,c)][r];
                        }
                    }
                    memcpy(s, ns, L);
                }
                if (per < 0) over++;
                else {
                    if (tr > maxT) maxT = tr;
                    int seen = 0; for (int j=0;j<np;j++) if (pers[j]==per) seen=1;
                    if (!seen && np < 32) pers[np++] = per;
                    for (int i=0;i<L;i++) if (s[i]!=0) { non_id++; break; }
                }
            }
            for(int a=0;a<np;a++) for(int b=a+1;b<np;b++) if(pers[a]>pers[b]){int t=pers[a];pers[a]=pers[b];pers[b]=t;}
            printf("%s:", g->name);
            if (over) printf("ov%d ", over);
            else {
                printf("T%d{", maxT);
                for (int j=0;j<np&&j<4;j++) printf("%s%d", j?",":"", pers[j]);
                if (np>4) printf(",..");
                printf("} ");
            }
        }
        printf("\n");
    }
}

int main(void) {
    mk_C(&G[0], "C6", 6);
    mk_perm(&G[1], "S3", 3, 0);
    mk_Q8(&G[2]);
    mk_D(&G[3], "D4", 4);
    mk_D(&G[4], "D8", 8);       // nilpotent class 3!
    mk_Heis3(&G[5]);            // nilpotent class 2, odd order 27!
    mk_D(&G[6], "D5", 5);
    mk_perm(&G[7], "A4", 4, 1);
    mk_perm(&G[8], "S4", 4, 0);
    mk_perm(&G[9], "A5", 5, 1);

    int Lall[6] = {4, 5, 6, 7, 8, 9};
    int Leven[4] = {4, 6, 8, 10};
    probe_rule("RULE 0: l*c^-1*r  GS (Gauss-Seidel)", 0, 1, Lall, 6);
    probe_rule("RULE 0: l*c^-1*r  EVOD (Even-Odd)", 0, 2, Leven, 4);
    probe_rule("RULE 3: [l,c]*r   GS (Gauss-Seidel)", 3, 1, Lall, 6);
    probe_rule("RULE 1: [l,c][c,r] SYNC (Solvable vs A5!)", 1, 0, Lall, 6);
    probe_rule("RULE 2: l*c*r*l^-1 GS (Nilpotent Class-2 Cliff!)", 2, 1, Lall, 5);
    return 0;
}
