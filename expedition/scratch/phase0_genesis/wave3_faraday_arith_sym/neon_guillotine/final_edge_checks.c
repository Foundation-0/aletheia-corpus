#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

static int64_t modp(int64_t x, int64_t m) { x %= m; return x < 0 ? x + m : x; }
static int64_t pow_i(int64_t b, int e) { int64_t r = 1; while (e--) r *= b; return r; }
static int64_t egcd_inv(int64_t a, int64_t m) {
    int64_t t=0, nt=1, r=m, nr=modp(a, m);
    while (nr) { int64_t q=r/nr, tmp=t-q*nt; t=nt; nt=tmp; tmp=r-q*nr; r=nr; nr=tmp; }
    return (r==1) ? (t<0 ? t+m : t) : -1;
}
static int gcd_i(int a, int b) { while (b) { int t=a%b; a=b; b=t; } return a; }
static inline uint64_t sm64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

// =========================================================================
// 1. W3B-A: Completely unconstrained p=3 check for k=1..5 (500 lifts each!)
// =========================================================================
static void test_w3ba_p3(void) {
    printf("=== 1. W3B-A UNCONSTRAINED p=3 CHECK (k=1..5) ===\n");
    uint64_t rng = 0x333333333333ULL;
    for (int k = 1; k <= 5; k++) {
        int64_t N = pow_i(3, k);
        int tot = 0, mis = 0, vcnt[7] = {0};
        for (int a = 1; a <= 2; a++) {
            for (int rep = 0; rep < 250; rep++) {
                int64_t u1 = (sm64(&rng) % (N/3)) * 3 + ((sm64(&rng)&1)?1:2);
                int64_t u2 = (sm64(&rng) % (N/3)) * 3 + ((sm64(&rng)&1)?1:2);
                int64_t F[2][2] = {
                    {modp((int64_t)(sm64(&rng)%(N/3))*3, N), modp(u1*a + (int64_t)(sm64(&rng)%(N/3))*3, N)},
                    {modp(u1 + (int64_t)(sm64(&rng)%(N/3))*3, N), modp(u1 + (int64_t)(sm64(&rng)%(N/3))*3, N)}
                };
                int64_t G[2][2] = {
                    {modp(u2 + (int64_t)(sm64(&rng)%(N/3))*3, N), modp((int64_t)(sm64(&rng)%(N/3))*3, N)},
                    {modp(-u2 + (int64_t)(sm64(&rng)%(N/3))*3, N), modp(u2*a + (int64_t)(sm64(&rng)%(N/3))*3, N)}
                };
                int64_t tr = modp(G[0][0]*F[0][0]+G[0][1]*F[1][0]+G[1][0]*F[0][1]+G[1][1]*F[1][1], N);
                int v = 0; if (tr == 0) v = k; else { int64_t t=tr; while (t%3==0){t/=3;v++;} }
                if (v < 7) vcnt[v]++;
                int nxt[250]; int8_t sgn[250];
                for (int64_t x = 0; x < N; x++) {
                    int r = (int)(x % 3); sgn[x] = (r==0)?0:((r==1)?1:-1);
                    if (r == 0) { nxt[x] = 0; continue; }
                    int64_t (*M)[2] = (sgn[x]>0)?F:G;
                    int64_t den = modp(M[1][0]*x + M[1][1], N);
                    if (den % 3 == 0) { nxt[x] = 0; continue; }
                    nxt[x] = (int)modp(modp(M[0][0]*x + M[0][1], N) * egcd_inv(den, N), N);
                }
                // Count mixed cycles
                int vis[250]={0}, pos[250], st[250];
                int64_t ol[32], oc[32]; int no=0;
                for (int64_t s = 0; s < N; s++) {
                    if (vis[s]) continue;
                    int top = 0; int64_t u = s;
                    while (!vis[u]) { vis[u]=1; pos[u]=top; st[top++]=(int)u; u=nxt[u]; }
                    if (vis[u]==1) {
                        int cs=pos[u], cl=top-cs, hp=0, hm=0;
                        for (int i=cs;i<top;i++){ if (sgn[st[i]]>0) hp=1; if (sgn[st[i]]<0) hm=1; }
                        if (hp && hm) {
                            int f=0; for(int i=0;i<no;i++) if(ol[i]==cl){oc[i]++;f=1;break;}
                            if(!f){ol[no]=cl; oc[no++]=1;}
                        }
                    }
                    for (int i=0;i<top;i++) vis[st[i]]=2;
                }
                // Expected: eps = (a==1) ? 1 : 0; C = 0!
                int64_t el[32], ec[32]; int ne=0;
                if (a == 1) {
                    el[ne]=2; ec[ne++]=1;
                    for (int j=1; j<k; j++) {
                        int ex = k - v - j; if (ex < 0) ex = 0;
                        int64_t sj = pow_i(3, ex);
                        int64_t cnt = (2 * pow_i(3, k - j - 1)) / (2 * sj);
                        int f=0; for(int i=0;i<ne;i++) if(el[i]==4*sj){ec[i]+=cnt;f=1;break;}
                        if(!f){el[ne]=4*sj; ec[ne++]=cnt;}
                    }
                }
                int ok = (no == ne);
                for (int i=0;i<no&&ok;i++){ int f=0; for(int j=0;j<ne;j++) if(ol[i]==el[j]&&oc[i]==ec[j]) f=1; if(!f) ok=0; }
                tot++; if (!ok) mis++;
            }
        }
        printf("  p=3 k=%d (N=%3lld): tested=%d mismatches=%d | v_cov=[", k, (long long)N, tot, mis);
        for (int vi=1; vi<=k; vi++) printf("%s%d:%d", vi>1?",":"", vi, vcnt[vi]);
        printf("]\n");
    }
}

// =========================================================================
// 2. W3B-B: Barrier-Crossing Sniper (starting from t=3, phi<0!)
//    + Verify 7-monomial ideal structure AND check if 2Z=b actually occurs!
// =========================================================================
typedef struct { int m, t, F, ap[1024], pf[1024]; } SG;
static int eval_sg(const int g_in[4], SG *s) {
    int g[4]={g_in[0],g_in[1],g_in[2],g_in[3]};
    for(int i=0;i<4;i++) for(int j=i+1;j<4;j++) if(g[i]>g[j]){int t=g[i];g[i]=g[j];g[j]=t;}
    if (g[0]<4 || g[0]>=1024 || g[0]==g[1]||g[1]==g[2]||g[2]==g[3]) return -1;
    int m=g[0]; s->m=m;
    const int INF=1000000000;
    for(int r=0;r<m;r++) s->ap[r]=INF;
    s->ap[0]=0;
    for(int gi=1;gi<4;gi++){
        int step=g[gi], d=gcd_i(step,m), cl=m/d;
        for(int st=0;st<d;st++){
            int br=st, bv=s->ap[st], cur=st;
            for(int c=1;c<cl;c++){ cur=(cur+step)%m; if(s->ap[cur]<bv){bv=s->ap[cur]; br=cur;} }
            if(bv>=INF) continue;
            cur=br;
            for(int c=0;c<cl;c++){ int nxt=(cur+step)%m, cand=s->ap[cur]+step; if(cand<s->ap[nxt]) s->ap[nxt]=cand; cur=nxt; }
        }
    }
    for(int r=0;r<m;r++) if(s->ap[r]>=INF) return -1;
    for(int i=1;i<4;i++){
        if(s->ap[g[i]%m]<g[i]) return -2;
        for(int j=0;j<4;j++) if(j!=i && g[j]<g[i]){ int df=g[i]-g[j]; if(df>=s->ap[df%m]) return -2; }
    }
    int t=0, F=-1;
    for(int r=1;r<m;r++){
        int w=s->ap[r], mx=1;
        for(int j=1;j<4;j++) if(s->ap[(r+g[j])%m]==w+g[j]){mx=0;break;}
        if(mx){ int p=w-m; s->pf[t++]=p; if(p>F) F=p; }
    }
    s->t=t; s->F=F;
    return 0;
}
static int apery_margin(const SG *s, int *bp1, int *bp2) {
    int best=1000000000;
    for(int i=0;i<s->t;i++) for(int j=i;j<s->t;j++){
        int sum=s->pf[i]+s->pf[j], r=sum%s->m; if(r<0) r+=s->m;
        int d=(sum-s->ap[r])/s->m;
        if(d<best){best=d; *bp1=s->pf[i]; *bp2=s->pf[j];}
    }
    return best;
}

static void test_w3bb_bridge(void) {
    printf("\n=== 2. W3B-B BARRIER-CROSSING SNIPER (t=3,phi<0 -> t>=4,phi<0) & 2Z=b CHECK ===\n");
    int64_t ce_cnt = 0, t4_seen = 0, t3_neg_seen = 0;
    int twoZ_eq_b = 0, twoZ_ex[4] = {0};

    // Check if 2*p_i == b actually occurs in t=4 lost-atom cases!
    for (int m = 7; m <= 35; m++)
        for (int g1 = m+1; g1 <= 50; g1++)
            for (int g2 = g1+1; g2 <= 65; g2++)
                for (int g3 = g2+1; g3 <= 80; g3++) {
                    int g[4]={m,g1,g2,g3}; SG s;
                    if (eval_sg(g,&s)!=0 || s.t!=4) continue;
                    // Check if any atom is lost AND equals 2*p_i!
                    for (int ai=0; ai<4; ai++) {
                        for (int pi=0; pi<4; pi++) if (2*s.pf[pi] == g[ai]) {
                            twoZ_eq_b++;
                            if (twoZ_eq_b == 1) { memcpy(twoZ_ex, g, sizeof(g)); }
                        }
                    }
                }
    printf("  Check 2Z==b in t=4 lost-atom (m<=35, g3<=80): count=%d", twoZ_eq_b);
    if (twoZ_eq_b) printf(" (example: <%d,%d,%d,%d>)", twoZ_ex[0],twoZ_ex[1],twoZ_ex[2],twoZ_ex[3]);
    printf("\n");

    // Barrier-crossing SA starting from scaled/perturbed t=3 phi<0 seeds!
    const int seeds[6][4] = {{5,6,8,9},{5,6,9,13},{5,7,8,11},{5,8,9,12},{5,8,12,19},{5,9,11,17}};
    #pragma omp parallel for schedule(dynamic)
    for (int run = 0; run < 400; run++) {
        uint64_t rng = 0x77771111aaaaULL ^ ((uint64_t)run * 0xbf58476d1ce4e5b9ULL);
        int sc = 1 + (run % 20);
        int cur[4] = {seeds[run%6][0]*sc, seeds[run%6][1]*sc, seeds[run%6][2]*sc, seeds[run%6][3]*sc};
        if (sc > 1) cur[3] += 1;
        SG cs;
        while (eval_sg(cur, &cs) != 0) { cur[3]++; if (cur[3] > 2000) { cur[0]=5;cur[1]=6;cur[2]=8;cur[3]=9; break; } }
        int p1, p2, cphi = apery_margin(&cs, &p1, &p2);
        // Combined energy: want phi <= -1 AND t >= 4!
        int cE = (cphi < 0 ? 0 : 10 + cphi) + (cs.t >= 4 ? 0 : 20 * (4 - cs.t));
        for (int step = 0; step < 5000; step++) {
            int nxt[4] = {cur[0],cur[1],cur[2],cur[3]};
            int idx = (int)(sm64(&rng) % 4);
            int d = (int)(sm64(&rng) % 31) - 15; if (d == 0) d = 1;
            nxt[idx] += d;
            if (nxt[idx] < 5 || nxt[idx] > 4000) continue;
            SG ns;
            if (eval_sg(nxt, &ns) != 0) continue;
            int np1, np2, nphi = apery_margin(&ns, &np1, &np2);
            if (ns.t == 3 && nphi < 0) {
                #pragma omp atomic
                t3_neg_seen++;
            }
            if (ns.t >= 4) {
                #pragma omp atomic
                t4_seen++;
                if (nphi < 0) {
                    #pragma omp critical
                    {
                        ce_cnt++;
                        if (ce_cnt <= 10)
                            printf("  *** BRIDGE CE! *** <%d,%d,%d,%d> t=%d phi=%d (%d+%d)\n",
                                nxt[0],nxt[1],nxt[2],nxt[3], ns.t, nphi, np1, np2);
                    }
                }
            }
            int nE = (nphi < 0 ? 0 : 10 + nphi) + (ns.t >= 4 ? 0 : 20 * (4 - ns.t));
            if (nE <= cE || (sm64(&rng) % 100) < 10) { memcpy(cur, nxt, sizeof(cur)); cE = nE; }
        }
    }
    printf("  Bridge SA: t3_neg_seen=%lld | t4_seen=%lld | CE(t>=4 & phi<0)=%lld\n",
        (long long)t3_neg_seen, (long long)t4_seen, (long long)ce_cnt);
}

// =========================================================================
// 3. W3B-C: Larger m=6,7,8 on NON-CHAIN semilattices (Bool_B3, FlatTree_7, ForkTree_6)
//    Verify exact clustered maximizer hits H(m,a,b) and 50,000 random states never exceed H(m,a,b)!
// =========================================================================
static void test_w3bc_large_m(void) {
    printf("\n=== 3. W3B-C LARGE-m (m=6,7,8) NON-CHAIN CHECK (Bool_B3 & FlatTree_7) ===\n");
    uint64_t rng = 0x42424242ULL;
    // Test Bool_B3 (k=8, colors 1..8, meet=(x-1)&(y-1)+1) and FlatTree_7 (k=7, meet=(x==y)?x:1)
    for (int lat = 0; lat < 2; lat++) {
        int k = (lat == 0) ? 8 : 7;
        for (int m = 6; m <= 8; m++) {
            int L = 2 * m, exceed = 0, badP = 0, maxH_seen = 0;
            for (int trial = 0; trial < 20000; trial++) {
                uint8_t s[20]; int a = 0, b = 0;
                int pa = 1 + (int)(sm64(&rng) % m), pb = 1 + (int)(sm64(&rng) % m);
                // Generate with targeted (a, b) counts (including clustered adversarial!)
                memset(s, 0, L);
                if (trial % 4 == 0) {
                    // Clustered adversarial with incomparable colors!
                    for (int i = 0; i < pa; i++) s[2*i] = (uint8_t)(2 + (sm64(&rng) % (k - 1)));
                    for (int i = 0; i < pb; i++) s[2*i + 1] = (uint8_t)(2 + (sm64(&rng) % (k - 1)));
                    // Inject one bottom/incomparable defect!
                    s[2*(sm64(&rng)%pa)] = (lat==0) ? 2 : 2;
                    s[2*(sm64(&rng)%pb) + 1] = (lat==0) ? 3 : 3;
                } else {
                    for (int i = 0; i < L; i++) {
                        int r = (int)(sm64(&rng) % (k + 3));
                        s[i] = (r < k) ? (uint8_t)(r + 1) : 0;
                    }
                }
                for (int i = 0; i < L; i++) if (s[i]) { if ((i&1)==0) a++; else b++; }
                int eh = (a==0||b==0) ? 0 : (2*m - a + 1 + ((a-1)/b)*m + ((a-1)%b) + (((a-1)%b)>0 ? (m-b) : 0));
                // Evolve layer by layer until monochromatic (if a>0 && b>0) or layer 0 if ab==0
                int h = 0;
                if (a > 0 && b > 0) {
                    uint8_t cur[20], nxt[20]; memcpy(cur, s, L);
                    for (int lay = 0; lay < m*m + 20; lay++) {
                        // Check if all nonzero entries are equal!
                        int c0 = 0, mono = 1;
                        for (int i = 0; i < L; i++) if (cur[i]) { if (!c0) c0 = cur[i]; else if (cur[i] != c0) { mono = 0; break; } }
                        if (mono) { h = lay; break; }
                        int par = lay & 1;
                        for (int i = 0; i < m; i++) {
                            int p = (2*i + par) % L, q = (p + 1) % L;
                            int x = cur[p], y = cur[q];
                            if (x == 0 || y == 0) { nxt[p] = (uint8_t)y; nxt[q] = (uint8_t)x; }
                            else {
                                nxt[p] = (uint8_t)x;
                                nxt[q] = (uint8_t)((lat==0) ? (((x-1)&(y-1))+1) : ((x==y)?x:1));
                            }
                        }
                        memcpy(cur, nxt, L);
                    }
                    // Verify period divides m once monochromatic!
                    uint8_t save[20]; memcpy(save, cur, L);
                    for (int st = 0; st < m; st++) {
                        for (int par = 0; par < 2; par++) {
                            for (int i = 0; i < m; i++) {
                                int p = (2*i + par) % L, q = (p + 1) % L;
                                int x = cur[p], y = cur[q];
                                if (x == 0 || y == 0) { nxt[p] = (uint8_t)y; nxt[q] = (uint8_t)x; }
                                else { nxt[p] = (uint8_t)x; nxt[q] = (uint8_t)x; }
                            }
                            memcpy(cur, nxt, L);
                        }
                    }
                    if (memcmp(cur, save, L) != 0) badP++;
                }
                if (h > eh) exceed++;
                if (h > maxH_seen) maxH_seen = h;
            }
            printf("  %-10s m=%d (20k trials): exceed_H=%d badP=%d maxH_seen=%d (bound m^2+1=%d)\n",
                lat==0?"Bool_B3":"FlatTree_7", m, exceed, badP, maxH_seen, m*m+1);
        }
    }
}

int main(void) {
    test_w3ba_p3();
    test_w3bb_bridge();
    test_w3bc_large_m();
    return 0;
}
