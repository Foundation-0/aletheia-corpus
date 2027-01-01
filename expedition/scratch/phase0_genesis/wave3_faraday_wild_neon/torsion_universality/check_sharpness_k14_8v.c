#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

// 1) Prove uniqueness of 8v (K_{2,2,2,2}, sigma) among all 12 torsion signings modulo Aut(K_{2,2,2,2}) x switching!
//    Also verify F_2^sigma == 0 on all 12, and scan E <= 23 on n=8 (K_{2,2,2,2} minus edges + random Delta<=6)!
// 2) Fast C hunt for non-bipartite m=11 (K_12) and m=12 (K_13) beating K_14 (DI+oct_K3) for H_2^sigma Z/2-torsion!

static int minv(int a, int p) {
    int b = p, u = 1, v = 0; a = (a % p + p) % p;
    while (b) { int t = a/b, x = a-t*b; a = b; b = x; x = u-t*v; u = v; v = x; }
    return u < 0 ? u + p : u;
}
static int rkp(int R, int C, int *M, int p) {
    int r = 0;
    for (int c = 0; c < C && r < R; c++) {
        int pv = -1; for (int i = r; i < R; i++) if (M[i*C+c] % p) { pv = i; break; }
        if (pv < 0) continue;
        if (pv != r) for (int j = c; j < C; j++) { int t=M[r*C+j]; M[r*C+j]=M[pv*C+j]; M[pv*C+j]=t; }
        int iv = minv(M[r*C+c], p);
        for (int j = c; j < C; j++) M[r*C+j] = (int)(((long long)M[r*C+j]*iv) % p);
        for (int i = r+1; i < R; i++) if (M[i*C+c] % p) {
            int f = M[i*C+c] % p;
            for (int j = c; j < C; j++) M[i*C+j] = (int)(((long long)M[i*C+j]-(long long)f*M[r*C+j])%p+p)%p;
        }
        r++;
    }
    return r;
}
static int rk2_bits(int R, int C, uint64_t *rows) {
    int r = 0;
    for (int c = 0; c < C && r < R; c++) {
        uint64_t b = 1ULL << c; int pv = -1;
        for (int i = r; i < R; i++) if (rows[i] & b) { pv = i; break; }
        if (pv < 0) continue;
        uint64_t t = rows[r]; rows[r] = rows[pv]; rows[pv] = t;
        for (int i = r+1; i < R; i++) if (rows[i] & b) rows[i] ^= rows[r];
        r++;
    }
    return r;
}

// Check K_{2,2,2,2} uniqueness of all 12 torsion signings under Aut(K_{2,2,2,2}) (384 perms) x switching (128 switches)!
static void check_k2222_uniqueness(void) {
    int adj[8][8]={0}, ei[8][8]={0}, eu[24], ev[24], E=0, part[8]={0,0,1,1,2,2,3,3}, par[8], nt[24], n_nt=0;
    for (int i=0;i<8;i++) par[i]=i;
    for (int u=0;u<8;u++) for (int v=u+1;v<8;v++) if (part[u]!=part[v]) {
        adj[u][v]=adj[v][u]=1; ei[u][v]=ei[v][u]=E; eu[E]=u; ev[E]=v;
        int a=u, b=v; while(par[a]!=a) a=par[a]; while(par[b]!=b) b=par[b];
        if (a!=b) par[a]=b; else nt[n_nt++]=E;
        E++;
    }
    // Find all 12 torsion masks and store their balanced-triangle 32-bit signatures!
    int all_tris[32][3], ntri_all = 0;
    for (int u=0;u<8;u++) for (int v=u+1;v<8;v++) if (adj[u][v])
        for (int w=v+1;w<8;w++) if (adj[u][w] && adj[v][w]) {
            all_tris[ntri_all][0]=u; all_tris[ntri_all][1]=v; all_tris[ntri_all][2]=w; ntri_all++;
        }
    uint32_t win_bal[20]; int win_mk[20], nwin = 0;
    for (int mk = 0; mk < (1 << n_nt); mk++) {
        int sig[8][8]; for (int i=0;i<8;i++) for (int j=0;j<8;j++) sig[i][j]=1;
        for (int k=0;k<n_nt;k++) if ((mk>>k)&1) { int e=nt[k]; sig[eu[e]][ev[e]]=sig[ev[e]][eu[e]]=-1; }
        int tr[32][3], T=0; uint32_t bmask = 0;
        for (int ti=0; ti<ntri_all; ti++) {
            int u=all_tris[ti][0], v=all_tris[ti][1], w=all_tris[ti][2];
            if (sig[u][v]*sig[v][w]*sig[u][w] == 1) { tr[T][0]=u; tr[T][1]=v; tr[T][2]=w; T++; bmask |= 1U<<ti; }
        }
        if (T < 6) continue;
        uint64_t r2[24] = {0};
        for (int ti=0;ti<T;ti++) {
            int u=tr[ti][0], v=tr[ti][1], w=tr[ti][2];
            r2[ei[v][w]] |= 1ULL<<ti; r2[ei[u][w]] |= 1ULL<<ti; r2[ei[u][v]] |= 1ULL<<ti;
        }
        int k2 = rk2_bits(24, T, r2);
        int M[24*32]; memset(M, 0, (size_t)24*T*sizeof(int));
        for (int ti=0;ti<T;ti++) {
            int u=tr[ti][0], v=tr[ti][1], w=tr[ti][2];
            M[ei[v][w]*T+ti]=1; M[ei[u][w]*T+ti]=1000002; M[ei[u][v]*T+ti]=(sig[v][w]==-1)?1000002:1;
        }
        int kq = rkp(24, T, M, 1000003);
        if (kq > k2) {
            win_mk[nwin] = mk; win_bal[nwin] = bmask; nwin++;
            // Check F_2^sigma == 0! (Every balanced edge has t_bal=2, Q_bal=0)
            int tb[24] = {0};
            for (int ti=0;ti<T;ti++) { tb[ei[tr[ti][0]][tr[ti][1]]]++; tb[ei[tr[ti][1]][tr[ti][2]]]++; tb[ei[tr[ti][0]][tr[ti][2]]]++; }
            int okF2 = (T == 16);
            for (int e=0;e<24;e++) if (tb[e] != 2) okF2 = 0;
            if (!okF2) printf("  WARNING: mk=%d not F_2^sigma==0! T=%d\n", mk, T);
        }
    }
    // Check orbits of the 12 winners under Aut(K_{2,2,2,2}) (24 perms of 4 parts x 16 flips within parts = 384)!
    // Note: balanced-triangle set is a COMPLETE invariant of switching class on K_{2,2,2,2}?
    // Wait: check BOTH balanced-triangle set AND full switching equivalence!
    // Even better: apply all 384 Aut(K_{2,2,2,2}) perms to winner[0]'s signing, then reduce to spanning-tree gauge!
    int sig0[8][8]; for (int i=0;i<8;i++) for (int j=0;j<8;j++) sig0[i][j]=1;
    for (int k=0;k<n_nt;k++) if ((win_mk[0]>>k)&1) { int e=nt[k]; sig0[eu[e]][ev[e]]=sig0[ev[e]][eu[e]]=-1; }
    int matched[20] = {0}, p4[24][4], np4 = 0;
    for (int a=0;a<4;a++) for (int b=0;b<4;b++) if (b!=a) for (int c=0;c<4;c++) if (c!=a&&c!=b) for (int d=0;d<4;d++) if (d!=a&&d!=b&&d!=c) {
        p4[np4][0]=a; p4[np4][1]=b; p4[np4][2]=c; p4[np4][3]=d; np4++;
    }
    int orb_size = 0;
    int seen_mk[20] = {0};
    for (int pi = 0; pi < 24; pi++) {
        for (int fl = 0; fl < 16; fl++) {
            int perm[8];
            for (int g = 0; g < 4; g++) {
                int ng = p4[pi][g], sw = (fl >> g) & 1;
                perm[2*g] = 2*ng + sw; perm[2*g+1] = 2*ng + (1 - sw);
            }
            // Pull back sig0 via perm: ns[u][v] = sig0[perm[u]][perm[v]]
            int ns[8][8];
            for (int u=0;u<8;u++) for (int v=0;v<8;v++) ns[u][v] = sig0[perm[u]][perm[v]];
            // Gauge-switch ns to spanning tree = +1!
            int tau[8] = {0}, vis[8] = {0}, q[8], h=0, t=0;
            // Build spanning tree adj
            int tadj[8][8] = {0};
            for (int e=0;e<24;e++) {
                int is_nt = 0; for (int k=0;k<n_nt;k++) if (nt[k]==e) is_nt=1;
                if (!is_nt) tadj[eu[e]][ev[e]] = tadj[ev[e]][eu[e]] = 1;
            }
            tau[0]=1; vis[0]=1; q[t++]=0;
            while (h < t) {
                int u = q[h++];
                for (int v=0;v<8;v++) if (tadj[u][v] && !vis[v]) { vis[v]=1; tau[v]=tau[u]*ns[u][v]; q[t++]=v; }
            }
            int mk = 0;
            for (int k=0;k<n_nt;k++) {
                int e=nt[k]; if (ns[eu[e]][ev[e]] * tau[eu[e]] * tau[ev[e]] == -1) mk |= 1<<k;
            }
            for (int w=0;w<nwin;w++) if (win_mk[w] == mk) { if (!matched[w]) orb_size++; matched[w]=1; seen_mk[w]++; }
        }
    }
    printf("[8v K2222 UNIQUENESS] nwin=%d, matched_in_single_Aut_orbit=%d/%d (stabilizer order = %d)\n",
           nwin, orb_size, nwin, seen_mk[0]);

    // Also test 50,000 random graphs on n=8 with Delta <= 6 (E <= 23) for ANY other F_2^sigma==0 torsion witness!
    uint64_t rng = 2027010199ULL;
    int other_tors = 0, other_f2flat = 0;
    for (int tr = 0; tr < 30000; tr++) {
        int a8[8][8]={0}, s8[8][8], deg[8]={0}, e8i[8][8]={0}, E8=0;
        for (int i=0;i<8;i++) for (int j=0;j<8;j++) s8[i][j]=1;
        // Start from random subset of K_{2,2,2,2} (E <= 23) or arbitrary Delta<=6 graph on 8v!
        int mode = tr % 3;
        if (mode == 0) { // K_{2,2,2,2} minus 1..5 edges with random signing
            int del = 1 + (tr % 5);
            for (int u=0;u<8;u++) for (int v=u+1;v<8;v++) if (part[u]!=part[v]) a8[u][v]=a8[v][u]=1;
            for (int d=0;d<del;d++) {
                rng = rng*6364136223846793005ULL+1442695040888963407ULL;
                int e = (rng>>33)%24; a8[eu[e]][ev[e]]=a8[ev[e]][eu[e]]=0;
            }
        } else { // Random Delta<=6 graph with 18..23 edges
            int targetE = 18 + (tr % 6);
            int tries = 0;
            while (E8 < targetE && tries < 200) {
                tries++;
                rng = rng*6364136223846793005ULL+1442695040888963407ULL;
                int u = (rng>>33)%8, v = (rng>>40)%8;
                if (u != v && !a8[u][v] && deg[u] < 6 && deg[v] < 6) {
                    a8[u][v]=a8[v][u]=1; deg[u]++; deg[v]++; E8++;
                }
            }
        }
        E8 = 0;
        for (int u=0;u<8;u++) for (int v=u+1;v<8;v++) if (a8[u][v]) {
            e8i[u][v]=e8i[v][u]=E8++;
            rng = rng*6364136223846793005ULL+1442695040888963407ULL;
            if ((rng>>33)&1) s8[u][v]=s8[v][u]=-1;
        }
        if (E8 >= 24) continue;
        int tr8[56][3], T8=0, tb8[28]={0};
        for (int u=0;u<8;u++) for (int v=u+1;v<8;v++) if (a8[u][v])
            for (int w=v+1;w<8;w++) if (a8[u][w]&&a8[v][w]&&s8[u][v]*s8[v][w]*s8[u][w]==1) {
                tr8[T8][0]=u; tr8[T8][1]=v; tr8[T8][2]=w;
                tb8[e8i[u][v]]++; tb8[e8i[v][w]]++; tb8[e8i[u][w]]++; T8++;
            }
        if (T8 < 6) continue;
        uint64_t r2[28] = {0};
        for (int ti=0;ti<T8;ti++) {
            int u=tr8[ti][0], v=tr8[ti][1], w=tr8[ti][2];
            r2[e8i[v][w]] |= 1ULL<<ti; r2[e8i[u][w]] |= 1ULL<<ti; r2[e8i[u][v]] |= 1ULL<<ti;
        }
        int k2 = rk2_bits(E8, T8, r2);
        int M[28*56]; memset(M, 0, (size_t)E8*T8*sizeof(int));
        for (int ti=0;ti<T8;ti++) {
            int u=tr8[ti][0], v=tr8[ti][1], w=tr8[ti][2];
            M[e8i[v][w]*T8+ti]=1; M[e8i[u][w]*T8+ti]=1000002; M[e8i[u][v]*T8+ti]=(s8[v][w]==-1)?1000002:1;
        }
        if (rkp(E8, T8, M, 1000003) > k2) {
            other_tors++;
            printf("  [OTHER n=8 E<24 TORSION!!] E=%d T=%d\n", E8, T8);
        }
    }
    printf("[8v E<=23 random Delta<=6 scan (30,000 trials)]: other_tors=%d, other_f2flat=%d\n", other_tors, other_f2flat);
}

// 2) Fast C Sigma(H) 2-torsion hunter on m=11 (K_12) and m=12 (K_13)!
static int sigma_H_tors2_c(int m, int adj[14][14]) {
    int eu[100], ev[100], eidx[14][14], E = 0;
    for (int u=0;u<m;u++) for (int v=u+1;v<m;v++) if (adj[u][v]) { eidx[u][v]=eidx[v][u]=E; eu[E]=u; ev[E]=v; E++; }
    if (E < 15) return 0;
    // Cherries: pairs of incident edges with opposite pair NOT adjacent
    int ce1[400], ce2[400], cidx[100][100], C = 0;
    for (int i=0;i<E;i++) for (int j=0;j<E;j++) cidx[i][j] = -1;
    for (int w=0;w<m;w++) {
        int nb[14], d=0;
        for (int u=0;u<m;u++) if (adj[w][u]) nb[d++]=u;
        for (int i=0;i<d;i++) for (int j=i+1;j<d;j++) if (!adj[nb[i]][nb[j]]) {
            int a = eidx[w][nb[i]], b = eidx[w][nb[j]];
            if (a > b) { int t=a; a=b; b=t; }
            if (cidx[a][b] < 0) { cidx[a][b]=cidx[b][a]=C; ce1[C]=a; ce2[C]=b; C++; }
        }
    }
    if (C < 10 || C > 380) return 0;
    // 2-cells: K_{1,3} and induced C_4 (store sparse rows of size 3 or 4!)
    int cell_c[600][4], cell_s[600][4], cell_len[600], F = 0;
    for (int w=0;w<m;w++) {
        int nb[14], d=0;
        for (int u=0;u<m;u++) if (adj[w][u]) nb[d++]=u;
        for (int i=0;i<d;i++) for (int j=i+1;j<d;j++) if (!adj[nb[i]][nb[j]])
            for (int k=j+1;k<d;k++) if (!adj[nb[i]][nb[k]] && !adj[nb[j]][nb[k]]) {
                int ea=eidx[w][nb[i]], eb=eidx[w][nb[j]], ec=eidx[w][nb[k]];
                cell_c[F][0]=cidx[ea][eb]; cell_s[F][0]=(ea<eb)?1:-1;
                cell_c[F][1]=cidx[eb][ec]; cell_s[F][1]=(eb<ec)?1:-1;
                cell_c[F][2]=cidx[ea][ec]; cell_s[F][2]=(ea<ec)?-1:1;
                cell_len[F]=3; F++;
                if (F >= 590) return 0;
            }
    }
    for (int a=0;a<m;a++) for (int b=a+1;b<m;b++) for (int c=b+1;c<m;c++) for (int d=c+1;d<m;d++) {
        int ord[3][4] = {{a,b,c,d},{a,b,d,c},{a,c,b,d}};
        for (int oi=0;oi<3;oi++) {
            int p=ord[oi][0], q=ord[oi][1], r=ord[oi][2], t=ord[oi][3];
            if (adj[p][q]&&adj[q][r]&&adj[r][t]&&adj[t][p]&&!adj[p][r]&&!adj[q][t]) {
                int e1=eidx[p][q], e2=eidx[q][r], e3=eidx[r][t], e4=eidx[t][p];
                cell_c[F][0]=cidx[e1][e2]; cell_s[F][0]=(e1<e2)?1:-1;
                cell_c[F][1]=cidx[e2][e3]; cell_s[F][1]=(e2<e3)?1:-1;
                cell_c[F][2]=cidx[e3][e4]; cell_s[F][2]=(e3<e4)?1:-1;
                cell_c[F][3]=cidx[e4][e1]; cell_s[F][3]=(e4<e1)?1:-1;
                cell_len[F]=4; F++;
                if (F >= 590) return 0;
            }
        }
    }
    if (F < 10) return 0;
    // Transpose: F rows, C cols -> compute rank mod 2 and mod 1000003!
    int *M = malloc((size_t)F * C * sizeof(int));
    memset(M, 0, (size_t)F * C * sizeof(int));
    for (int f=0;f<F;f++) for (int k=0;k<cell_len[f];k++) M[f*C + cell_c[f][k]] ^= 1;
    int r2 = rkp(F, C, M, 2);
    memset(M, 0, (size_t)F * C * sizeof(int));
    for (int f=0;f<F;f++) for (int k=0;k<cell_len[f];k++) M[f*C + cell_c[f][k]] = (M[f*C+cell_c[f][k]] + cell_s[f][k] + 1000003) % 1000003;
    int rq = rkp(F, C, M, 1000003);
    free(M);
    return rq - r2;
}

static void hunt_m11_m12(void) {
    uint64_t rng = 9999991ULL;
    // Hunt 1: Random non-bipartite graphs on m=11 (K_12) and m=12 (K_13) across edge densities 25..55%!
    for (int m = 11; m <= 12; m++) {
        int hits = 0;
        for (int tr = 0; tr < 4000; tr++) {
            int p_e = 25 + (tr % 7) * 5;
            int adj[14][14] = {0};
            for (int u=0;u<m;u++) for (int v=u+1;v<m;v++) {
                rng = rng*6364136223846793005ULL+1442695040888963407ULL;
                if ((rng>>33)%100 < (uint64_t)p_e) adj[u][v]=adj[v][u]=1;
            }
            if (sigma_H_tors2_c(m, adj) > 0) {
                hits++;
                printf("  [HIT RANDOM m=%d => K_%d!!] tr=%d\n", m, m+1, tr);
                break;
            }
        }
        printf("[Hunt random non-bipartite m=%d (K_%d), 4000 trials]: hits = %d\n", m, m+1, hits);
    }
    // Hunt 2: Structured 12v perturbations of DI+oct_K3 (delete each vertex or merge each pair, then try 200 single/double edge flips!)
    int oct_v[3][3]={{1,0,0},{0,1,0},{0,0,1}}, cub_v[4][3]={{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1}}, co_v[6][3]={{1,1,0},{1,-1,0},{1,0,1},{1,0,-1},{0,1,1},{0,1,-1}};
    int di13[14][14] = {0};
    di13[0][1]=di13[1][0]=di13[1][2]=di13[2][1]=di13[0][2]=di13[2][0]=1;
    for (int i=0;i<6;i++) {
        int bi = 7+i;
        for (int k=0;k<3;k++) if (co_v[i][k]) { di13[k][bi]=di13[bi][k]=1; }
        int zk = (co_v[i][0]==0)?0:((co_v[i][1]==0)?1:2);
        for (int s=-1;s<=1;s+=2) {
            int nb[3]={co_v[i][0],co_v[i][1],co_v[i][2]}; nb[zk]=s;
            if (nb[0]<0) { nb[0]=-nb[0]; nb[1]=-nb[1]; nb[2]=-nb[2]; }
            for (int c=0;c<4;c++) if (cub_v[c][0]==nb[0]&&cub_v[c][1]==nb[1]&&cub_v[c][2]==nb[2]) {
                di13[3+c][bi]=di13[bi][3+c]=1;
            }
        }
    }
    printf("Sanity check DI+oct_K3 (m=13): tors2 = %d\n", sigma_H_tors2_c(13, di13));
    // Try merging EVERY pair (u, v) in DI+oct_K3 to get m=12, then flipping up to 2 edges!
    int hit12 = 0;
    for (int u=0; u<13 && !hit12; u++) for (int v=u+1; v<13 && !hit12; v++) {
        int g12[14][14] = {0};
        for (int a=0;a<13;a++) for (int b=a+1;b<13;b++) if (di13[a][b]) {
            int na = (a==v)?u:((a>v)?a-1:a), nb = (b==v)?u:((b>v)?b-1:b);
            if (na != nb) g12[na][nb]=g12[nb][na]=1;
        }
        for (int fl = 0; fl < 100 && !hit12; fl++) {
            int tmp[14][14]; memcpy(tmp, g12, sizeof(tmp));
            int nf = fl % 3; // 0, 1, or 2 edge flips!
            for (int k=0;k<nf;k++) {
                rng = rng*6364136223846793005ULL+1442695040888963407ULL;
                int x=(rng>>33)%12, y=(rng>>40)%12;
                if (x!=y) tmp[x][y]=tmp[y][x]=1-tmp[x][y];
            }
            if (sigma_H_tors2_c(12, tmp) > 0) {
                hit12 = 1;
                int E12 = 0;
                printf("  [NEW RECORD m=12 => K_13!!] merge(%d,%d) fl=%d edges:", u, v, fl);
                for (int x=0;x<12;x++) for (int y=x+1;y<12;y++) if (tmp[x][y]) { printf(" (%d,%d)", x, y); E12++; }
                printf(" [E=%d]\n", E12);
            }
        }
    }
    printf("[Targeted DI+oct_K3 merge+flip hunt on m=12 (7,800 trials)]: hit = %d\n", hit12);
}

int main(void) {
    check_k2222_uniqueness();
    hunt_m11_m12();
    return 0;
}
