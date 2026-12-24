#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

static uint64_t rng_state = 12345678901234567ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return rng_state = x;
}
static inline int rand_int(int n) { return (int)(xorshift64() % (uint64_t)n); }
static inline double rand_u01(void) { return (double)(xorshift64() >> 11) * (1.0 / 9007199254740992.0); }

int Q, M, N;
int adj[32][32];
int best_adj[32][32];

// Fast rainbow K_q counter (exact)
int chosen[10];
int count_rk(int start, int k, uint32_t mask, int *cands, int ncands) {
    if (k == Q) return 1;
    int need = Q - k;
    if (ncands < need) return 0;
    int total = 0;
    int next_cands[32];
    for (int i = 0; i <= ncands - need; i++) {
        int v = cands[i];
        uint32_t nm = mask;
        int ok = 1;
        for (int j = 0; j < k; j++) {
            uint32_t bit = 1U << adj[chosen[j]][v];
            if (nm & bit) { ok = 0; break; }
            nm |= bit;
        }
        if (!ok) continue;
        if (k + 1 == Q) {
            total += 1;
            continue;
        }
        uint32_t added = nm ^ mask;
        int nnc = 0;
        for (int p = i + 1; p < ncands; p++) {
            int w = cands[p];
            if (nm & (1U << adj[v][w])) continue;
            int okw = 1;
            for (int j = 0; j < k; j++) {
                if (added & (1U << adj[chosen[j]][w])) { okw = 0; break; }
            }
            if (okw) next_cands[nnc++] = w;
        }
        if (nnc >= need - 1) {
            chosen[k] = v;
            total += count_rk(0, k + 1, nm, next_cands, nnc);
        }
    }
    return total;
}

int total_rainbow(void) {
    int init[32];
    for (int i = 0; i < N; i++) init[i] = i;
    return count_rk(0, 0, 0, init, N);
}

void build_base(void) {
    for (int x = 0; x < M; x++) {
        for (int y = 0; y < M; y++) {
            if (x != y) {
                adj[x][y] = (x + y) % M;
                adj[M + x][M + y] = (x + y + 1) % M;
            }
            adj[x][M + y] = adj[M + y][x] = (x + y) % M;
        }
        adj[x][2 * M] = adj[2 * M][x] = (2 * x) % M;
        adj[M + x][2 * M] = adj[2 * M][M + x] = (2 * x + 1) % M;
    }
}

int find_alt_cycle(int *c1_out, int *c2_out, int *path_out) {
    int n1[32][2], deg1[32], n2[32][2], deg2[32];
    for (int tries = 0; tries < 40; tries++) {
        int c1 = rand_int(M);
        int c2 = rand_int(M - 1);
        if (c2 >= c1) c2++;
        memset(deg1, 0, sizeof(int) * N);
        memset(deg2, 0, sizeof(int) * N);
        for (int u = 0; u < N; u++) {
            for (int v = 0; v < N; v++) {
                if (u == v) continue;
                if (adj[u][v] == c1) n1[u][deg1[u]++] = v;
                else if (adj[u][v] == c2) n2[u][deg2[u]++] = v;
            }
        }
        int start = rand_int(N);
        int cur = start;
        int path[20];
        uint8_t used[32][32];
        memset(used, 0, sizeof(used));
        path[0] = start;
        for (int step = 0; step < 10; step++) {
            int *nbrs = (step % 2 == 0) ? n1[cur] : n2[cur];
            int deg = (step % 2 == 0) ? deg1[cur] : deg2[cur];
            int cands[2], nc = 0;
            for (int i = 0; i < deg; i++) {
                int v = nbrs[i];
                if (!used[cur][v]) cands[nc++] = v;
            }
            if (nc == 0) break;
            int nxt = cands[rand_int(nc)];
            used[cur][nxt] = used[nxt][cur] = 1;
            path[step + 1] = nxt;
            cur = nxt;
            if ((step % 2 == 1) && nxt == start && step >= 3) {
                *c1_out = c1; *c2_out = c2;
                memcpy(path_out, path, sizeof(int) * (step + 2));
                return step + 2;
            }
        }
    }
    return 0;
}

int solve_q(int q, int max_restarts, int steps_per_restart) {
    Q = q;
    M = q * (q - 1) / 2;
    N = 2 * M + 1;
    int global_best = 1000000000;
    for (int r = 0; r < max_restarts; r++) {
        build_base();
        int cur = total_rainbow();
        if (cur < global_best) {
            global_best = cur;
            memcpy(best_adj, adj, sizeof(adj));
        }
        double T0 = (q == 4) ? 2.5 : 3.0;
        double T1 = 0.05;
        for (int step = 0; step < steps_per_restart; step++) {
            if (global_best == 0) break;
            int c1, c2, path[20];
            int plen = find_alt_cycle(&c1, &c2, path);
            if (!plen) continue;
            for (int i = 0; i < plen - 1; i++) {
                int u = path[i], v = path[i + 1];
                int nc = (i % 2 == 0) ? c2 : c1;
                adj[u][v] = adj[v][u] = nc;
            }
            int nxt = total_rainbow();
            double T = T0 * pow(T1 / T0, (double)step / (double)steps_per_restart);
            if (nxt <= cur || rand_u01() < exp((double)(cur - nxt) / T)) {
                cur = nxt;
                if (cur < global_best) {
                    global_best = cur;
                    memcpy(best_adj, adj, sizeof(adj));
                    printf("  [q=%d, r=%d, step=%d] NEW BEST = %d\n", q, r, step, global_best);
                    fflush(stdout);
                }
            } else {
                for (int i = 0; i < plen - 1; i++) {
                    int u = path[i], v = path[i + 1];
                    int oc = (i % 2 == 0) ? c1 : c2;
                    adj[u][v] = adj[v][u] = oc;
                }
            }
        }
        if (global_best == 0) break;
    }
    // verify balanced
    int bal = 1;
    for (int u = 0; u < N; u++) {
        int cnt[32] = {0};
        for (int v = 0; v < N; v++) if (u != v) cnt[best_adj[u][v]]++;
        for (int c = 0; c < M; c++) if (cnt[c] != 2) bal = 0;
    }
    printf("RESULT q=%d (M=%d, N=%d): best=%d, balanced=%d\n", q, M, N, global_best, bal);
    if (global_best == 0) {
        char fname[256];
        snprintf(fname, sizeof(fname), "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp2_neon_opus_erdos/work/witness_K%d_N%d.txt", q, N);
        FILE *f = fopen(fname, "w");
        for (int u = 0; u < N; u++) {
            for (int v = 0; v < N; v++) {
                fprintf(f, "%d%s", best_adj[u][v], (v + 1 == N) ? "\n" : " ");
            }
        }
        fclose(f);
        printf("Saved witness to %s\n", fname);
    }
    return global_best;
}

int main(void) {
    solve_q(5, 20, 40000);
    solve_q(4, 30, 80000);
    return 0;
}
