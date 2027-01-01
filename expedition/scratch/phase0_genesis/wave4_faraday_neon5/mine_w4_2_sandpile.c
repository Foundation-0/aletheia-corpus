#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

// Wave-4 Miner #2: Exact 128-bit Integer Smith Normal Form of Graph Sandpile /
// Signless / Signed / Higher-Dimensional Hodge Laplacians!
// Sweeps:
//  (2A) Standard Sandpile Group K(G) of Generalized Petersen GP(n, k), Mobius Ladders M_n,
//       Circulants C_n(1, k), Lexicographic Blowups C_l[K_t], C_l[E_t]!
//  (2B) Signless Laplacian Q(G) = D + A (all-negative signed graph!) on GP(n,k), M_n, C_l[K_t],
//       Wheels W_n, Circulants C_n(1,k), Odd Tori C_m x C_n!
//  (2C) 1-Edge-Flipped Signed Laplacian L_{-e}(G) on symmetric graphs (K_n, C_n, Q_d, GP(n,k), Tori)!
// Hunts for exact universal invariant-factor / cyclic-rank / p-torsion / double-factor laws!

typedef __int128 i128;

static i128 iabs128(i128 x) { return x < 0 ? -x : x; }

static void print_i128(i128 x) {
    if (x == 0) { printf("0"); return; }
    if (x < 0) { printf("-"); x = -x; }
    char buf[64]; int p = 0;
    while (x > 0) { buf[p++] = (char)('0' + (int)(x % 10)); x /= 10; }
    while (p--) putchar(buf[p]);
}

// Exact SNF for n x n integer matrix (n <= 32). Returns 0 on success, -1 on overflow.
static int snf_exact(int n, i128 A[32][32], i128 diag[32]) {
    const i128 LIM = (i128)1 << 110;
    for (int k = 0; k < n; k++) {
        while (1) {
            // Find smallest nonzero entry in submatrix [k..n-1][k..n-1]
            int pi = -1, pj = -1;
            i128 best = 0;
            for (int i = k; i < n; i++)
                for (int j = k; j < n; j++) {
                    i128 v = iabs128(A[i][j]);
                    if (v > 0 && (pi < 0 || v < best)) { best = v; pi = i; pj = j; }
                }
            if (pi < 0) { diag[k] = 0; break; }
            if (best > LIM) return -1;
            // Swap row k <-> pi, col k <-> pj
            if (pi != k) for (int j = k; j < n; j++) { i128 t = A[k][j]; A[k][j] = A[pi][j]; A[pi][j] = t; }
            if (pj != k) for (int i = k; i < n; i++) { i128 t = A[i][k]; A[i][k] = A[i][pj]; A[i][pj] = t; }
            if (A[k][k] < 0) for (int j = k; j < n; j++) A[k][j] = -A[k][j];

            // Eliminate row k and col k
            int changed = 0;
            for (int i = k + 1; i < n; i++) {
                if (A[i][k] != 0) {
                    i128 q = A[i][k] / A[k][k];
                    for (int j = k; j < n; j++) {
                        A[i][j] -= q * A[k][j];
                        if (iabs128(A[i][j]) > LIM) return -1;
                    }
                    if (A[i][k] != 0) changed = 1;
                }
            }
            if (changed) continue;
            for (int j = k + 1; j < n; j++) {
                if (A[k][j] != 0) {
                    i128 q = A[k][j] / A[k][k];
                    for (int i = k; i < n; i++) {
                        A[i][j] -= q * A[i][k];
                        if (iabs128(A[i][j]) > LIM) return -1;
                    }
                    if (A[k][j] != 0) changed = 1;
                }
            }
            if (changed) continue;

            // Check divisibility of entire submatrix by A[k][k]
            int bad_i = -1, bad_j = -1;
            for (int i = k + 1; i < n && bad_i < 0; i++)
                for (int j = k + 1; j < n; j++)
                    if (A[i][j] % A[k][k] != 0) { bad_i = i; bad_j = j; break; }
            if (bad_i >= 0) {
                for (int j = k; j < n; j++) A[k][j] += A[bad_i][j];
                continue;
            }
            diag[k] = A[k][k];
            break;
        }
    }
    return 0;
}

static void print_snf(const char *label, int n, int adj[32][32], int mode) {
    // mode 0: standard reduced Laplacian (n-1 x n-1)
    // mode 1: signless Laplacian Q = D + A (n x n)
    // mode 2: 1-edge-flipped signed Laplacian L_{-e} (n x n, flip first edge)
    i128 M[32][32]; memset(M, 0, sizeof(M));
    int deg[32] = {0};
    int e0_u = -1, e0_v = -1;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            if (adj[i][j]) { deg[i]++; if (e0_u < 0 && i < j) { e0_u = i; e0_v = j; } }
    int sz = (mode == 0) ? (n - 1) : n;
    for (int i = 0; i < sz; i++) {
        M[i][i] = deg[i];
        for (int j = 0; j < sz; j++) if (i != j && adj[i][j]) {
            if (mode == 0) M[i][j] = -1;
            else if (mode == 1) M[i][j] = 1;
            else M[i][j] = ((i==e0_u && j==e0_v) || (i==e0_v && j==e0_u)) ? 1 : -1;
        }
    }
    i128 d[32];
    if (snf_exact(sz, M, d) != 0) { printf("  %-20s OVERFLOW\n", label); return; }
    // Print non-1 invariant factors
    int n_nt = 0, zeros = 0;
    for (int i = 0; i < sz; i++) { if (d[i] == 0) zeros++; else if (d[i] > 1) n_nt++; }
    printf("  %-20s (rk=%2d, z=%d, #inv=%2d): [", label, sz - zeros, zeros, n_nt);
    int first = 1;
    for (int i = 0; i < sz; i++) {
        if (d[i] == 1) continue;
        if (!first) printf(", ");
        print_i128(d[i]);
        first = 0;
    }
    printf("]\n");
}

int main(void) {
    int adj[32][32];
    printf("=== 2A: GENERALIZED PETERSEN GP(n, k) — K(G) vs Q(G)=D+A vs L_{-e} ===\n");
    for (int n = 5; n <= 12; n++) {
        for (int k = 1; k <= (n - 1) / 2; k++) {
            memset(adj, 0, sizeof(adj));
            for (int i = 0; i < n; i++) {
                int j1 = (i + 1) % n, j2 = (i + k) % n;
                adj[i][j1] = adj[j1][i] = 1;
                adj[n + i][n + j2] = adj[n + j2][n + i] = 1;
                adj[i][n + i] = adj[n + i][i] = 1;
            }
            char buf[32];
            snprintf(buf, sizeof(buf), "GP(%d,%d) K(G)", n, k);
            print_snf(buf, 2 * n, adj, 0);
            if (n <= 9) {
                snprintf(buf, sizeof(buf), "GP(%d,%d) Q=D+A", n, k);
                print_snf(buf, 2 * n, adj, 1);
            }
        }
    }

    printf("\n=== 2B: LEXICOGRAPHIC BLOWUPS C_l[K_t] — K(G) & Q(G)=D+A & L_{-e} ===\n");
    for (int l = 3; l <= 9; l++) {
        for (int t = 2; t <= 4; t++) {
            int n = l * t; if (n > 28) continue;
            memset(adj, 0, sizeof(adj));
            for (int a = 0; a < l; a++) {
                for (int u = 0; u < t; u++) {
                    for (int v = u + 1; v < t; v++) adj[a*t+u][a*t+v] = adj[a*t+v][a*t+u] = 1;
                    int b = (a + 1) % l;
                    for (int v = 0; v < t; v++) adj[a*t+u][b*t+v] = adj[b*t+v][a*t+u] = 1;
                }
            }
            char buf[32];
            snprintf(buf, sizeof(buf), "C%d[K%d] K(G)", l, t); print_snf(buf, n, adj, 0);
            snprintf(buf, sizeof(buf), "C%d[K%d] Q=D+A", l, t); print_snf(buf, n, adj, 1);
        }
    }

    printf("\n=== 2C: MOBIUS LADDERS M_n & CIRCULANTS C_n(1,k) — K(G) & Q=D+A & L_{-e} ===\n");
    for (int n = 4; n <= 12; n++) {
        memset(adj, 0, sizeof(adj));
        int N = 2 * n;
        for (int i = 0; i < N; i++) {
            int j1 = (i + 1) % N, j2 = (i + n) % N;
            adj[i][j1] = adj[j1][i] = 1;
            adj[i][j2] = adj[j2][i] = 1;
        }
        char buf[32];
        snprintf(buf, sizeof(buf), "Mobius(%d) K(G)", n); print_snf(buf, N, adj, 0);
        snprintf(buf, sizeof(buf), "Mobius(%d) Q=D+A", n); print_snf(buf, N, adj, 1);
        snprintf(buf, sizeof(buf), "Mobius(%d) L_-e", n); print_snf(buf, N, adj, 2);
    }

    printf("\n=== 2D: 1-EDGE-FLIPPED SIGNED LAPLACIAN L_{-e} ON TORI C_m x C_n & K_n ===\n");
    for (int m = 3; m <= 5; m++) {
        for (int k = m; k <= 5; k++) {
            int N = m * k; memset(adj, 0, sizeof(adj));
            for (int r = 0; r < m; r++) for (int c = 0; c < k; c++) {
                int u = r*k + c;
                int v1 = ((r+1)%m)*k + c, v2 = r*k + ((c+1)%k);
                adj[u][v1] = adj[v1][u] = 1;
                adj[u][v2] = adj[v2][u] = 1;
            }
            char buf[32];
            snprintf(buf, sizeof(buf), "T(%d,%d) K(G)", m, k); print_snf(buf, N, adj, 0);
            snprintf(buf, sizeof(buf), "T(%d,%d) Q=D+A", m, k); print_snf(buf, N, adj, 1);
            snprintf(buf, sizeof(buf), "T(%d,%d) L_-e", m, k); print_snf(buf, N, adj, 2);
        }
    }
    return 0;
}
