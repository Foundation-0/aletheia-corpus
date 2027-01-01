#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef __int128 i128;

static i128 iabs128(i128 x) { return x < 0 ? -x : x; }
static void print_i128(i128 x) {
    if (x == 0) { putchar('0'); return; }
    if (x < 0) { putchar('-'); x = -x; }
    char buf[64]; int n = 0;
    while (x > 0) { buf[n++] = '0' + (int)(x % 10); x /= 10; }
    while (n--) putchar(buf[n]);
}

// Exact SNF on n x m matrix (modifies A in place), stores positive diag in diag[], returns rank
static int snf_rect(int n, int m, i128 *A, i128 *diag) {
    int r = 0;
    int lim = n < m ? n : m;
    for (int k = 0; k < lim; k++) {
        // Find smallest nonzero in submatrix [k..n-1][k..m-1]
        while (1) {
            int bi = -1, bj = -1;
            i128 best = 0;
            for (int i = k; i < n; i++) for (int j = k; j < m; j++) {
                i128 v = iabs128(A[i*m + j]);
                if (v > 0 && (bi == -1 || v < best)) { best = v; bi = i; bj = j; }
            }
            if (bi == -1) return r;
            if (bi != k) for (int j = k; j < m; j++) { i128 t = A[k*m+j]; A[k*m+j] = A[bi*m+j]; A[bi*m+j] = t; }
            if (bj != k) for (int i = k; i < n; i++) { i128 t = A[i*m+k]; A[i*m+k] = A[i*m+bj]; A[i*m+bj] = t; }
            if (A[k*m+k] < 0) for (int j = k; j < m; j++) A[k*m+j] = -A[k*m+j];

            int changed = 0;
            i128 piv = A[k*m+k];
            for (int i = k+1; i < n; i++) {
                if (A[i*m+k] != 0) {
                    i128 q = A[i*m+k] / piv;
                    if (q != 0) for (int j = k; j < m; j++) A[i*m+j] -= q * A[k*m+j];
                    if (A[i*m+k] != 0) changed = 1;
                }
            }
            if (changed) continue;
            for (int j = k+1; j < m; j++) {
                if (A[k*m+j] != 0) {
                    i128 q = A[k*m+j] / piv;
                    if (q != 0) for (int i = k; i < n; i++) A[i*m+j] -= q * A[i*m+k];
                    if (A[k*m+j] != 0) changed = 1;
                }
            }
            if (changed) continue;
            // Check divisibility of entire submatrix
            int bad_i = -1, bad_j = -1;
            for (int i = k+1; i < n && bad_i == -1; i++)
                for (int j = k+1; j < m; j++)
                    if (A[i*m+j] % piv != 0) { bad_i = i; bad_j = j; break; }
            if (bad_i != -1) {
                for (int j = k; j < m; j++) A[k*m+j] += A[bad_i*m+j];
                continue;
            }
            diag[r++] = piv;
            break;
        }
    }
    return r;
}

static void print_snf(const char *tag, int n, int rk, i128 *d) {
    int ni = 0;
    for (int i=0;i<rk;i++) if (d[i]>1) ni++;
    printf("  %-22s (n=%2d rk=%2d z=%d #inv=%2d): [", tag, n, rk, n-rk, ni);
    int first = 1;
    for (int i=0;i<rk;i++) if (d[i]>1) {
        if (!first) printf(", ");
        print_i128(d[i]); first = 0;
    }
    printf("]");
    if (ni == 2) {
        i128 a=0, b=0;
        for (int i=0;i<rk;i++) if (d[i]>1) { if (!a) a=d[i]; else b=d[i]; }
        printf("  ratio="); print_i128(b/a);
    }
    printf("\n");
}

static void run_graph_ops(const char *name, int V, int edges[][2], int E, int flip_e) {
    i128 *M = calloc((size_t)V*V, sizeof(i128));
    i128 *d = calloc(V, sizeof(i128));
    int deg[64] = {0};
    for (int e=0;e<E;e++) { deg[edges[e][0]]++; deg[edges[e][1]]++; }

    // Q = D + A
    for (int i=0;i<V;i++) M[i*V+i] = deg[i];
    for (int e=0;e<E;e++) { int u=edges[e][0], v=edges[e][1]; M[u*V+v]++; M[v*V+u]++; }
    int rk = snf_rect(V, V, M, d);
    char tag[64];
    snprintf(tag, sizeof(tag), "%s Q=D+A", name);
    print_snf(tag, V, rk, d);

    // L_{-e}
    if (flip_e >= 0) {
        memset(M, 0, (size_t)V*V*sizeof(i128));
        for (int i=0;i<V;i++) M[i*V+i] = deg[i];
        for (int e=0;e<E;e++) {
            int u=edges[e][0], v=edges[e][1];
            int s = (e == flip_e) ? 1 : -1;
            M[u*V+v] += s; M[v*V+u] += s;
        }
        rk = snf_rect(V, V, M, d);
        snprintf(tag, sizeof(tag), "%s L_-e(%d)", name, flip_e);
        print_snf(tag, V, rk, d);
    }
    free(M); free(d);
}

int main(void) {
    printf("=== 1. GENERALIZED PETERSEN GP(n,k) Q=D+A (n=5..15) ===\n");
    for (int n=5; n<=15; n++) {
        for (int k=1; 2*k < n; k++) {
            int edges[100][2], E=0;
            for (int i=0;i<n;i++) {
                edges[E][0]=i; edges[E][1]=(i+1)%n; E++;
                edges[E][0]=i; edges[E][1]=n+i; E++;
                edges[E][0]=n+i; edges[E][1]=n+(i+k)%n; E++;
            }
            char nm[32]; snprintf(nm, sizeof(nm), "GP(%d,%d)", n, k);
            run_graph_ops(nm, 2*n, edges, E, -1);
        }
    }

    printf("\n=== 2. MOBIUS LADDERS M_n (n=3..16): Q=D+A, L_-spoke, L_-rim ===\n");
    for (int n=3; n<=16; n++) {
        int edges[100][2], E=0;
        // outer 2n-cycle 0..2n-1 + spokes (i, i+n)
        for (int i=0;i<2*n;i++) { edges[E][0]=i; edges[E][1]=(i+1)%(2*n); E++; }
        for (int i=0;i<n;i++) { edges[E][0]=i; edges[E][1]=i+n; E++; }
        char nm[32]; snprintf(nm, sizeof(nm), "M_%d", n);
        // flip rim edge (0) and spoke edge (2*n)
        run_graph_ops(nm, 2*n, edges, E, 0);
        // also spoke flip only
        i128 *M = calloc((size_t)(2*n)*(2*n), sizeof(i128));
        i128 *d = calloc(2*n, sizeof(i128));
        int V = 2*n;
        for (int i=0;i<V;i++) M[i*V+i] = 3;
        for (int e=0;e<E;e++) {
            int u=edges[e][0], v=edges[e][1];
            int s = (e == 2*n) ? 1 : -1;
            M[u*V+v] += s; M[v*V+u] += s;
        }
        int rk = snf_rect(V, V, M, d);
        char tag[64]; snprintf(tag, sizeof(tag), "M_%d L_-spoke", n);
        print_snf(tag, V, rk, d);
        free(M); free(d);
    }

    printf("\n=== 3. PRISMS P_n = C_n x K_2 (n=3..14): Q=D+A & L_-spoke & L_-rim ===\n");
    for (int n=3; n<=14; n++) {
        int edges[100][2], E=0;
        for (int i=0;i<n;i++) {
            edges[E][0]=i; edges[E][1]=(i+1)%n; E++;
            edges[E][0]=n+i; edges[E][1]=n+(i+1)%n; E++;
            edges[E][0]=i; edges[E][1]=n+i; E++;
        }
        char nm[32]; snprintf(nm, sizeof(nm), "P_%d", n);
        run_graph_ops(nm, 2*n, edges, E, 2); // edge 2 is spoke (0,n)
    }

    printf("\n=== 4. CIRCULANTS C_n(1,2) (n=5..16): Q=D+A & L_-e1 & L_-e2 ===\n");
    for (int n=5; n<=16; n++) {
        int edges[100][2], E=0;
        for (int i=0;i<n;i++) {
            edges[E][0]=i; edges[E][1]=(i+1)%n; E++;
            edges[E][0]=i; edges[E][1]=(i+2)%n; E++;
        }
        char nm[32]; snprintf(nm, sizeof(nm), "C_%d(1,2)", n);
        run_graph_ops(nm, n, edges, E, 0);
    }
    return 0;
}
