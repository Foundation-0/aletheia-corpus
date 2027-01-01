/* Probe 3: Twisted Signed Clique 2-Complex Homology H_1^sigma(K_n, sigma)
 * Verifies Cherry-Line-Graph Theorem: H_1^sigma(K_n,sigma)=Z^{c(Gamma(H))-1} (0 torsion), Paley, & 13v RP^2. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <assert.h>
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
        for (int i = r+1; i < R; i++) if (M[i*C+c] % p) { int f=M[i*C+c]%p; for (int j=c; j<C; j++) M[i*C+j]=(int)(((long long)M[i*C+j]-(long long)f*M[r*C+j])%p+p)%p; }
        r++;
    }
    return r;
}
static int ccomp(int n, int sig[20][20]) {
    int s[20][20], neg[200][2], m = 0, vis[200] = {0}, cc = 0, q[200];
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) s[i][j] = sig[i][j]*sig[0][i]*sig[0][j];
    for (int u = 1; u < n; u++) for (int v = u+1; v < n; v++) if (s[u][v]==-1) { neg[m][0]=u; neg[m][1]=v; m++; }
    for (int i = 0; i < m; i++) if (!vis[i]) {
        int h = 0, t = 0; q[t++] = i; vis[i] = 1; cc++;
        while (h < t) {
            int a = q[h++], u1 = neg[a][0], v1 = neg[a][1];
            for (int b = 0; b < m; b++) if (!vis[b]) {
                int u2 = neg[b][0], v2 = neg[b][1], x = -1, y = -1;
                if (u1==u2){x=v1;y=v2;} else if (u1==v2){x=v1;y=u2;} else if (v1==u2){x=u1;y=v2;} else if (v1==v2){x=u1;y=u2;}
                if (x >= 0 && s[x][y] == 1) { vis[b] = 1; q[t++] = b; }
            }
        }
    }
    return cc;
}
static void eval(int n, int adj[20][20], int sig[20][20], int tw, int *b1, int *t2, int *t3, int *t5) {
    int ei[20][20], E = 0, tr[400][3], T = 0, ps[4] = {1000003, 2, 3, 5}, rk[4] = {0};
    for (int u = 0; u < n; u++) for (int v = u+1; v < n; v++) if (adj[u][v]) ei[u][v] = E++;
    for (int u = 0; u < n; u++) for (int v = u+1; v < n; v++) if (adj[u][v])
        for (int w = v+1; w < n; w++) if (adj[u][w] && adj[v][w] && sig[u][v]*sig[v][w]*sig[u][w]==1) { tr[T][0]=u; tr[T][1]=v; tr[T][2]=w; T++; }
    int *D1 = calloc((size_t)n * E, sizeof(int)), *M = T ? malloc((size_t)E * T * sizeof(int)) : NULL;
    for (int u = 0; u < n; u++) for (int v = u+1; v < n; v++) if (adj[u][v]) { D1[v*E+ei[u][v]]=1; D1[u*E+ei[u][v]]=(tw&&sig[u][v]==-1)?1:1000002; }
    int r1 = rkp(n, E, D1, 1000003); free(D1);
    for (int pi = 0; T && pi < 4; pi++) {
        int p = ps[pi]; memset(M, 0, (size_t)E * T * sizeof(int));
        for (int ti = 0; ti < T; ti++) { int u=tr[ti][0], v=tr[ti][1], w=tr[ti][2]; M[ei[v][w]*T+ti]=1; M[ei[u][w]*T+ti]=p-1; M[ei[u][v]*T+ti]=(tw&&sig[v][w]==-1)?p-1:1; }
        rk[pi] = rkp(E, T, M, p);
    }
    free(M); *b1 = (E - r1) - rk[0]; *t2 = rk[0]-rk[1]; *t3 = rk[0]-rk[2]; *t5 = rk[0]-rk[3];
}
int main(void) {
    int adj[20][20], sig[20][20], ru[15], rv[15], m = 0, b1, t2, t3, t5;
    for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) adj[i][j] = (i != j);
    for (int u = 1; u < 7; u++) for (int v = u+1; v < 7; v++) { ru[m]=u; rv[m]=v; m++; }
    for (int mk = 0; mk < (1 << 15); mk++) {
        for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) sig[i][j] = 1;
        for (int k = 0; k < 15; k++) if ((mk >> k) & 1) sig[ru[k]][rv[k]] = sig[rv[k]][ru[k]] = -1;
        eval(7, adj, sig, 1, &b1, &t2, &t3, &t5); int c = ccomp(7, sig); assert(!t2 && !t3 && !t5 && b1 == (c ? c-1 : 0));
    }
    printf("K_7 EXHAUSTIVE 32768/32768: 0 torsion & 100%% match beta1 = c(Gamma(H)) - 1\n");
    for (int pi = 0; pi < 2; pi++) {
        int n = pi ? 17 : 13, qr[20] = {0}; for (int x = 1; x < n; x++) qr[(x*x)%n] = 1;
        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { adj[i][j]=(i!=j); sig[i][j]=qr[(j-i+n)%n]?1:-1; }
        eval(n, adj, sig, 1, &b1, &t2, &t3, &t5); assert(!t2 && !t3 && !t5 && b1 == ccomp(n,sig)-1);
        printf("Paley K_%d TWIST: b1=%d tors=(%d,%d,%d) | ", n, b1, t2, t3, t5);
        eval(n, adj, sig, 0, &b1, &t2, &t3, &t5); assert(t2 == 1); printf("UNTWIST: b1=%d tors=(%d,%d,%d)\n", b1, t2, t3, t5);
    }
    memset(adj, 0, sizeof(adj)); for (int i=0;i<13;i++) for (int j=0;j<13;j++) sig[i][j]=1;
    for (int k = 0; k < 6; k++) { int a=1+k, b=1+(k+1)%6, r=7+k, r2=7+(k+1)%6; adj[0][a]=adj[a][0]=adj[a][b]=adj[b][a]=adj[r][r2]=adj[r2][r]=1; for (int d=0;d<3;d++) { int w=7+(2*k+d)%6; adj[a][w]=adj[w][a]=1; } }
    eval(13, adj, sig, 1, &b1, &t2, &t3, &t5); assert(t2 == 1);
    printf("Non-complete 13v flag RP^2 (G!=K_13): b1=%d, 2-torsion=%d (sharp boundary!)\n", b1, t2);
    return 0;
}
