/* Independent rainbow-K_q search (Round 2, Opus).
   Usage: rsearch MODE m s1 q
     MODE=L : 2-layer colouring C_{m,s1} on K_{2m+1}  (vertices 0..m-1 layer0, m..2m-1 layer1, 2m = inf)
     MODE=O : odd-m colouring on Z_m + inf (K_{m+1}), s1 ignored
     MODE=F : read N, m and NxN matrix from stdin
   Exhaustive: every rainbow K_q (q>=2) contains, after a translation, vertex 0 (layer0 nonempty)
   or (layer0 empty) vertex m.  For MODE F no symmetry is used (every vertex tried as minimum).
   Prints number of rainbow K_q found (stops after first unless COUNTALL) and node count. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
static int N, M, Q;
static int col[512][512];
static long long nodes = 0, found = 0;
static int chosen[64];
static int restrictA = 0; /* if 1: forbid layer-0 vertices (used for case A empty) */

static void rec(int depth, u128 used, int *cand, int nc) {
  nodes++;
  if (depth == Q) { found++; if (found <= 3) { printf("RAINBOW:"); for (int i=0;i<Q;i++) printf(" %d", chosen[i]); printf("\n"); } return; }
  if (nc < Q - depth) return;
  int *nc2 = malloc(sizeof(int) * (nc + 1));
  for (int i = 0; i < nc; i++) {
    if (nc - i < Q - depth) break;
    int v = cand[i];
    u128 u2 = used; int ok = 1;
    for (int j = 0; j < depth; j++) { int c = col[chosen[j]][v]; u128 b = ((u128)1) << c; if (u2 & b) { ok = 0; break; } u2 |= b; }
    if (!ok) continue;
    chosen[depth] = v;
    int k = 0;
    for (int t = i + 1; t < nc; t++) {
      int w = cand[t]; u128 u3 = u2; int ok2 = 1;
      for (int j = 0; j <= depth; j++) { int c = col[chosen[j]][w]; u128 b = ((u128)1) << c; if (u3 & b) { ok2 = 0; break; } u3 |= b; }
      if (ok2) nc2[k++] = w;
    }
    rec(depth + 1, u2, nc2, k);
    if (found && !getenv("COUNTALL")) break;
  }
  free(nc2);
}

int main(int argc, char **argv) {
  char mode = argv[1][0];
  if (mode == 'F') {
    if (scanf("%d %d", &N, &M) != 2) return 2;
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) if (scanf("%d", &col[i][j]) != 1) return 2;
    Q = atoi(argv[2]);
  } else {
    M = atoi(argv[2]); int s1 = atoi(argv[3]); Q = atoi(argv[4]);
    if (mode == 'L') {
      N = 2 * M + 1;
      for (int u = 0; u < N; u++) for (int v = 0; v < N; v++) {
        if (u == v) { col[u][v] = -1; continue; }
        int c;
        if (u == 2*M || v == 2*M) { int w = (u == 2*M) ? v : u; c = (w < M) ? (2*w) % M : (2*(w-M) + s1) % M; }
        else if (u < M && v < M) c = (u + v) % M;
        else if (u >= M && v >= M) c = ((u-M) + (v-M) + s1) % M;
        else c = ((u % M) + (v % M)) % M;
        col[u][v] = c;
      }
    } else {
      N = M + 1;
      for (int u = 0; u < N; u++) for (int v = 0; v < N; v++) {
        if (u == v) { col[u][v] = -1; continue; }
        if (u == M) col[u][v] = (2*v) % M; else if (v == M) col[u][v] = (2*u) % M; else col[u][v] = (u+v) % M;
      }
    }
  }
  /* balancedness check */
  int d = (N - 1) / M, bad = 0;
  for (int v = 0; v < N; v++) { int cnt[512]; memset(cnt, 0, sizeof cnt);
    for (int w = 0; w < N; w++) if (w != v) { if (col[v][w] != col[w][v] || col[v][w] < 0 || col[v][w] >= M) bad = 1; else cnt[col[v][w]]++; }
    for (int c = 0; c < M; c++) if (cnt[c] != d) bad = 1; }
  if ((N - 1) % M != 0) bad = 1;
  printf("N=%d m=%d q=%d balanced=%s d=%d\n", N, M, Q, bad ? "NO" : "yes", d);
  int *cand = malloc(sizeof(int) * N);
  if (mode == 'F') {
    for (int v0 = 0; v0 < N && !found; v0++) { chosen[0] = v0; int k = 0; for (int w = v0+1; w < N; w++) cand[k++] = w; rec(1, 0, cand, k); }
  } else if (mode == 'L') {
    /* case 1: (0,0) in S (any rainbow set with layer0 nonempty translates to this) */
    chosen[0] = 0; int k = 0; for (int w = 1; w < N; w++) cand[k++] = w; rec(1, 0, cand, k);
    /* case 2: layer0 empty, (0,1) in S */
    if (!found || getenv("COUNTALL")) { chosen[0] = M; k = 0; for (int w = M+1; w < N; w++) cand[k++] = w; rec(1, 0, cand, k); }
  } else {
    chosen[0] = 0; int k = 0; for (int w = 1; w < N; w++) cand[k++] = w; rec(1, 0, cand, k);
  }
  printf("found=%lld nodes=%lld\n", found, nodes);
  return 0;
}
