/* pebprice.c — exact rooted t-pebbling price via retrograde losing sets.
 * Usage: pebprice n root t maxm < edges.txt   (edges: "u v" per line, 0-indexed)
 * Prints: "PI <value>" and "L <m> <count>" per mass, plus "CFG <m> <c0,c1,...>"
 * for every losing config (capped at 300000 printed).
 * Correctness: L[m] = ALL losing configs of mass m (no weight filter on
 * enumeration). Winning is monotone in mass, so pi_t = 1 + max{m: L[m] nonempty}
 * and the scan stops at the first empty L[m] (m>=1).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef unsigned __int128 u128;

static int n, root, T, MAXM;
static int adj[64][64], deg[64];

/* hash set of u128 keys */
typedef struct { u128 *keys; uint8_t *used; size_t cap, size; } Set;
static void set_init(Set *s, size_t cap) {
    s->cap = cap; s->size = 0;
    s->keys = calloc(cap, sizeof(u128));
    s->used = calloc(cap, 1);
}
static uint64_t mix(u128 x) {
    uint64_t lo = (uint64_t)x, hi = (uint64_t)(x >> 64);
    lo ^= hi + 0x9e3779b97f4a7c15ULL + (lo << 6) + (lo >> 2);
    lo *= 0xbf58476d1ce4e5b9ULL; lo ^= lo >> 27; lo *= 0x94d049bb133111ebULL; lo ^= lo >> 31;
    return lo;
}
static int set_contains(Set *s, u128 k) {
    size_t i = mix(k) & (s->cap - 1);
    while (s->used[i]) {
        if (s->keys[i] == k) return 1;
        i = (i + 1) & (s->cap - 1);
    }
    return 0;
}
static int set_insert(Set *s, u128 k) { /* returns 1 if newly inserted */
    if (s->size * 10 >= s->cap * 7) { fprintf(stderr, "set full\n"); exit(2); }
    size_t i = mix(k) & (s->cap - 1);
    while (s->used[i]) {
        if (s->keys[i] == k) return 0;
        i = (i + 1) & (s->cap - 1);
    }
    s->used[i] = 1; s->keys[i] = k; s->size++;
    return 1;
}

static int cnt[64];
static u128 encode(void) {
    u128 k = 0;
    for (int i = n - 1; i >= 0; i--) k = k * (MAXM + 1) + cnt[i];
    return k;
}
static void decode(u128 k, int *out) {
    for (int i = 0; i < n; i++) { out[i] = (int)(k % (MAXM + 1)); k /= (MAXM + 1); }
}

static Set Lprev, Lcur;
static long printed = 0;

static void print_cfg(int m) {
    if (printed >= 2000000) return;
    printed++;
    printf("CFG %d ", m);
    for (int i = 0; i < n; i++) printf("%d%c", cnt[i], i + 1 == n ? '\n' : ',');
}

/* enumerate compositions of mass m into n parts; test losing */
static void gen(int idx, int remaining, int m) {
    if (idx == n) {
        if (remaining != 0) return;
        if (cnt[root] >= T) return; /* wins immediately */
        /* check all moves lead into Lprev */
        for (int u = 0; u < n; u++) {
            if (cnt[u] >= 2) {
                for (int e = 0; e < deg[u]; e++) {
                    int v = adj[u][e];
                    cnt[u] -= 2; cnt[v] += 1;
                    u128 k = encode();
                    cnt[v] -= 1; cnt[u] += 2;
                    if (!set_contains(&Lprev, k)) return; /* some move wins */
                }
            }
        }
        /* losing */
        set_insert(&Lcur, encode());
        print_cfg(m);
        return;
    }
    for (int c = 0; c <= remaining; c++) {
        cnt[idx] = c;
        gen(idx + 1, remaining - c, m);
    }
    cnt[idx] = 0;
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: pebprice n root t maxm < edges\n"); return 1; }
    n = atoi(argv[1]); root = atoi(argv[2]); T = atoi(argv[3]); MAXM = atoi(argv[4]);
    if (n > 64 || MAXM > 60) { fprintf(stderr, "too big\n"); return 1; }
    int u, v;
    while (scanf("%d %d", &u, &v) == 2) {
        adj[u][deg[u]++] = v; adj[v][deg[v]++] = u;
    }
    size_t cap = 1 << 22; /* 4M slots */
    set_init(&Lprev, cap); set_init(&Lcur, cap);
    /* mass 0 */
    memset(cnt, 0, sizeof(cnt));
    if (T >= 1) { set_insert(&Lprev, encode()); printf("L 0 1\n"); print_cfg(0); }
    else printf("L 0 0\n");
    int pi = 1;
    for (int m = 1; m <= MAXM; m++) {
        Lcur.size = 0; memset(Lcur.used, 0, Lcur.cap);
        gen(0, m, m);
        printf("L %d %zu\n", m, Lcur.size);
        if (Lcur.size == 0) { pi = m; break; } /* all mass-m win -> pi = m */
        pi = m + 1;
        /* swap */
        Set tmp = Lprev; Lprev = Lcur; Lcur = tmp;
    }
    printf("PI %d\n", pi);
    return 0;
}
