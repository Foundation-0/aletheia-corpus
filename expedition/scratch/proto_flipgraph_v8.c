#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_RANK 72
#define MAX_EDGES 4096
#define POOL_CAP 1024

typedef struct {
    int m, n, p;
    int rank;
    uint16_t u[MAX_RANK];
    uint16_t v[MAX_RANK];
    uint16_t w[MAX_RANK];
} Scheme16;

typedef struct {
    uint8_t i, j, mode;
} Edge;

typedef struct {
    Scheme16 s;
    Edge edges[MAX_EDGES];
    int ne;
} FastState;

static uint64_t rng_state = 0x243f6a8885a308d3ULL;

static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

static uint64_t scheme_hash(const Scheme16 *s) {
    uint64_t h = 0;
    for (int i = 0; i < s->rank; i++) {
        uint64_t t = ((uint64_t)s->u[i] << 32) | ((uint64_t)s->v[i] << 16) | (uint64_t)s->w[i];
        t ^= t >> 33;
        t *= 0xff51afd7ed558ccdULL;
        t ^= t >> 33;
        h ^= t;
    }
    return h;
}

static int verify_scheme(const Scheme16 *s) {
    for (int a = 0; a < s->m; a++)
        for (int b = 0; b < s->n; b++) {
            uint16_t bit1 = (uint16_t)(1u << (a * s->n + b));
            for (int c = 0; c < s->n; c++)
                for (int d = 0; d < s->p; d++) {
                    uint16_t bit2 = (uint16_t)(1u << (c * s->p + d));
                    uint16_t acc = 0;
                    for (int r = 0; r < s->rank; r++)
                        if ((s->u[r] & bit1) && (s->v[r] & bit2)) acc ^= s->w[r];
                    uint16_t expected = (b == c) ? (uint16_t)(1u << (a * s->p + d)) : 0u;
                    if (acc != expected) return 0;
                }
        }
    return 1;
}

static void init_standard(Scheme16 *s, int m, int n, int p) {
    s->m = m; s->n = n; s->p = p;
    s->rank = 0;
    for (int i = 0; i < m; i++)
        for (int j = 0; j < n; j++)
            for (int k = 0; k < p; k++) {
                s->u[s->rank] = (uint16_t)(1u << (i * n + j));
                s->v[s->rank] = (uint16_t)(1u << (j * p + k));
                s->w[s->rank] = (uint16_t)(1u << (i * p + k));
                s->rank++;
            }
}

static inline void delete_term(Scheme16 *s, int idx) {
    s->rank--;
    s->u[idx] = s->u[s->rank];
    s->v[idx] = s->v[s->rank];
    s->w[idx] = s->w[s->rank];
}

static int reduce_scheme(Scheme16 *s) {
    int reduced = 0;
    int changed = 1;
    while (changed) {
        changed = 0;
        for (int i = 0; i < s->rank; ) {
            if (!s->u[i] || !s->v[i] || !s->w[i]) {
                delete_term(s, i);
                changed = 1; reduced = 1;
            } else i++;
        }
        for (int i = 0; i < s->rank && !changed; i++) {
            uint16_t ui = s->u[i], vi = s->v[i], wi = s->w[i];
            for (int j = i + 1; j < s->rank; j++) {
                if (ui == s->u[j] && vi == s->v[j]) {
                    s->w[i] ^= s->w[j]; delete_term(s, j);
                    changed = 1; reduced = 1; break;
                }
                if (ui == s->u[j] && wi == s->w[j]) {
                    s->v[i] ^= s->v[j]; delete_term(s, j);
                    changed = 1; reduced = 1; break;
                }
                if (vi == s->v[j] && wi == s->w[j]) {
                    s->u[i] ^= s->u[j]; delete_term(s, j);
                    changed = 1; reduced = 1; break;
                }
            }
        }
    }
    return reduced;
}

static void rebuild_edges(FastState *fs) {
    const Scheme16 *s = &fs->s;
    int R = s->rank;
    int ne = 0;
    for (int i = 0; i < R; i++) {
        uint16_t ui = s->u[i], vi = s->v[i], wi = s->w[i];
        for (int j = i + 1; j < R; j++) {
            if (ui == s->u[j] && ne < MAX_EDGES) fs->edges[ne++] = (Edge){(uint8_t)i, (uint8_t)j, 0};
            if (vi == s->v[j] && ne < MAX_EDGES) fs->edges[ne++] = (Edge){(uint8_t)i, (uint8_t)j, 1};
            if (wi == s->w[j] && ne < MAX_EDGES) fs->edges[ne++] = (Edge){(uint8_t)i, (uint8_t)j, 2};
        }
    }
    fs->ne = ne;
}

/* Return: 0=stuck, 1=flipped, 2=reduced */
static inline int fast_flip_step(FastState *fs) {
    if (fs->ne == 0) return 0;
    Edge e = fs->edges[xorshift64() % (uint64_t)fs->ne];
    int dir = (int)(xorshift64() & 1ULL);
    int i = e.i, j = e.j;
    Scheme16 *s = &fs->s;
    int ch1_idx, ch1_mode, ch2_idx, ch2_mode;
    if (e.mode == 0) {
        if (dir == 0) { s->v[i] ^= s->v[j]; s->w[j] ^= s->w[i]; ch1_idx = i; ch1_mode = 1; ch2_idx = j; ch2_mode = 2; }
        else          { s->v[j] ^= s->v[i]; s->w[i] ^= s->w[j]; ch1_idx = j; ch1_mode = 1; ch2_idx = i; ch2_mode = 2; }
    } else if (e.mode == 1) {
        if (dir == 0) { s->u[i] ^= s->u[j]; s->w[j] ^= s->w[i]; ch1_idx = i; ch1_mode = 0; ch2_idx = j; ch2_mode = 2; }
        else          { s->u[j] ^= s->u[i]; s->w[i] ^= s->w[j]; ch1_idx = j; ch1_mode = 0; ch2_idx = i; ch2_mode = 2; }
    } else {
        if (dir == 0) { s->u[i] ^= s->u[j]; s->v[j] ^= s->v[i]; ch1_idx = i; ch1_mode = 0; ch2_idx = j; ch2_mode = 1; }
        else          { s->u[j] ^= s->u[i]; s->v[i] ^= s->v[j]; ch1_idx = j; ch1_mode = 0; ch2_idx = i; ch2_mode = 1; }
    }

    if (!s->u[ch1_idx] || !s->v[ch1_idx] || !s->w[ch1_idx] ||
        !s->u[ch2_idx] || !s->v[ch2_idx] || !s->w[ch2_idx]) {
        reduce_scheme(s);
        rebuild_edges(fs);
        return 2;
    }

    int ne = fs->ne;
    int out = 0;
    Edge *edges = fs->edges;
    for (int k = 0; k < ne; k++) {
        Edge ek = edges[k];
        if ((ek.mode == ch1_mode && (ek.i == ch1_idx || ek.j == ch1_idx)) ||
            (ek.mode == ch2_mode && (ek.i == ch2_idx || ek.j == ch2_idx))) {
            continue;
        }
        edges[out++] = ek;
    }

    int R = s->rank;
    int hit_red = 0;
    uint16_t *arr1 = (ch1_mode == 0) ? s->u : ((ch1_mode == 1) ? s->v : s->w);
    uint16_t val1 = arr1[ch1_idx];
    for (int k = 0; k < R; k++) {
        if (k == ch1_idx) continue;
        if (arr1[k] == val1) {
            int match = (s->u[k] == s->u[ch1_idx]) + (s->v[k] == s->v[ch1_idx]) + (s->w[k] == s->w[ch1_idx]);
            if (match >= 2) { hit_red = 1; break; }
            if (out < MAX_EDGES) {
                uint8_t a = (uint8_t)(k < ch1_idx ? k : ch1_idx);
                uint8_t b = (uint8_t)(k < ch1_idx ? ch1_idx : k);
                edges[out++] = (Edge){a, b, (uint8_t)ch1_mode};
            }
        }
    }
    if (!hit_red) {
        uint16_t *arr2 = (ch2_mode == 0) ? s->u : ((ch2_mode == 1) ? s->v : s->w);
        uint16_t val2 = arr2[ch2_idx];
        for (int k = 0; k < R; k++) {
            if (k == ch2_idx) continue;
            if (arr2[k] == val2) {
                int match = (s->u[k] == s->u[ch2_idx]) + (s->v[k] == s->v[ch2_idx]) + (s->w[k] == s->w[ch2_idx]);
                if (match >= 2) { hit_red = 1; break; }
                if (out < MAX_EDGES) {
                    uint8_t a = (uint8_t)(k < ch2_idx ? k : ch2_idx);
                    uint8_t b = (uint8_t)(k < ch2_idx ? ch2_idx : k);
                    edges[out++] = (Edge){a, b, (uint8_t)ch2_mode};
                }
            }
        }
    }
    if (hit_red) {
        reduce_scheme(s);
        rebuild_edges(fs);
        return 2;
    }
    fs->ne = out;
    return 1;
}

static void random_plus_move(FastState *fs) {
    Scheme16 *s = &fs->s;
    int R = s->rank;
    if (R + 1 >= MAX_RANK) return;
    int i = (int)(xorshift64() % (uint64_t)R);
    int j = (i + 1 + (int)(xorshift64() % (uint64_t)(R - 1))) % R;
    uint16_t u1 = s->u[i], v1 = s->v[i], w1 = s->w[i];
    uint16_t u2 = s->u[j], v2 = s->v[j], w2 = s->w[j];
    int k = s->rank++;
    int perm = (int)(xorshift64() % 6ULL);
    switch (perm) {
        case 0:
            s->u[i] = u1;       s->v[i] = v1 ^ v2; s->w[i] = w1;
            s->u[j] = u1;       s->v[j] = v2;      s->w[j] = w1 ^ w2;
            s->u[k] = u1 ^ u2;  s->v[k] = v2;      s->w[k] = w2;
            break;
        case 1:
            s->u[i] = u1;       s->v[i] = v1;      s->w[i] = w1 ^ w2;
            s->u[j] = u1;       s->v[j] = v1 ^ v2; s->w[j] = w2;
            s->u[k] = u1 ^ u2;  s->v[k] = v2;      s->w[k] = w2;
            break;
        case 2:
            s->u[i] = u1 ^ u2;  s->v[i] = v1;      s->w[i] = w1;
            s->u[j] = u2;       s->v[j] = v1;      s->w[j] = w1 ^ w2;
            s->u[k] = u2;       s->v[k] = v1 ^ v2; s->w[k] = w2;
            break;
        case 3:
            s->u[i] = u1;       s->v[i] = v1;      s->w[i] = w1 ^ w2;
            s->u[j] = u1 ^ u2;  s->v[j] = v1;      s->w[j] = w2;
            s->u[k] = u2;       s->v[k] = v1 ^ v2; s->w[k] = w2;
            break;
        case 4:
            s->u[i] = u1 ^ u2;  s->v[i] = v1;      s->w[i] = w1;
            s->u[j] = u2;       s->v[j] = v1 ^ v2; s->w[j] = w1;
            s->u[k] = u2;       s->v[k] = v2;      s->w[k] = w1 ^ w2;
            break;
        default:
            s->u[i] = u1;       s->v[i] = v1 ^ v2; s->w[i] = w1;
            s->u[j] = u1 ^ u2;  s->v[j] = v2;      s->w[j] = w1;
            s->u[k] = u2;       s->v[k] = v2;      s->w[k] = w1 ^ w2;
            break;
    }
    reduce_scheme(s);
    rebuild_edges(fs);
}

typedef struct {
    Scheme16 items[POOL_CAP];
    uint64_t hashes[POOL_CAP];
    int degs[POOL_CAP];
    int sz;
} Pool;

static int pool_add(Pool *p, const Scheme16 *s, int deg) {
    uint64_t h = scheme_hash(s);
    for (int i = 0; i < p->sz; i++) if (p->hashes[i] == h) return 0;
    if (p->sz < POOL_CAP) {
        p->items[p->sz] = *s;
        p->hashes[p->sz] = h;
        p->degs[p->sz] = deg;
        p->sz++;
        return 1;
    }
    /* Keep higher-degree schemes (avoid ne==0 traps!) */
    int min_i = 0;
    for (int i = 1; i < p->sz; i++) if (p->degs[i] < p->degs[min_i]) min_i = i;
    if (deg > p->degs[min_i]) {
        p->items[min_i] = *s;
        p->hashes[min_i] = h;
        p->degs[min_i] = deg;
        return 1;
    }
    return 0;
}

static void save_scheme(const char *path, const Scheme16 *s) {
    FILE *fp = fopen(path, "w");
    if (!fp) return;
    fprintf(fp, "%d %d %d %d\n", s->m, s->n, s->p, s->rank);
    for (int i = 0; i < s->rank; i++)
        fprintf(fp, "%u %u %u\n", s->u[i], s->v[i], s->w[i]);
    fclose(fp);
}

static Scheme16 search_tensor(int m, int n, int p, int target, uint64_t seed, double max_sec) {
    rng_state = seed;
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    Scheme16 start;
    init_standard(&start, m, n, p);
    Pool *pools = (Pool *)calloc(MAX_RANK + 1, sizeof(Pool));
    FastState fs0;
    fs0.s = start;
    rebuild_edges(&fs0);
    pool_add(&pools[start.rank], &start, fs0.ne);

    int cur_rank = start.rank;
    int best_rank = start.rank;
    Scheme16 best = start;
    long long total_steps = 0;

    while (cur_rank > target) {
        Pool *cp = &pools[cur_rank];
        if (cp->sz == 0) break;

        int near = (cur_rank <= target + 4);
        int target_pool = (cur_rank <= target + 3) ? 1024 : (near ? 768 : 512);
        int wlen = (cur_rank <= target + 2) ? 200000 : ((cur_rank <= target + 5) ? 60000 : 12000);
        int max_w = (cur_rank <= target + 2) ? 8000 : ((cur_rank <= target + 5) ? 4000 : 3000);

        for (int w = 0; w < max_w && best_rank > target; w++) {
            FastState fs;
            fs.s = cp->items[w % cp->sz];
            rebuild_edges(&fs);

            /* Near bottom (<= target+2), occasionally apply 1 plus-move to escape narrow basins */
            if (cur_rank <= target + 2 && (fs.ne == 0 || (w % 5 == 4))) {
                random_plus_move(&fs);
            }

            for (int st = 0; st < wlen; st++) {
                total_steps++;
                int rc = fast_flip_step(&fs);
                if (rc == 0) break;
                if (rc == 2 && fs.s.rank < cur_rank) {
                    pool_add(&pools[fs.s.rank], &fs.s, fs.ne);
                    if (fs.s.rank < best_rank) {
                        best_rank = fs.s.rank;
                        best = fs.s;
                    }
                    break; /* <-- CRITICAL FIX: stop immediately upon reducing! */
                }
            }
            if (pools[cur_rank - 1].sz >= target_pool) break;
            if ((w & 63) == 63) {
                clock_gettime(CLOCK_MONOTONIC, &t1);
                double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
                if (el > max_sec) break;
            }
        }

        clock_gettime(CLOCK_MONOTONIC, &t1);
        double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
        if (best_rank <= target) {
            printf("  HIT TARGET <%d,%d,%d> rank=%d steps=%lld (%.1fM/s) t=%.3fs verify=%s\n",
                   m, n, p, best_rank, total_steps, (double)total_steps / (el * 1e6 + 1e-9),
                   el, verify_scheme(&best) ? "PASS" : "FAIL");
            fflush(stdout);
            break;
        }
        int nxt = cur_rank - 1;
        while (nxt > best_rank && pools[nxt].sz == 0) nxt--;
        if (pools[nxt].sz == 0 || el > max_sec) break;
        cur_rank = nxt;
        int max_d = 0, sum_d = 0;
        for (int i = 0; i < pools[cur_rank].sz; i++) {
            if (pools[cur_rank].degs[i] > max_d) max_d = pools[cur_rank].degs[i];
            sum_d += pools[cur_rank].degs[i];
        }
        printf("  <%d,%d,%d> rank=%2d pool=%4d max_d=%3d avg_d=%4.1f best=%2d steps=%lld (%.1fM/s) t=%.2fs\n",
               m, n, p, cur_rank, pools[cur_rank].sz, max_d,
               (double)sum_d / pools[cur_rank].sz, best_rank, total_steps,
               (double)total_steps / (el * 1e6 + 1e-9), el);
        fflush(stdout);
    }

    free(pools);
    return best;
}

int main(void) {
    /* Quick warm-up checks + <4,4,4> target 47! */
    Scheme16 b444 = search_tensor(4, 4, 4, 47, 0x243f6a8885a308d3ULL, 45.0);
    printf("FINAL <4,4,4> rank=%d verify=%s\n", b444.rank, verify_scheme(&b444) ? "PASS" : "FAIL");
    if (b444.rank <= 47 && verify_scheme(&b444)) {
        save_scheme("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/scheme_444_47.txt", &b444);
        printf("SAVED EXACT <4,4,4> RANK-%d SCHEME!\n", b444.rank);
    }
    return 0;
}
