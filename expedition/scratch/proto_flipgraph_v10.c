#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_RANK 72
#define MAX_EDGES 4096
#define POOL_CAP 2048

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

static inline int pop16(uint16_t x) { return __builtin_popcount((unsigned int)x); }

static uint64_t scheme_hash(const Scheme16 *s) {
    uint64_t h = 0;
    for (int i = 0; i < s->rank; i++) {
        uint64_t t = ((uint64_t)s->u[i] << 32) | ((uint64_t)s->v[i] << 16) | (uint64_t)s->w[i];
        t ^= t >> 33; t *= 0xff51afd7ed558ccdULL; t ^= t >> 33;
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
    s->m = m; s->n = n; s->p = p; s->rank = 0;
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
    int reduced = 0, changed = 1;
    while (changed) {
        changed = 0;
        for (int i = 0; i < s->rank; ) {
            if (!s->u[i] || !s->v[i] || !s->w[i]) {
                delete_term(s, i); changed = 1; reduced = 1;
            } else i++;
        }
        for (int i = 0; i < s->rank && !changed; i++) {
            uint16_t ui = s->u[i], vi = s->v[i], wi = s->w[i];
            for (int j = i + 1; j < s->rank; j++) {
                if (ui == s->u[j] && vi == s->v[j]) { s->w[i] ^= s->w[j]; delete_term(s, j); changed = 1; reduced = 1; break; }
                if (ui == s->u[j] && wi == s->w[j]) { s->v[i] ^= s->v[j]; delete_term(s, j); changed = 1; reduced = 1; break; }
                if (vi == s->v[j] && wi == s->w[j]) { s->u[i] ^= s->u[j]; delete_term(s, j); changed = 1; reduced = 1; break; }
            }
        }
    }
    return reduced;
}

static void rebuild_edges(FastState *fs) {
    const Scheme16 *s = &fs->s;
    int R = s->rank, ne = 0;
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

/* Uniform flip restricted ONLY to popcount <= max_pop (zero drift!) */
static inline int capped_flip_step(FastState *fs, int max_pop) {
    if (fs->ne == 0) return 0;
    Scheme16 *s = &fs->s;
    Edge e = fs->edges[0];
    int dir = 0, i = 0, j = 0, ok = 0;
    for (int a = 0; a < 8; a++) {
        uint64_t r = xorshift64();
        e = fs->edges[r % (uint64_t)fs->ne];
        dir = (int)((r >> 32) & 1ULL);
        i = e.i; j = e.j;
        uint16_t nv1, nv2;
        if (e.mode == 0) {
            if (dir == 0) { nv1 = s->v[i] ^ s->v[j]; nv2 = s->w[j] ^ s->w[i]; }
            else          { nv1 = s->v[j] ^ s->v[i]; nv2 = s->w[i] ^ s->w[j]; }
        } else if (e.mode == 1) {
            if (dir == 0) { nv1 = s->u[i] ^ s->u[j]; nv2 = s->w[j] ^ s->w[i]; }
            else          { nv1 = s->u[j] ^ s->u[i]; nv2 = s->w[i] ^ s->w[j]; }
        } else {
            if (dir == 0) { nv1 = s->u[i] ^ s->u[j]; nv2 = s->v[j] ^ s->v[i]; }
            else          { nv1 = s->u[j] ^ s->u[i]; nv2 = s->v[i] ^ s->v[j]; }
        }
        if (pop16(nv1) <= max_pop && pop16(nv2) <= max_pop) { ok = 1; break; }
    }
    if (!ok) return 1;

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
        reduce_scheme(s); rebuild_edges(fs); return 2;
    }

    int ne = fs->ne, out = 0;
    Edge *edges = fs->edges;
    for (int k = 0; k < ne; k++) {
        Edge ek = edges[k];
        if ((ek.mode == ch1_mode && (ek.i == ch1_idx || ek.j == ch1_idx)) ||
            (ek.mode == ch2_mode && (ek.i == ch2_idx || ek.j == ch2_idx))) continue;
        edges[out++] = ek;
    }
    int R = s->rank, hit_red = 0;
    uint16_t *arr1 = (ch1_mode == 0) ? s->u : ((ch1_mode == 1) ? s->v : s->w);
    uint16_t val1 = arr1[ch1_idx];
    for (int k = 0; k < R; k++) {
        if (k == ch1_idx) continue;
        if (arr1[k] == val1) {
            if ((s->u[k]==s->u[ch1_idx]) + (s->v[k]==s->v[ch1_idx]) + (s->w[k]==s->w[ch1_idx]) >= 2) { hit_red = 1; break; }
            if (out < MAX_EDGES) edges[out++] = (Edge){(uint8_t)(k<ch1_idx?k:ch1_idx), (uint8_t)(k<ch1_idx?ch1_idx:k), (uint8_t)ch1_mode};
        }
    }
    if (!hit_red) {
        uint16_t *arr2 = (ch2_mode == 0) ? s->u : ((ch2_mode == 1) ? s->v : s->w);
        uint16_t val2 = arr2[ch2_idx];
        for (int k = 0; k < R; k++) {
            if (k == ch2_idx) continue;
            if (arr2[k] == val2) {
                if ((s->u[k]==s->u[ch2_idx]) + (s->v[k]==s->v[ch2_idx]) + (s->w[k]==s->w[ch2_idx]) >= 2) { hit_red = 1; break; }
                if (out < MAX_EDGES) edges[out++] = (Edge){(uint8_t)(k<ch2_idx?k:ch2_idx), (uint8_t)(k<ch2_idx?ch2_idx:k), (uint8_t)ch2_mode};
            }
        }
    }
    if (hit_red) { reduce_scheme(s); rebuild_edges(fs); return 2; }
    fs->ne = out;
    return 1;
}

/* ALSO check 1-step lookahead reduction: scan all edges for ANY immediate reducing flip! */
static int greedy_reduce_1step(FastState *fs) {
    Scheme16 *s = &fs->s;
    int R = s->rank;
    for (int e_idx = 0; e_idx < fs->ne; e_idx++) {
        Edge e = fs->edges[e_idx];
        int i = e.i, j = e.j;
        for (int dir = 0; dir < 2; dir++) {
            int a = (dir == 0) ? i : j;
            int b = (dir == 0) ? j : i;
            uint16_t na, nb;
            if (e.mode == 0) {
                na = s->v[a] ^ s->v[b]; nb = s->w[b] ^ s->w[a];
                if (!na || !nb) goto apply_now;
                for (int k = 0; k < R; k++) {
                    if (k != a && s->v[k] == na && (s->u[k] == s->u[a] || s->w[k] == s->w[a])) goto apply_now;
                    if (k != b && s->w[k] == nb && (s->u[k] == s->u[b] || s->v[k] == s->v[b])) goto apply_now;
                }
            } else if (e.mode == 1) {
                na = s->u[a] ^ s->u[b]; nb = s->w[b] ^ s->w[a];
                if (!na || !nb) goto apply_now;
                for (int k = 0; k < R; k++) {
                    if (k != a && s->u[k] == na && (s->v[k] == s->v[a] || s->w[k] == s->w[a])) goto apply_now;
                    if (k != b && s->w[k] == nb && (s->u[k] == s->u[b] || s->v[k] == s->v[b])) goto apply_now;
                }
            } else {
                na = s->u[a] ^ s->u[b]; nb = s->v[b] ^ s->v[a];
                if (!na || !nb) goto apply_now;
                for (int k = 0; k < R; k++) {
                    if (k != a && s->u[k] == na && (s->v[k] == s->v[a] || s->w[k] == s->w[a])) goto apply_now;
                    if (k != b && s->v[k] == nb && (s->u[k] == s->u[b] || s->w[k] == s->w[b])) goto apply_now;
                }
            }
            continue;
        apply_now:
            if (e.mode == 0) { s->v[a] ^= s->v[b]; s->w[b] ^= s->w[a]; }
            else if (e.mode == 1) { s->u[a] ^= s->u[b]; s->w[b] ^= s->w[a]; }
            else { s->u[a] ^= s->u[b]; s->v[b] ^= s->v[a]; }
            reduce_scheme(s);
            rebuild_edges(fs);
            return 1;
        }
    }
    return 0;
}

typedef struct {
    Scheme16 items[POOL_CAP];
    uint64_t hashes[POOL_CAP];
    int sz;
} Pool;

static int pool_add(Pool *p, const Scheme16 *s) {
    uint64_t h = scheme_hash(s);
    for (int i = 0; i < p->sz; i++) if (p->hashes[i] == h) return 0;
    if (p->sz < POOL_CAP) {
        p->items[p->sz] = *s; p->hashes[p->sz] = h; p->sz++;
        return 1;
    }
    int idx = (int)(xorshift64() % (uint64_t)POOL_CAP);
    p->items[idx] = *s; p->hashes[idx] = h;
    return 1;
}

int main(int argc, char **argv) {
    int max_pop = (argc > 1) ? atoi(argv[1]) : 4;
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    Scheme16 start;
    init_standard(&start, 4, 4, 4);
    Pool *pools = (Pool *)calloc(MAX_RANK + 1, sizeof(Pool));
    pool_add(&pools[64], &start);

    int cur_rank = 64, best_rank = 64;
    Scheme16 best = start;
    long long total_steps = 0;

    printf("Hard-capped uniform flip-graph <4,4,4> max_pop=%d\n", max_pop);
    fflush(stdout);

    while (cur_rank > 47) {
        Pool *cp = &pools[cur_rank];
        if (cp->sz == 0) break;
        /* Relax cap gradually at low ranks */
        int eff_pop = (cur_rank <= 49) ? (max_pop + 2) : ((cur_rank <= 52) ? (max_pop + 1) : max_pop);
        int target_pool = (cur_rank <= 52) ? 512 : 256;
        int wlen = (cur_rank <= 50) ? 100000 : ((cur_rank <= 54) ? 25000 : 4000);
        int max_w = (cur_rank <= 50) ? 4000 : 1500;

        for (int w = 0; w < max_w && best_rank > 47; w++) {
            FastState fs;
            fs.s = cp->items[w % cp->sz];
            rebuild_edges(&fs);
            for (int st = 0; st < wlen; st++) {
                total_steps++;
                int rc = capped_flip_step(&fs, eff_pop);
                if (rc == 0) break;
                if (rc == 2) {
                    while (greedy_reduce_1step(&fs)) {}
                    if (fs.s.rank < cur_rank) {
                        pool_add(&pools[fs.s.rank], &fs.s);
                        if (fs.s.rank < best_rank) { best_rank = fs.s.rank; best = fs.s; }
                        break;
                    }
                }
                /* Periodic 1-step reduction sweep every 64 steps! */
                if ((st & 63) == 63 && greedy_reduce_1step(&fs)) {
                    while (greedy_reduce_1step(&fs)) {}
                    if (fs.s.rank < cur_rank) {
                        pool_add(&pools[fs.s.rank], &fs.s);
                        if (fs.s.rank < best_rank) { best_rank = fs.s.rank; best = fs.s; }
                        break;
                    }
                }
            }
            if (pools[cur_rank - 1].sz >= target_pool) break;
        }
        clock_gettime(CLOCK_MONOTONIC, &t1);
        double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
        if (best_rank <= 47) {
            printf("  BOOM! HIT <4,4,4> rank=%d steps=%lld t=%.3fs verify=%s\n",
                   best_rank, total_steps, el, verify_scheme(&best) ? "PASS" : "FAIL");
            break;
        }
        int nxt = cur_rank - 1;
        while (nxt > best_rank && pools[nxt].sz == 0) nxt--;
        if (pools[nxt].sz == 0 || el > 25.0) break;
        cur_rank = nxt;
        printf("  rank=%2d pool=%4d best=%2d steps=%lld (%.1fM/s) t=%.2fs\n",
               cur_rank, pools[cur_rank].sz, best_rank, total_steps,
               (double)total_steps / (el * 1e6 + 1e-9), el);
        fflush(stdout);
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
    printf("FINAL best=%d verify=%s steps=%lld t=%.3fs\n",
           best.rank, verify_scheme(&best) ? "PASS" : "FAIL", total_steps, el);
    if (best.rank <= 47 && verify_scheme(&best)) {
        FILE *fp = fopen("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/scheme_444_47.txt", "w");
        if (fp) {
            fprintf(fp, "%d %d %d %d\n", best.m, best.n, best.p, best.rank);
            for (int i = 0; i < best.rank; i++)
                fprintf(fp, "%u %u %u\n", best.u[i], best.v[i], best.w[i]);
            fclose(fp);
            printf("SAVED EXACT <4,4,4> RANK-%d SCHEME!\n", best.rank);
        }
    }
    free(pools);
    return 0;
}
