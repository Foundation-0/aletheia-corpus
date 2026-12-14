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
    uint8_t i, j, mode; /* mode: 0=(u==u), 1=(v==v), 2=(w==w) */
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

static void init_strassen222(Scheme16 *s) {
    /* Standard Strassen 7-term over F2 */
    static const uint16_t U[7] = { 0x9, 0xC, 0x1, 0x8, 0x3, 0x5, 0xA };
    static const uint16_t V[7] = { 0x9, 0x1, 0xA, 0x5, 0x8, 0x3, 0xC };
    static const uint16_t W[7] = { 0x9, 0xC, 0xA, 0x5, 0x3, 0x8, 0x1 };
    s->m = 2; s->n = 2; s->p = 2; s->rank = 7;
    for (int i = 0; i < 7; i++) { s->u[i] = U[i]; s->v[i] = V[i]; s->w[i] = W[i]; }
}

static uint16_t kron_idx22(uint16_t a, uint16_t b) {
    /* Map 2x2 outer block `a` (bits 0..3) x 2x2 inner block `b` (bits 0..3) -> 4x4 bitmask */
    uint16_t out = 0;
    for (int r1 = 0; r1 < 2; r1++)
        for (int c1 = 0; c1 < 2; c1++)
            if (a & (1u << (2 * r1 + c1)))
                for (int r2 = 0; r2 < 2; r2++)
                    for (int c2 = 0; c2 < 2; c2++)
                        if (b & (1u << (2 * r2 + c2)))
                            out |= (uint16_t)(1u << (4 * (2 * r1 + r2) + (2 * c1 + c2)));
    return out;
}

static void init_kron(Scheme16 *out, const Scheme16 *A, const Scheme16 *B) {
    out->m = 4; out->n = 4; out->p = 4;
    out->rank = 0;
    for (int i = 0; i < A->rank; i++)
        for (int j = 0; j < B->rank; j++) {
            out->u[out->rank] = kron_idx22(A->u[i], B->u[j]);
            out->v[out->rank] = kron_idx22(A->v[i], B->v[j]);
            out->w[out->rank] = kron_idx22(A->w[i], B->w[j]);
            out->rank++;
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

/* O(ne + R) incremental flip step! */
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

    /* Check zero-factor reduction */
    if (!s->u[ch1_idx] || !s->v[ch1_idx] || !s->w[ch1_idx] ||
        !s->u[ch2_idx] || !s->v[ch2_idx] || !s->w[ch2_idx]) {
        reduce_scheme(s);
        rebuild_edges(fs);
        return 2; /* reduced! */
    }

    /* Remove invalidated edges touching (ch1_idx, ch1_mode) or (ch2_idx, ch2_mode) */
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

    /* Add new edges for ch1_idx (mode ch1_mode) and ch2_idx (mode ch2_mode), detecting reductions! */
    int R = s->rank;
    int hit_red = 0;
    uint16_t *arr1 = (ch1_mode == 0) ? s->u : ((ch1_mode == 1) ? s->v : s->w);
    uint16_t val1 = arr1[ch1_idx];
    for (int k = 0; k < R; k++) {
        if (k == ch1_idx) continue;
        if (arr1[k] == val1) {
            /* Check if another factor ALSO matches -> rank reduction! */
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

/* Connected Kauers-Moosbauer `plus` move:
 * Replaces (u_i,v_i,w_i) + (u_j,v_j,w_j) with 3 terms sharing internal edges
 * AND (preferentially) bridging to an existing factor k in the scheme!
 */
static int connected_plus_move(FastState *fs) {
    Scheme16 *s = &fs->s;
    int R = s->rank;
    if (R + 1 >= MAX_RANK) return 0;

    /* Search for pairs (i, j) whose XOR matches an existing u_k, v_k, or w_k */
    int best_i = -1, best_j = -1, best_perm = 0;
    int best_bridges = -1;
    /* Randomize scan start so every call picks a diverse bridge */
    int off = (int)(xorshift64() % (uint64_t)R);
    int tries = 0;
    for (int a = 0; a < R && tries < 400; a++) {
        int i = (a + off) % R;
        for (int b = a + 1; b < R && tries < 400; b++) {
            int j = (b + off) % R;
            uint16_t xu = s->u[i] ^ s->u[j];
            uint16_t xv = s->v[i] ^ s->v[j];
            uint16_t xw = s->w[i] ^ s->w[j];
            if (!xu || !xv || !xw) continue;
            int bu = 0, bv = 0, bw = 0;
            for (int k = 0; k < R; k++) {
                if (s->u[k] == xu) bu++;
                if (s->v[k] == xv) bv++;
                if (s->w[k] == xw) bw++;
            }
            int bridges = bu + bv + bw;
            if (bridges > best_bridges || (bridges == best_bridges && (xorshift64() & 7ULL) == 0)) {
                best_bridges = bridges;
                best_i = i; best_j = j;
                best_perm = (int)(xorshift64() % 6ULL);
                if (bridges >= 2) tries += 50; /* good enough, stop early */
            }
            tries++;
        }
    }
    if (best_i < 0) {
        best_i = (int)(xorshift64() % (uint64_t)R);
        best_j = (best_i + 1 + (int)(xorshift64() % (uint64_t)(R - 1))) % R;
        best_perm = (int)(xorshift64() % 6ULL);
    }

    int i = best_i, j = best_j;
    uint16_t u1 = s->u[i], v1 = s->v[i], w1 = s->w[i];
    uint16_t u2 = s->u[j], v2 = s->v[j], w2 = s->w[j];
    int k = s->rank++;

    /* All 6 permutations of the exact F2 identity:
     * a1*b1*c1 + a2*b2*c2 = a1*(b1+b2)*c1 + a1*b2*(c1+c2) + (a1+a2)*b2*c2
     */
    switch (best_perm) {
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
    return 1;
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
        p->items[p->sz] = *s;
        p->hashes[p->sz] = h;
        p->sz++;
        return 1;
    }
    /* Reservoir replacement to keep diversity high */
    int idx = (int)(xorshift64() % (uint64_t)POOL_CAP);
    p->items[idx] = *s;
    p->hashes[idx] = h;
    return 1;
}

int main(int argc, char **argv) {
    int mode = (argc > 1) ? atoi(argv[1]) : 0; /* 0 = Strassen49 + plus hopping, 1 = Standard64 beam */
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    Scheme16 st2, std2, start;
    init_strassen222(&st2);
    init_standard(&std2, 2, 2, 2);

    if (mode == 0) {
        init_kron(&start, &st2, &st2); /* rank 49 */
    } else if (mode == 1) {
        init_standard(&start, 4, 4, 4); /* rank 64 */
    } else {
        init_kron(&start, &std2, &st2); /* rank 56 */
    }
    if (!verify_scheme(&start)) { printf("START INVALID!\n"); return 1; }
    printf("Mode=%d start_rank=%d verify=PASS\n", mode, start.rank);
    fflush(stdout);

    Pool *pools = (Pool *)calloc(MAX_RANK + 1, sizeof(Pool));
    pool_add(&pools[start.rank], &start);
    int best_rank = start.rank;
    Scheme16 best = start;
    long long total_steps = 0;

    if (mode == 0) {
        /* Basin-hopping from Strassen(49):
         * Apply 1..3 connected plus moves (49 -> 50/51/52) then walk 50,000 steps;
         * whenever rank drops to <= 49, save in pool & keep walking!
         * Once rank 48 is found, hop from 48 -> 49/50 -> walk -> 47!
         */
        for (int round = 0; round < 4000 && best_rank > 47; round++) {
            /* Pick from best_rank pool (or best_rank+1 with 30% prob) */
            int pick_r = best_rank;
            if (pools[best_rank + 1].sz > 0 && (xorshift64() % 10ULL) < 3) pick_r = best_rank + 1;
            FastState fs;
            fs.s = pools[pick_r].items[xorshift64() % (uint64_t)pools[pick_r].sz];
            rebuild_edges(&fs);
            int nplus = 1 + (int)(xorshift64() % 3ULL);
            if (fs.ne > 15 && (xorshift64() & 1ULL)) nplus = 0;
            for (int q = 0; q < nplus; q++) connected_plus_move(&fs);

            int limit_r = best_rank + 3;
            for (int st = 0; st < 80000; st++) {
                total_steps++;
                int rc = fast_flip_step(&fs);
                if (rc == 0) {
                    /* Stuck! Apply 1 connected plus move if rank <= limit_r */
                    if (fs.s.rank < limit_r) connected_plus_move(&fs);
                    else break;
                } else if (rc == 2) {
                    if (fs.s.rank <= best_rank + 1) {
                        pool_add(&pools[fs.s.rank], &fs.s);
                    }
                    if (fs.s.rank < best_rank) {
                        best_rank = fs.s.rank;
                        best = fs.s;
                        clock_gettime(CLOCK_MONOTONIC, &t1);
                        double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
                        printf("  NEW BEST rank=%d (round=%d, steps=%lld, ne=%d, time=%.3fs, verify=%s)\n",
                               best_rank, round, total_steps, fs.ne, el,
                               verify_scheme(&best) ? "PASS" : "FAIL");
                        fflush(stdout);
                        if (best_rank <= 47) break;
                    }
                }
            }
            if ((round + 1) % 200 == 0) {
                clock_gettime(CLOCK_MONOTONIC, &t1);
                double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
                printf("  [progress] round=%d best=%d pool[%d]=%d pool[%d]=%d steps=%lld (%.1fM/s) t=%.2fs\n",
                       round + 1, best_rank, best_rank, pools[best_rank].sz,
                       best_rank + 1, pools[best_rank + 1].sz,
                       total_steps, (double)total_steps / (el * 1e6), el);
                fflush(stdout);
                if (el > 25.0) break;
            }
        }
    } else {
        /* Fast beam descent from Standard(64) or 8x7(56) with 25,000-step walks */
        int cur_rank = start.rank;
        while (cur_rank > 47) {
            Pool *cp = &pools[cur_rank];
            if (cp->sz == 0) break;
            int max_w = (cur_rank <= 52) ? 3000 : 1200;
            int wlen = (cur_rank <= 52) ? 60000 : 20000;
            int target_pool = (cur_rank <= 52) ? 500 : 300;
            for (int w = 0; w < max_w && best_rank > 47; w++) {
                FastState fs;
                fs.s = cp->items[w % cp->sz];
                rebuild_edges(&fs);
                for (int st = 0; st < wlen; st++) {
                    total_steps++;
                    int rc = fast_flip_step(&fs);
                    if (rc == 0) break;
                    if (rc == 2 && fs.s.rank < cur_rank) {
                        pool_add(&pools[fs.s.rank], &fs.s);
                        if (fs.s.rank < best_rank) {
                            best_rank = fs.s.rank;
                            best = fs.s;
                        }
                        if (best_rank <= 47) break;
                    }
                }
                if (pools[cur_rank - 1].sz >= target_pool) break;
            }
            if (best_rank <= 47) break;
            int nxt = cur_rank - 1;
            while (nxt > best_rank && pools[nxt].sz == 0) nxt--;
            if (pools[nxt].sz == 0) break;
            cur_rank = nxt;
            clock_gettime(CLOCK_MONOTONIC, &t1);
            double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
            printf("  [beam] rank=%2d pool=%4d best=%2d steps=%lld (%.1fM/s) t=%.2fs\n",
                   cur_rank, pools[cur_rank].sz, best_rank, total_steps,
                   (double)total_steps / (el * 1e6), el);
            fflush(stdout);
            if (el > 25.0) break;
        }
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
    printf("DONE mode=%d best_rank=%d verify=%s steps=%lld (%.2fM/s) time=%.3fs\n",
           mode, best_rank, verify_scheme(&best) ? "PASS" : "FAIL",
           total_steps, (double)total_steps / (el * 1e6), el);

    if (best_rank <= 47 && verify_scheme(&best)) {
        FILE *fp = fopen("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/scheme_444_47.txt", "w");
        if (fp) {
            fprintf(fp, "%d\n", best.rank);
            for (int i = 0; i < best.rank; i++)
                fprintf(fp, "%u %u %u\n", best.u[i], best.v[i], best.w[i]);
            fclose(fp);
            printf("SAVED EXACT <4,4,4> RANK-%d SCHEME!\n", best.rank);
        }
    }
    free(pools);
    return 0;
}
