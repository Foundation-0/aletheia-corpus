/* SPDX-License-Identifier: Apache-2.0 */
#include "braid_hypergraph.h"

#include <cuda_runtime.h>
#include <stdint.h>
#include <stdlib.h>

#define BRAID_THREADS 256

/* Zero-spill exact uint64 GCD using binary Stein algorithm (0 hardware/sw 64-bit div!). */
__device__ __forceinline__ uint64_t dev_bgcd_u64(uint64_t u, uint64_t v) {
    if (u == 0ULL) return v ? v : 1ULL;
    if (v == 0ULL) return u;
    int shift = __ffsll((long long)(u | v)) - 1;
    u >>= (__ffsll((long long)u) - 1);
    do {
        v >>= (__ffsll((long long)v) - 1);
        if (u > v) {
            uint64_t t = u;
            u = v;
            v = t;
        }
        v -= u;
    } while (v != 0ULL);
    return u << shift;
}

/* Zero-spill exact uint64 quotient when d divides n (fast 32-bit path, tiny shift-sub fallback). */
__device__ __forceinline__ uint64_t dev_divexact_u64(uint64_t n, uint64_t d) {
    if (d <= 1ULL) return n;
    if ((n | d) <= 0xFFFFFFFFULL) {
        return (uint64_t)((uint32_t)n / (uint32_t)d);
    }
    uint64_t q = 0ULL;
    uint64_t r = 0ULL;
    for (int bit = 63; bit >= 0; --bit) {
        r = (r << 1) | ((n >> bit) & 1ULL);
        if (r >= d) {
            r -= d;
            q |= (1ULL << bit);
        }
    }
    return q;
}

__device__ __forceinline__ uint32_t dev_di_hazards_one_lock(
    uint32_t key_haz_union,
    uint32_t all_key_flags,
    uint32_t target_card_flags,
    uint32_t lspace_bit,
    uint32_t lock_flags
) {
    const uint32_t cond_mask =
        BRAID_HAZ_BIT_SIMPLEX | BRAID_HAZ_BIT_H2_KERR |
        BRAID_HAZ_BIT_DI2_QUENCH | BRAID_HAZ_BIT_DI1_LOOP;
    uint32_t out = key_haz_union & ~cond_mask;

    if ((key_haz_union & BRAID_HAZ_BIT_SIMPLEX) && (lspace_bit == BRAID_SPACE_PROBABILITY_SIMPLEX)) {
        out |= BRAID_HAZ_BIT_SIMPLEX;
    }
    if ((key_haz_union & BRAID_HAZ_BIT_H2_KERR) && (lspace_bit == BRAID_SPACE_KERR_QUADRATIC)) {
        out |= BRAID_HAZ_BIT_H2_KERR;
    }
    if (key_haz_union & BRAID_HAZ_BIT_DI2_QUENCH) {
        if ((all_key_flags & BRAID_KEY_FLAG_D3_SENSOR) ||
            (target_card_flags & BRAID_CARD_FLAG_D3_NAME) ||
            (lock_flags & BRAID_LOCK_FLAG_D3_TRIG)) {
            out |= BRAID_HAZ_BIT_DI2_QUENCH;
        }
    }
    if (key_haz_union & BRAID_HAZ_BIT_DI1_LOOP) {
        if ((all_key_flags & BRAID_KEY_FLAG_LOOP_CLAMP) ||
            (target_card_flags & BRAID_CARD_FLAG_LOOP_NAME) ||
            (lock_flags & BRAID_LOCK_FLAG_LOOP_TRIG)) {
            out |= BRAID_HAZ_BIT_DI1_LOOP;
        }
    }
    if ((all_key_flags & BRAID_KEY_FLAG_QSI) && (all_key_flags & BRAID_KEY_FLAG_D3_SENSOR)) {
        out |= BRAID_HAZ_BIT_DI2_QUENCH;
    }
    if ((all_key_flags & BRAID_KEY_FLAG_QSI) && (all_key_flags & BRAID_KEY_FLAG_LOOP_CLAMP)) {
        out |= BRAID_HAZ_BIT_DI1_LOOP;
    }
    if (target_card_flags & BRAID_CARD_FLAG_HERITAGE) {
        out |= BRAID_HAZ_BIT_ANACHRONISM;
    }
    return out;
}

/* Kernel 1: Bitmask firewall count per holder (1 thread per holder, zero spill) */
__global__ void braid_pairwise_count_kernel(
    uint32_t n_holders,
    const braid_holder_t *__restrict__ holders,
    const uint32_t *__restrict__ key_offsets,
    const braid_key_entry_t *__restrict__ key_entries,
    uint32_t *__restrict__ pair_cnt_out,
    uint32_t *__restrict__ rej_cnt_out,
    uint8_t  *__restrict__ unres_out
) {
    uint32_t h = blockIdx.x * blockDim.x + threadIdx.x;
    if (h >= n_holders) {
        return;
    }
    uint32_t tcard = holders[h].card_idx;
    uint32_t lid   = holders[h].lock_idx;
    uint32_t lbit  = holders[h].space_bit;
    uint32_t k_beg = key_offsets[lid];
    uint32_t k_end = key_offsets[lid + 1U];

    uint32_t pcnt = 0U, scnt = 0U, rcnt = 0U;
    for (uint32_t k = k_beg; k < k_end; ++k) {
        uint32_t kc = key_entries[k].card_idx;
        uint32_t cm = key_entries[k].compat_mask;
        uint32_t fm = key_entries[k].forbid_mask;
        uint32_t ok = (((fm & lbit) == 0U) && ((cm & lbit) != 0U)) ? 1U : 0U;
        if (kc == tcard) {
            scnt += ok;
        } else {
            pcnt += ok;
            rcnt += (1U - ok);
        }
    }
    pair_cnt_out[h] = pcnt;
    rej_cnt_out[h] = rcnt;
    unres_out[h] = (pcnt == 0U && scnt == 0U) ? 1U : 0U;
}

/* Kernel 2: Deterministic exact pairwise & rejection emit (streaming field loads -> <=44 regs, 0 spill) */
__global__ void braid_pairwise_emit_kernel(
    uint32_t n_holders,
    const braid_card_t *__restrict__ cards,
    const braid_holder_t *__restrict__ holders,
    const uint32_t *__restrict__ key_offsets,
    const braid_key_entry_t *__restrict__ key_entries,
    const uint32_t *__restrict__ pair_off,
    const uint32_t *__restrict__ rej_off,
    braid_pair_out_t *__restrict__ pair_out,
    braid_rej_out_t  *__restrict__ rej_out
) {
    uint32_t h = blockIdx.x * blockDim.x + threadIdx.x;
    if (h >= n_holders) {
        return;
    }
    uint32_t tcard = holders[h].card_idx;
    uint32_t lid   = holders[h].lock_idx;
    uint32_t lbit  = holders[h].space_bit;
    uint32_t k_beg = key_offsets[lid];
    uint32_t k_end = key_offsets[lid + 1U];

    uint32_t p_pos = pair_off[h];
    uint32_t r_pos = rej_off[h];

    for (uint32_t k = k_beg; k < k_end; ++k) {
        uint32_t kc_idx = key_entries[k].card_idx;
        if (kc_idx == tcard) {
            continue;
        }
        uint32_t is_forb = ((key_entries[k].forbid_mask & lbit) != 0U) ? 1U : 0U;
        uint32_t is_comp = ((!is_forb) && ((key_entries[k].compat_mask & lbit) != 0U)) ? 1U : 0U;
        if (!is_comp) {
            if (rej_out != NULL) {
                rej_out[r_pos].key_card_idx = kc_idx;
                rej_out[r_pos].key_entry_idx = k;
                rej_out[r_pos].target_card_idx = tcard;
                rej_out[r_pos].lock_idx = lid;
                rej_out[r_pos].reason = is_forb ? BRAID_REJ_FORBIDDEN : BRAID_REJ_MISMATCH;
                rej_out[r_pos]._pad = 0U;
            }
            r_pos += 1U;
        } else {
            uint32_t haz_mask = dev_di_hazards_one_lock(
                key_entries[k].haz_mask,
                key_entries[k].key_flags | cards[tcard].target_key_flags,
                cards[tcard].card_flags,
                lbit,
                holders[h].lock_flags
            );
            uint32_t pcnt = (uint32_t)__popc(cards[kc_idx].pillar_bit | cards[tcard].pillar_bit);
            uint64_t mult = (uint64_t)((cards[kc_idx].ev_mult_num20 > 20U) ? cards[kc_idx].ev_mult_num20 : 20U)
                          * (uint64_t)((pcnt >= 3U) ? 13U : ((pcnt == 2U) ? 12U : 10U));

            uint64_t ev_n = (2ULL * (uint64_t)cards[tcard].ev_num * (uint64_t)cards[kc_idx].ev_den
                           + (uint64_t)cards[kc_idx].ev_num * (uint64_t)cards[tcard].ev_den) * mult;
            uint64_t rnum = ev_n * (uint64_t)cards[tcard].cost_den * (uint64_t)cards[kc_idx].cost_den;

            uint64_t c_n = 4ULL * (uint64_t)cards[tcard].cost_num * (uint64_t)cards[kc_idx].cost_den
                         + 4ULL * (uint64_t)cards[kc_idx].cost_num * (uint64_t)cards[tcard].cost_den
                         + (uint64_t)__popc(haz_mask) * (uint64_t)cards[tcard].cost_den * (uint64_t)cards[kc_idx].cost_den;
            uint64_t rden = 100ULL * (uint64_t)cards[tcard].ev_den * (uint64_t)cards[kc_idx].ev_den * c_n;

            uint64_t g = dev_bgcd_u64(rnum, rden);
            rnum = dev_divexact_u64(rnum, g);
            rden = dev_divexact_u64(rden, g);

            int32_t pr_k = cards[kc_idx].deadline_priority;
            int32_t pr_t = cards[tcard].deadline_priority;
            pair_out[p_pos].key_card_idx = kc_idx;
            pair_out[p_pos].key_entry_idx = k;
            pair_out[p_pos].target_card_idx = tcard;
            pair_out[p_pos].lock_idx = lid;
            pair_out[p_pos].holder_idx = h;
            pair_out[p_pos].haz_mask = haz_mask;
            pair_out[p_pos].pillars_count = pcnt;
            pair_out[p_pos].deadline_priority = (pr_k > pr_t) ? pr_k : pr_t;
            pair_out[p_pos].ratio_num = rnum;
            pair_out[p_pos].ratio_den = rden;
            p_pos += 1U;
        }
    }
}

/* Kernel 3a: Ultra-lightweight 3-Way Co-Lock count + deduplication index emit (<=32 regs, 0 spill) */
__global__ void braid_triplewise_count_kernel(
    uint32_t n_cards,
    uint32_t top_k,
    const uint32_t *__restrict__ card_pair_off,
    const braid_pair_out_t *__restrict__ sorted_by_target,
    uint32_t *__restrict__ tri_cnt_out
) {
    uint32_t c = blockIdx.x * blockDim.x + threadIdx.x;
    if (c >= n_cards) {
        return;
    }
    uint32_t beg = card_pair_off[c];
    uint32_t cnt = card_pair_off[c + 1U] - beg;
    if (cnt < 2U) {
        tri_cnt_out[c] = 0U;
        return;
    }
    uint32_t lim = (top_k > 0U && cnt > top_k) ? top_k : cnt;
    uint32_t emitted = 0U;

    for (uint32_t i = 0U; i < lim; ++i) {
        uint32_t kc1 = sorted_by_target[beg + i].key_card_idx;
        uint32_t ld1 = sorted_by_target[beg + i].lock_idx;
        for (uint32_t j = i + 1U; j < lim; ++j) {
            uint32_t kc2 = sorted_by_target[beg + j].key_card_idx;
            uint32_t ld2 = sorted_by_target[beg + j].lock_idx;
            if (kc1 == kc2 || ld1 == ld2) {
                continue;
            }
            uint32_t k0 = (kc1 < kc2) ? kc1 : kc2;
            uint32_t k1 = (kc1 < kc2) ? kc2 : kc1;
            uint32_t l0 = (ld1 < ld2) ? ld1 : ld2;
            uint32_t l1 = (ld1 < ld2) ? ld2 : ld1;

            uint32_t dup = 0U;
            for (uint32_t pi = 0U; pi <= i && !dup; ++pi) {
                uint32_t pkc1 = sorted_by_target[beg + pi].key_card_idx;
                uint32_t pld1 = sorted_by_target[beg + pi].lock_idx;
                uint32_t pj_end = (pi < i) ? lim : j;
                for (uint32_t pj = pi + 1U; pj < pj_end; ++pj) {
                    uint32_t pkc2 = sorted_by_target[beg + pj].key_card_idx;
                    uint32_t pld2 = sorted_by_target[beg + pj].lock_idx;
                    if (pkc1 == pkc2 || pld1 == pld2) continue;
                    uint32_t pk0 = (pkc1 < pkc2) ? pkc1 : pkc2;
                    uint32_t pk1 = (pkc1 < pkc2) ? pkc2 : pkc1;
                    uint32_t pl0 = (pld1 < pld2) ? pld1 : pld2;
                    uint32_t pl1 = (pld1 < pld2) ? pld2 : pld1;
                    if (pk0 == k0 && pk1 == k1 && pl0 == l0 && pl1 == l1) {
                        dup = 1U;
                        break;
                    }
                }
            }
            emitted += (1U - dup);
        }
    }
    tri_cnt_out[c] = emitted;
}

/* Kernel 3b: Emit deduplicated 3-way co-lock index pairs (edge_idx_a, edge_idx_b, target_card) (<=32 regs, 0 spill) */
__global__ void braid_triplewise_index_kernel(
    uint32_t n_cards,
    uint32_t top_k,
    const uint32_t *__restrict__ card_pair_off,
    const braid_pair_out_t *__restrict__ sorted_by_target,
    const uint32_t *__restrict__ tri_off,
    uint32_t *__restrict__ out_edge_a,
    uint32_t *__restrict__ out_edge_b
) {
    uint32_t c = blockIdx.x * blockDim.x + threadIdx.x;
    if (c >= n_cards) {
        return;
    }
    uint32_t beg = card_pair_off[c];
    uint32_t cnt = card_pair_off[c + 1U] - beg;
    if (cnt < 2U) {
        return;
    }
    uint32_t lim = (top_k > 0U && cnt > top_k) ? top_k : cnt;
    uint32_t pos = tri_off[c];

    for (uint32_t i = 0U; i < lim; ++i) {
        uint32_t kc1 = sorted_by_target[beg + i].key_card_idx;
        uint32_t ld1 = sorted_by_target[beg + i].lock_idx;
        for (uint32_t j = i + 1U; j < lim; ++j) {
            uint32_t kc2 = sorted_by_target[beg + j].key_card_idx;
            uint32_t ld2 = sorted_by_target[beg + j].lock_idx;
            if (kc1 == kc2 || ld1 == ld2) {
                continue;
            }
            uint32_t k0 = (kc1 < kc2) ? kc1 : kc2;
            uint32_t k1 = (kc1 < kc2) ? kc2 : kc1;
            uint32_t l0 = (ld1 < ld2) ? ld1 : ld2;
            uint32_t l1 = (ld1 < ld2) ? ld2 : ld1;

            uint32_t dup = 0U;
            for (uint32_t pi = 0U; pi <= i && !dup; ++pi) {
                uint32_t pkc1 = sorted_by_target[beg + pi].key_card_idx;
                uint32_t pld1 = sorted_by_target[beg + pi].lock_idx;
                uint32_t pj_end = (pi < i) ? lim : j;
                for (uint32_t pj = pi + 1U; pj < pj_end; ++pj) {
                    uint32_t pkc2 = sorted_by_target[beg + pj].key_card_idx;
                    uint32_t pld2 = sorted_by_target[beg + pj].lock_idx;
                    if (pkc1 == pkc2 || pld1 == pld2) continue;
                    uint32_t pk0 = (pkc1 < pkc2) ? pkc1 : pkc2;
                    uint32_t pk1 = (pkc1 < pkc2) ? pkc2 : pkc1;
                    uint32_t pl0 = (pld1 < pld2) ? pld1 : pld2;
                    uint32_t pl1 = (pld1 < pld2) ? pld2 : pld1;
                    if (pk0 == k0 && pk1 == k1 && pl0 == l0 && pl1 == l1) {
                        dup = 1U;
                        break;
                    }
                }
            }
            if (!dup) {
                out_edge_a[pos] = beg + i;
                out_edge_b[pos] = beg + j;
                pos += 1U;
            }
        }
    }
}

/* Kernel 3c: Massively parallel 1-thread-per-triple exact DI-hazard + exact-Q Smith score kernel!
 * Decoupling deduplication from scoring gives BOTH higher GPU occupancy AND <=46 regs, 0 B spill!
 */
__global__ void braid_triplewise_score_kernel(
    uint32_t n_triples,
    const braid_card_t *__restrict__ cards,
    const braid_holder_t *__restrict__ holders,
    const braid_key_entry_t *__restrict__ key_entries,
    const braid_pair_out_t *__restrict__ sorted_by_target,
    const uint32_t *__restrict__ edge_a,
    const uint32_t *__restrict__ edge_b,
    braid_triple_out_t *__restrict__ tri_out
) {
    uint32_t t = blockIdx.x * blockDim.x + threadIdx.x;
    if (t >= n_triples) {
        return;
    }
    uint32_t ea = edge_a[t];
    uint32_t eb = edge_b[t];

    uint32_t kc1 = sorted_by_target[ea].key_card_idx;
    uint32_t kc2 = sorted_by_target[eb].key_card_idx;
    uint32_t ke1 = sorted_by_target[ea].key_entry_idx;
    uint32_t ke2 = sorted_by_target[eb].key_entry_idx;
    uint32_t tc  = sorted_by_target[ea].target_card_idx;
    uint32_t ld1 = sorted_by_target[ea].lock_idx;
    uint32_t ld2 = sorted_by_target[eb].lock_idx;
    uint32_t hd1 = sorted_by_target[ea].holder_idx;
    uint32_t hd2 = sorted_by_target[eb].holder_idx;

    uint32_t khaz = key_entries[ke1].haz_mask | key_entries[ke2].haz_mask;
    uint32_t kflags = key_entries[ke1].key_flags | key_entries[ke2].key_flags | cards[tc].target_key_flags;
    uint32_t tc_flags = cards[tc].card_flags;
    uint32_t comb_haz =
        dev_di_hazards_one_lock(khaz, kflags, tc_flags, holders[hd1].space_bit, holders[hd1].lock_flags) |
        dev_di_hazards_one_lock(khaz, kflags, tc_flags, holders[hd2].space_bit, holders[hd2].lock_flags);

    uint32_t pcnt = (uint32_t)__popc(cards[kc1].pillar_bit | cards[kc2].pillar_bit | cards[tc].pillar_bit);
    uint32_t m1 = (cards[kc1].ev_mult_num20 > 20U) ? cards[kc1].ev_mult_num20 : 20U;
    uint32_t m2 = (cards[kc2].ev_mult_num20 > 20U) ? cards[kc2].ev_mult_num20 : 20U;
    uint64_t mult = (uint64_t)((m1 > m2) ? m1 : m2)
                  * (uint64_t)((pcnt >= 3U) ? 13U : ((pcnt == 2U) ? 12U : 10U));

    uint64_t ev_n = (2ULL * (uint64_t)cards[tc].ev_num * (uint64_t)cards[kc1].ev_den * (uint64_t)cards[kc2].ev_den
                   + (uint64_t)cards[kc1].ev_num * (uint64_t)cards[tc].ev_den * (uint64_t)cards[kc2].ev_den
                   + (uint64_t)cards[kc2].ev_num * (uint64_t)cards[tc].ev_den * (uint64_t)cards[kc1].ev_den) * mult;
    uint64_t rnum = ev_n * (uint64_t)cards[tc].cost_den * (uint64_t)cards[kc1].cost_den * (uint64_t)cards[kc2].cost_den;

    uint64_t c_n = 4ULL * (uint64_t)cards[tc].cost_num * (uint64_t)cards[kc1].cost_den * (uint64_t)cards[kc2].cost_den
                 + 4ULL * (uint64_t)cards[kc1].cost_num * (uint64_t)cards[tc].cost_den * (uint64_t)cards[kc2].cost_den
                 + 4ULL * (uint64_t)cards[kc2].cost_num * (uint64_t)cards[tc].cost_den * (uint64_t)cards[kc1].cost_den
                 + (uint64_t)__popc(comb_haz) * (uint64_t)cards[tc].cost_den * (uint64_t)cards[kc1].cost_den * (uint64_t)cards[kc2].cost_den;
    uint64_t rden = 100ULL * (uint64_t)cards[tc].ev_den * (uint64_t)cards[kc1].ev_den * (uint64_t)cards[kc2].ev_den * c_n;

    uint64_t g = dev_bgcd_u64(rnum, rden);
    rnum = dev_divexact_u64(rnum, g);
    rden = dev_divexact_u64(rden, g);

    int32_t prio = cards[tc].deadline_priority;
    if (cards[kc1].deadline_priority > prio) prio = cards[kc1].deadline_priority;
    if (cards[kc2].deadline_priority > prio) prio = cards[kc2].deadline_priority;

    tri_out[t].key_card_a = kc1;
    tri_out[t].key_card_b = kc2;
    tri_out[t].key_entry_a = ke1;
    tri_out[t].key_entry_b = ke2;
    tri_out[t].target_card_idx = tc;
    tri_out[t].lock_a = (ld1 < ld2) ? ld1 : ld2;
    tri_out[t].lock_b = (ld1 < ld2) ? ld2 : ld1;
    tri_out[t].haz_mask = comb_haz;
    tri_out[t].pillars_count = pcnt;
    tri_out[t].deadline_priority = prio;
    tri_out[t].ratio_num = rnum;
    tri_out[t].ratio_den = rden;
}

static int cmp_pair_host_cu(const void *pa, const void *pb) {
    const braid_pair_out_t *a = (const braid_pair_out_t *)pa;
    const braid_pair_out_t *b = (const braid_pair_out_t *)pb;
    __uint128_t lhs = (__uint128_t)a->ratio_num * (__uint128_t)b->ratio_den;
    __uint128_t rhs = (__uint128_t)b->ratio_num * (__uint128_t)a->ratio_den;
    if (lhs != rhs) return (lhs > rhs) ? -1 : 1;
    if (a->key_card_idx != b->key_card_idx) return (a->key_card_idx < b->key_card_idx) ? -1 : 1;
    if (a->lock_idx != b->lock_idx) return (a->lock_idx < b->lock_idx) ? -1 : 1;
    if (a->key_entry_idx != b->key_entry_idx) return (a->key_entry_idx < b->key_entry_idx) ? -1 : 1;
    return 0;
}

extern "C" int braid_cuda_available(void) {
    int count = 0;
    if (cudaGetDeviceCount(&count) != cudaSuccess || count <= 0) {
        return 0;
    }
    return 1;
}

extern "C" int braid_match_cuda(
    const braid_graph_csr_t *g,
    uint32_t top_k_per_target,
    braid_pair_out_t *pair_out,
    size_t pair_cap,
    braid_rej_out_t *rej_out,
    size_t rej_cap,
    uint32_t *unresolved_holder_out,
    size_t unresolved_cap,
    braid_triple_out_t *triple_out,
    size_t triple_cap,
    braid_counts_t *counts_out,
    double *kernel_ms_out,
    double *e2e_ms_out
) {
    if (counts_out == NULL) {
        return BRAID_ERR_NULL_PTR;
    }
    int vrc = braid_validate_graph(g);
    if (vrc != BRAID_OK) {
        return vrc;
    }
    if (!braid_cuda_available()) {
        return BRAID_ERR_CUDA_UNAVAIL;
    }

    int status = BRAID_OK;
    int cap_err = 0;
    double total_k_ms = 0.0;
    float fms = 0.0f;

    braid_card_t *d_cards = NULL;
    braid_holder_t *d_holders = NULL;
    uint32_t *d_key_offsets = NULL;
    braid_key_entry_t *d_key_entries = NULL;
    uint32_t *d_pair_cnt = NULL;
    uint32_t *d_rej_cnt = NULL;
    uint8_t *d_unres = NULL;
    uint32_t *d_pair_off = NULL;
    uint32_t *d_rej_off = NULL;
    braid_pair_out_t *d_pairs = NULL;
    braid_rej_out_t *d_rejs = NULL;
    uint32_t *d_card_pair_off = NULL;
    braid_pair_out_t *d_sorted_by_target = NULL;
    uint32_t *d_tri_cnt = NULL;
    uint32_t *d_tri_off = NULL;
    uint32_t *d_edge_a = NULL;
    uint32_t *d_edge_b = NULL;
    braid_triple_out_t *d_tri_out = NULL;

    uint32_t *h_pair_cnt = NULL;
    uint32_t *h_rej_cnt = NULL;
    uint8_t *h_unres = NULL;
    uint32_t *h_pair_off = NULL;
    uint32_t *h_rej_off = NULL;
    braid_pair_out_t *h_pairs = NULL;
    uint32_t *h_card_in_cnt = NULL;
    uint32_t *h_card_off = NULL;
    uint32_t *h_card_cur = NULL;
    braid_pair_out_t *h_by_target = NULL;
    uint32_t *h_tri_cnt = NULL;
    uint32_t *h_tri_off = NULL;
    braid_triple_out_t *h_tris = NULL;

    cudaEvent_t ev_e2e_0 = NULL, ev_e2e_1 = NULL;
    cudaEvent_t ev_k0 = NULL, ev_k1 = NULL;

    uint32_t nh = g->n_holders ? g->n_holders : 1U;
    uint32_t nk = g->n_key_entries ? g->n_key_entries : 1U;
    uint32_t nc = g->n_cards;
    int grid_h = (int)((nh + BRAID_THREADS - 1U) / BRAID_THREADS);
    int grid_c = (int)((nc + BRAID_THREADS - 1U) / BRAID_THREADS);
    uint32_t tot_pairs = 0U, tot_rejs = 0U, tot_unres = 0U, tot_triples = 0U;
    uint64_t final_hash = 14695981039346656037ULL;

    h_pair_cnt = (uint32_t *)malloc(nh * sizeof(uint32_t));
    h_rej_cnt = (uint32_t *)malloc(nh * sizeof(uint32_t));
    h_unres = (uint8_t *)malloc(nh * sizeof(uint8_t));
    h_pair_off = (uint32_t *)malloc((nh + 1U) * sizeof(uint32_t));
    h_rej_off = (uint32_t *)malloc((nh + 1U) * sizeof(uint32_t));
    h_card_in_cnt = (uint32_t *)calloc(nc, sizeof(uint32_t));
    h_card_off = (uint32_t *)malloc((nc + 1U) * sizeof(uint32_t));
    h_card_cur = (uint32_t *)malloc(nc * sizeof(uint32_t));
    h_tri_cnt = (uint32_t *)malloc(nc * sizeof(uint32_t));
    h_tri_off = (uint32_t *)malloc((nc + 1U) * sizeof(uint32_t));

    if (!h_pair_cnt || !h_rej_cnt || !h_unres || !h_pair_off || !h_rej_off ||
        !h_card_in_cnt || !h_card_off || !h_card_cur || !h_tri_cnt || !h_tri_off) {
        status = BRAID_ERR_OVERFLOW;
        goto cleanup;
    }

    if (cudaEventCreate(&ev_e2e_0) != cudaSuccess ||
        cudaEventCreate(&ev_e2e_1) != cudaSuccess ||
        cudaEventCreate(&ev_k0) != cudaSuccess ||
        cudaEventCreate(&ev_k1) != cudaSuccess ||
        cudaMalloc((void **)&d_cards, nc * sizeof(braid_card_t)) != cudaSuccess ||
        cudaMalloc((void **)&d_holders, nh * sizeof(braid_holder_t)) != cudaSuccess ||
        cudaMalloc((void **)&d_key_offsets, (g->n_locks + 1U) * sizeof(uint32_t)) != cudaSuccess ||
        cudaMalloc((void **)&d_key_entries, nk * sizeof(braid_key_entry_t)) != cudaSuccess ||
        cudaMalloc((void **)&d_pair_cnt, nh * sizeof(uint32_t)) != cudaSuccess ||
        cudaMalloc((void **)&d_rej_cnt, nh * sizeof(uint32_t)) != cudaSuccess ||
        cudaMalloc((void **)&d_unres, nh * sizeof(uint8_t)) != cudaSuccess ||
        cudaMalloc((void **)&d_pair_off, nh * sizeof(uint32_t)) != cudaSuccess ||
        cudaMalloc((void **)&d_rej_off, nh * sizeof(uint32_t)) != cudaSuccess ||
        cudaMalloc((void **)&d_card_pair_off, (nc + 1U) * sizeof(uint32_t)) != cudaSuccess ||
        cudaMalloc((void **)&d_tri_cnt, nc * sizeof(uint32_t)) != cudaSuccess ||
        cudaMalloc((void **)&d_tri_off, nc * sizeof(uint32_t)) != cudaSuccess) {
        status = BRAID_ERR_CUDA_RUNTIME;
        goto cleanup;
    }

    cudaEventRecord(ev_e2e_0);
    if (cudaMemcpy(d_cards, g->cards, nc * sizeof(braid_card_t), cudaMemcpyHostToDevice) != cudaSuccess ||
        (g->n_holders > 0U && cudaMemcpy(d_holders, g->holders, g->n_holders * sizeof(braid_holder_t), cudaMemcpyHostToDevice) != cudaSuccess) ||
        cudaMemcpy(d_key_offsets, g->key_offsets, (g->n_locks + 1U) * sizeof(uint32_t), cudaMemcpyHostToDevice) != cudaSuccess ||
        (g->n_key_entries > 0U && cudaMemcpy(d_key_entries, g->key_entries, g->n_key_entries * sizeof(braid_key_entry_t), cudaMemcpyHostToDevice) != cudaSuccess)) {
        status = BRAID_ERR_CUDA_RUNTIME;
        goto cleanup;
    }

    cudaEventRecord(ev_k0);
    if (g->n_holders > 0U) {
        braid_pairwise_count_kernel<<<grid_h, BRAID_THREADS>>>(
            g->n_holders, d_holders, d_key_offsets, d_key_entries, d_pair_cnt, d_rej_cnt, d_unres
        );
    }
    cudaEventRecord(ev_k1);
    cudaEventSynchronize(ev_k1);
    cudaEventElapsedTime(&fms, ev_k0, ev_k1);
    total_k_ms += (double)fms;

    if (g->n_holders > 0U) {
        if (cudaMemcpy(h_pair_cnt, d_pair_cnt, g->n_holders * sizeof(uint32_t), cudaMemcpyDeviceToHost) != cudaSuccess ||
            cudaMemcpy(h_rej_cnt, d_rej_cnt, g->n_holders * sizeof(uint32_t), cudaMemcpyDeviceToHost) != cudaSuccess ||
            cudaMemcpy(h_unres, d_unres, g->n_holders * sizeof(uint8_t), cudaMemcpyDeviceToHost) != cudaSuccess) {
            status = BRAID_ERR_CUDA_RUNTIME;
            goto cleanup;
        }
    }

    for (uint32_t h = 0U; h < g->n_holders; ++h) {
        h_pair_off[h] = tot_pairs;
        h_rej_off[h] = tot_rejs;
        tot_pairs += h_pair_cnt[h];
        tot_rejs += h_rej_cnt[h];
        h_card_in_cnt[g->holders[h].card_idx] += h_pair_cnt[h];
        if (h_unres[h]) {
            if (unresolved_holder_out != NULL && tot_unres < unresolved_cap) {
                unresolved_holder_out[tot_unres] = h;
            }
            tot_unres += 1U;
        }
    }
    h_pair_off[g->n_holders] = tot_pairs;
    h_rej_off[g->n_holders] = tot_rejs;

    if ((pair_out != NULL && tot_pairs > pair_cap) ||
        (rej_out != NULL && tot_rejs > rej_cap) ||
        (unresolved_holder_out != NULL && tot_unres > unresolved_cap)) {
        cap_err = 1;
    }

    h_pairs = (braid_pair_out_t *)malloc((tot_pairs ? tot_pairs : 1U) * sizeof(braid_pair_out_t));
    h_by_target = (braid_pair_out_t *)malloc((tot_pairs ? tot_pairs : 1U) * sizeof(braid_pair_out_t));
    if (!h_pairs || !h_by_target) {
        status = BRAID_ERR_OVERFLOW;
        goto cleanup;
    }

    if (cudaMalloc((void **)&d_pairs, (tot_pairs ? tot_pairs : 1U) * sizeof(braid_pair_out_t)) != cudaSuccess ||
        cudaMalloc((void **)&d_rejs, (tot_rejs ? tot_rejs : 1U) * sizeof(braid_rej_out_t)) != cudaSuccess ||
        cudaMalloc((void **)&d_sorted_by_target, (tot_pairs ? tot_pairs : 1U) * sizeof(braid_pair_out_t)) != cudaSuccess) {
        status = BRAID_ERR_CUDA_RUNTIME;
        goto cleanup;
    }

    if (g->n_holders > 0U) {
        if (cudaMemcpy(d_pair_off, h_pair_off, g->n_holders * sizeof(uint32_t), cudaMemcpyHostToDevice) != cudaSuccess ||
            cudaMemcpy(d_rej_off, h_rej_off, g->n_holders * sizeof(uint32_t), cudaMemcpyHostToDevice) != cudaSuccess) {
            status = BRAID_ERR_CUDA_RUNTIME;
            goto cleanup;
        }
    }

    cudaEventRecord(ev_k0);
    if (g->n_holders > 0U) {
        braid_pairwise_emit_kernel<<<grid_h, BRAID_THREADS>>>(
            g->n_holders, d_cards, d_holders, d_key_offsets, d_key_entries,
            d_pair_off, d_rej_off, d_pairs, (tot_rejs > 0U) ? d_rejs : NULL
        );
    }
    cudaEventRecord(ev_k1);
    cudaEventSynchronize(ev_k1);
    cudaEventElapsedTime(&fms, ev_k0, ev_k1);
    total_k_ms += (double)fms;

    if (tot_pairs > 0U && cudaMemcpy(h_pairs, d_pairs, tot_pairs * sizeof(braid_pair_out_t), cudaMemcpyDeviceToHost) != cudaSuccess) {
        status = BRAID_ERR_CUDA_RUNTIME;
        goto cleanup;
    }
    if (pair_out != NULL && tot_pairs > 0U) {
        size_t ncopy = (tot_pairs < pair_cap) ? tot_pairs : pair_cap;
        for (size_t i = 0U; i < ncopy; ++i) pair_out[i] = h_pairs[i];
    }
    if (rej_out != NULL && tot_rejs > 0U) {
        size_t ncopy = (tot_rejs < rej_cap) ? tot_rejs : rej_cap;
        if (cudaMemcpy(rej_out, d_rejs, ncopy * sizeof(braid_rej_out_t), cudaMemcpyDeviceToHost) != cudaSuccess) {
            status = BRAID_ERR_CUDA_RUNTIME;
            goto cleanup;
        }
    }

    {
        uint32_t running = 0U;
        for (uint32_t c = 0U; c < nc; ++c) {
            h_card_off[c] = running;
            h_card_cur[c] = running;
            running += h_card_in_cnt[c];
        }
        h_card_off[nc] = running;
        for (uint32_t p = 0U; p < tot_pairs; ++p) {
            uint32_t tc = h_pairs[p].target_card_idx;
            h_by_target[h_card_cur[tc]++] = h_pairs[p];
        }
        for (uint32_t c = 0U; c < nc; ++c) {
            uint32_t cnt = h_card_off[c + 1U] - h_card_off[c];
            if (cnt >= 2U) {
                qsort(h_by_target + h_card_off[c], cnt, sizeof(braid_pair_out_t), cmp_pair_host_cu);
            }
        }
    }

    if (cudaMemcpy(d_card_pair_off, h_card_off, (nc + 1U) * sizeof(uint32_t), cudaMemcpyHostToDevice) != cudaSuccess ||
        (tot_pairs > 0U && cudaMemcpy(d_sorted_by_target, h_by_target, tot_pairs * sizeof(braid_pair_out_t), cudaMemcpyHostToDevice) != cudaSuccess)) {
        status = BRAID_ERR_CUDA_RUNTIME;
        goto cleanup;
    }

    cudaEventRecord(ev_k0);
    braid_triplewise_count_kernel<<<grid_c, BRAID_THREADS>>>(
        nc, top_k_per_target, d_card_pair_off, d_sorted_by_target, d_tri_cnt
    );
    cudaEventRecord(ev_k1);
    cudaEventSynchronize(ev_k1);
    cudaEventElapsedTime(&fms, ev_k0, ev_k1);
    total_k_ms += (double)fms;

    if (cudaMemcpy(h_tri_cnt, d_tri_cnt, nc * sizeof(uint32_t), cudaMemcpyDeviceToHost) != cudaSuccess) {
        status = BRAID_ERR_CUDA_RUNTIME;
        goto cleanup;
    }

    for (uint32_t c = 0U; c < nc; ++c) {
        h_tri_off[c] = tot_triples;
        tot_triples += h_tri_cnt[c];
    }
    h_tri_off[nc] = tot_triples;

    if (triple_out != NULL && tot_triples > triple_cap) {
        cap_err = 1;
    }

    if (tot_triples > 0U) {
        int grid_t = (int)((tot_triples + BRAID_THREADS - 1U) / BRAID_THREADS);
        h_tris = (braid_triple_out_t *)malloc(tot_triples * sizeof(braid_triple_out_t));
        if (!h_tris) {
            status = BRAID_ERR_OVERFLOW;
            goto cleanup;
        }
        if (cudaMalloc((void **)&d_edge_a, tot_triples * sizeof(uint32_t)) != cudaSuccess ||
            cudaMalloc((void **)&d_edge_b, tot_triples * sizeof(uint32_t)) != cudaSuccess ||
            cudaMalloc((void **)&d_tri_out, tot_triples * sizeof(braid_triple_out_t)) != cudaSuccess ||
            cudaMemcpy(d_tri_off, h_tri_off, nc * sizeof(uint32_t), cudaMemcpyHostToDevice) != cudaSuccess) {
            status = BRAID_ERR_CUDA_RUNTIME;
            goto cleanup;
        }
        cudaEventRecord(ev_k0);
        braid_triplewise_index_kernel<<<grid_c, BRAID_THREADS>>>(
            nc, top_k_per_target, d_card_pair_off, d_sorted_by_target, d_tri_off, d_edge_a, d_edge_b
        );
        braid_triplewise_score_kernel<<<grid_t, BRAID_THREADS>>>(
            tot_triples, d_cards, d_holders, d_key_entries, d_sorted_by_target, d_edge_a, d_edge_b, d_tri_out
        );
        cudaEventRecord(ev_k1);
        cudaEventSynchronize(ev_k1);
        cudaEventElapsedTime(&fms, ev_k0, ev_k1);
        total_k_ms += (double)fms;

        if (cudaMemcpy(h_tris, d_tri_out, tot_triples * sizeof(braid_triple_out_t), cudaMemcpyDeviceToHost) != cudaSuccess) {
            status = BRAID_ERR_CUDA_RUNTIME;
            goto cleanup;
        }
        if (triple_out != NULL && !cap_err) {
            for (uint32_t t = 0U; t < tot_triples; ++t) triple_out[t] = h_tris[t];
        }
    }

    cudaEventRecord(ev_e2e_1);
    cudaEventSynchronize(ev_e2e_1);
    if (e2e_ms_out != NULL) {
        float ems = 0.0f;
        cudaEventElapsedTime(&ems, ev_e2e_0, ev_e2e_1);
        *e2e_ms_out = (double)ems;
    }
    if (kernel_ms_out != NULL) {
        *kernel_ms_out = total_k_ms;
    }

    final_hash = (final_hash ^ (uint64_t)tot_pairs) * 1099511628211ULL;
    final_hash = (final_hash ^ (uint64_t)tot_rejs) * 1099511628211ULL;
    final_hash = (final_hash ^ (uint64_t)tot_unres) * 1099511628211ULL;
    final_hash = (final_hash ^ (uint64_t)tot_triples) * 1099511628211ULL;
    for (uint32_t c = 0U; c < nc; ++c) {
        if (h_tri_cnt[c] > 0U) {
            uint64_t chash = 14695981039346656037ULL;
            uint32_t tb = h_tri_off[c];
            uint32_t te = h_tri_off[c + 1U];
            for (uint32_t t = tb; t < te; ++t) {
                uint32_t k0 = (h_tris[t].key_card_a < h_tris[t].key_card_b) ? h_tris[t].key_card_a : h_tris[t].key_card_b;
                uint32_t k1 = (h_tris[t].key_card_a < h_tris[t].key_card_b) ? h_tris[t].key_card_b : h_tris[t].key_card_a;
                chash = (chash ^ (((uint64_t)k0 << 32) | k1)) * 1099511628211ULL;
                chash = (chash ^ (((uint64_t)h_tris[t].lock_a << 32) | h_tris[t].lock_b)) * 1099511628211ULL;
                chash = (chash ^ (((uint64_t)c << 32) | h_tris[t].haz_mask)) * 1099511628211ULL;
                chash = (chash ^ h_tris[t].ratio_num) * 1099511628211ULL;
                chash = (chash ^ h_tris[t].ratio_den) * 1099511628211ULL;
            }
            final_hash = (final_hash ^ chash) * 1099511628211ULL;
        }
    }

    counts_out->pairwise_count = (uint64_t)tot_pairs;
    counts_out->rejection_count = (uint64_t)tot_rejs;
    counts_out->unresolved_count = (uint64_t)tot_unres;
    counts_out->triplewise_count = (uint64_t)tot_triples;
    counts_out->checksum_fnv1a = final_hash;

cleanup:
    if (ev_k1) cudaEventDestroy(ev_k1);
    if (ev_k0) cudaEventDestroy(ev_k0);
    if (ev_e2e_1) cudaEventDestroy(ev_e2e_1);
    if (ev_e2e_0) cudaEventDestroy(ev_e2e_0);
    if (d_tri_out) cudaFree(d_tri_out);
    if (d_edge_b) cudaFree(d_edge_b);
    if (d_edge_a) cudaFree(d_edge_a);
    if (d_tri_off) cudaFree(d_tri_off);
    if (d_tri_cnt) cudaFree(d_tri_cnt);
    if (d_sorted_by_target) cudaFree(d_sorted_by_target);
    if (d_card_pair_off) cudaFree(d_card_pair_off);
    if (d_rejs) cudaFree(d_rejs);
    if (d_pairs) cudaFree(d_pairs);
    if (d_rej_off) cudaFree(d_rej_off);
    if (d_pair_off) cudaFree(d_pair_off);
    if (d_unres) cudaFree(d_unres);
    if (d_rej_cnt) cudaFree(d_rej_cnt);
    if (d_pair_cnt) cudaFree(d_pair_cnt);
    if (d_key_entries) cudaFree(d_key_entries);
    if (d_key_offsets) cudaFree(d_key_offsets);
    if (d_holders) cudaFree(d_holders);
    if (d_cards) cudaFree(d_cards);

    free(h_tris);
    free(h_tri_off);
    free(h_tri_cnt);
    free(h_by_target);
    free(h_card_cur);
    free(h_card_off);
    free(h_card_in_cnt);
    free(h_pairs);
    free(h_rej_off);
    free(h_pair_off);
    free(h_unres);
    free(h_rej_cnt);
    free(h_pair_cnt);

    if (status != BRAID_OK) return status;
    return cap_err ? BRAID_ERR_CAPACITY : BRAID_OK;
}
