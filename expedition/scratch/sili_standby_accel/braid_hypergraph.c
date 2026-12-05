/* SPDX-License-Identifier: Apache-2.0 */
#include "braid_hypergraph.h"

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#if defined(__AVX2__)
#include <immintrin.h>
#endif

static uint64_t u64_gcd(uint64_t a, uint64_t b) {
    while (b != 0ULL) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a == 0ULL ? 1ULL : a;
}

static uint32_t u32_popcount(uint32_t x) {
    return (uint32_t)__builtin_popcount(x);
}

static uint32_t is_single_bit_u32(uint32_t x) {
    return (x != 0U) && ((x & (x - 1U)) == 0U);
}

int braid_validate_graph(const braid_graph_csr_t *g) {
    if (g == NULL) {
        return BRAID_ERR_NULL_PTR;
    }
    if (g->n_cards == 0U || g->n_locks == 0U) {
        return BRAID_ERR_BAD_DIM;
    }
    if (g->cards == NULL || g->holder_offsets == NULL || g->key_offsets == NULL) {
        return BRAID_ERR_NULL_PTR;
    }
    if (g->n_holders > 0U && g->holders == NULL) {
        return BRAID_ERR_NULL_PTR;
    }
    if (g->n_key_entries > 0U && g->key_entries == NULL) {
        return BRAID_ERR_NULL_PTR;
    }
    if (g->holder_offsets[0] != 0U || g->holder_offsets[g->n_locks] != g->n_holders) {
        return BRAID_ERR_BAD_DIM;
    }
    if (g->key_offsets[0] != 0U || g->key_offsets[g->n_locks] != g->n_key_entries) {
        return BRAID_ERR_BAD_DIM;
    }
    for (uint32_t l = 0U; l < g->n_locks; ++l) {
        if (g->holder_offsets[l] > g->holder_offsets[l + 1U] ||
            g->key_offsets[l] > g->key_offsets[l + 1U]) {
            return BRAID_ERR_BAD_DIM;
        }
    }
    for (uint32_t c = 0U; c < g->n_cards; ++c) {
        const braid_card_t *card = &g->cards[c];
        if (card->ev_num <= 0 || card->ev_den <= 0 || card->cost_num <= 0 || card->cost_den <= 0) {
            return BRAID_ERR_BAD_RATIONAL;
        }
        if (card->ev_mult_num20 < 20U || card->ev_mult_num20 > 24U) {
            return BRAID_ERR_BAD_RATIONAL;
        }
        if (!is_single_bit_u32(card->pillar_bit)) {
            return BRAID_ERR_BAD_SPACE;
        }
    }
    for (uint32_t h = 0U; h < g->n_holders; ++h) {
        const braid_holder_t *hd = &g->holders[h];
        if (hd->card_idx >= g->n_cards || hd->lock_idx >= g->n_locks) {
            return BRAID_ERR_BAD_DIM;
        }
        if (!is_single_bit_u32(hd->space_bit) || (hd->space_bit & ~BRAID_SPACE_VALID_MASK) != 0U) {
            return BRAID_ERR_BAD_SPACE;
        }
    }
    for (uint32_t k = 0U; k < g->n_key_entries; ++k) {
        const braid_key_entry_t *ke = &g->key_entries[k];
        if (ke->card_idx >= g->n_cards) {
            return BRAID_ERR_BAD_DIM;
        }
        if (((ke->compat_mask | ke->forbid_mask) & ~BRAID_SPACE_VALID_MASK) != 0U) {
            return BRAID_ERR_BAD_SPACE;
        }
    }
    return BRAID_OK;
}

static uint32_t compute_di_hazards_one_lock(
    uint32_t key_haz_union,
    uint32_t all_key_flags,
    const braid_card_t *tcard,
    uint32_t lspace_bit,
    uint32_t lock_flags
) {
    /* Strip conditional bits first, then re-enable strictly when condition holds */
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
            (tcard->card_flags & BRAID_CARD_FLAG_D3_NAME) ||
            (lock_flags & BRAID_LOCK_FLAG_D3_TRIG)) {
            out |= BRAID_HAZ_BIT_DI2_QUENCH;
        }
    }
    if (key_haz_union & BRAID_HAZ_BIT_DI1_LOOP) {
        if ((all_key_flags & BRAID_KEY_FLAG_LOOP_CLAMP) ||
            (tcard->card_flags & BRAID_CARD_FLAG_LOOP_NAME) ||
            (lock_flags & BRAID_LOCK_FLAG_LOOP_TRIG)) {
            out |= BRAID_HAZ_BIT_DI1_LOOP;
        }
    }
    /* Cross-key DI triggers */
    if ((all_key_flags & BRAID_KEY_FLAG_QSI) && (all_key_flags & BRAID_KEY_FLAG_D3_SENSOR)) {
        out |= BRAID_HAZ_BIT_DI2_QUENCH;
    }
    if ((all_key_flags & BRAID_KEY_FLAG_QSI) && (all_key_flags & BRAID_KEY_FLAG_LOOP_CLAMP)) {
        out |= BRAID_HAZ_BIT_DI1_LOOP;
    }
    /* Heritage OWN_TERMS_FIRST check */
    if (tcard->card_flags & BRAID_CARD_FLAG_HERITAGE) {
        out |= BRAID_HAZ_BIT_ANACHRONISM;
    }
    return out;
}

static void compute_smith_ratio_pair(
    const braid_card_t *kc,
    const braid_card_t *tc,
    uint32_t haz_cnt,
    uint32_t *pillars_cnt_out,
    uint64_t *num_out,
    uint64_t *den_out
) {
    uint32_t pmask = kc->pillar_bit | tc->pillar_bit;
    uint32_t pcnt = u32_popcount(pmask);
    *pillars_cnt_out = pcnt;
    uint64_t p_mult10 = (pcnt >= 3U) ? 13ULL : ((pcnt == 2U) ? 12ULL : 10ULL);
    uint64_t ev_mult20 = (kc->ev_mult_num20 > 20U) ? (uint64_t)kc->ev_mult_num20 : 20ULL;

    /* Exact __uint128_t rational arithmetic, zero floats! */
    __uint128_t ev_n =
        (__uint128_t)(uint64_t)tc->ev_num * 2U * (__uint128_t)(uint64_t)kc->ev_den +
        (__uint128_t)(uint64_t)kc->ev_num * (__uint128_t)(uint64_t)tc->ev_den;
    __uint128_t ev_d = 2U * (__uint128_t)(uint64_t)tc->ev_den * (__uint128_t)(uint64_t)kc->ev_den;
    ev_n = ev_n * ev_mult20 * p_mult10;
    ev_d = ev_d * 200U;

    __uint128_t c_n =
        4U * (__uint128_t)(uint64_t)tc->cost_num * (__uint128_t)(uint64_t)kc->cost_den +
        4U * (__uint128_t)(uint64_t)kc->cost_num * (__uint128_t)(uint64_t)tc->cost_den +
        (__uint128_t)haz_cnt * (__uint128_t)(uint64_t)tc->cost_den * (__uint128_t)(uint64_t)kc->cost_den;
    __uint128_t c_d = 4U * (__uint128_t)(uint64_t)tc->cost_den * (__uint128_t)(uint64_t)kc->cost_den;

    __uint128_t r_n = ev_n * c_d;
    __uint128_t r_d = ev_d * c_n;
    /* Reduce via exact 64-bit / 128-bit gcd */
    __uint128_t a = r_n, b = r_d;
    while (b != 0) {
        __uint128_t t = a % b;
        a = b;
        b = t;
    }
    if (a == 0) a = 1;
    *num_out = (uint64_t)(r_n / a);
    *den_out = (uint64_t)(r_d / a);
}

static void compute_smith_ratio_triple(
    const braid_card_t *kc1,
    const braid_card_t *kc2,
    const braid_card_t *tc,
    uint32_t haz_cnt,
    uint32_t *pillars_cnt_out,
    uint64_t *num_out,
    uint64_t *den_out
) {
    uint32_t pmask = kc1->pillar_bit | kc2->pillar_bit | tc->pillar_bit;
    uint32_t pcnt = u32_popcount(pmask);
    *pillars_cnt_out = pcnt;
    uint64_t p_mult10 = (pcnt >= 3U) ? 13ULL : ((pcnt == 2U) ? 12ULL : 10ULL);
    uint64_t m1 = (kc1->ev_mult_num20 > 20U) ? (uint64_t)kc1->ev_mult_num20 : 20ULL;
    uint64_t m2 = (kc2->ev_mult_num20 > 20U) ? (uint64_t)kc2->ev_mult_num20 : 20ULL;
    uint64_t ev_mult20 = (m1 > m2) ? m1 : m2;

    __uint128_t d1 = (__uint128_t)(uint64_t)kc1->ev_den;
    __uint128_t d2 = (__uint128_t)(uint64_t)kc2->ev_den;
    __uint128_t dt = (__uint128_t)(uint64_t)tc->ev_den;

    __uint128_t ev_n =
        2U * (__uint128_t)(uint64_t)tc->ev_num * d1 * d2 +
        (__uint128_t)(uint64_t)kc1->ev_num * dt * d2 +
        (__uint128_t)(uint64_t)kc2->ev_num * dt * d1;
    __uint128_t ev_d = 2U * dt * d1 * d2;
    ev_n = ev_n * ev_mult20 * p_mult10;
    ev_d = ev_d * 200U;

    __uint128_t cd1 = (__uint128_t)(uint64_t)kc1->cost_den;
    __uint128_t cd2 = (__uint128_t)(uint64_t)kc2->cost_den;
    __uint128_t cdt = (__uint128_t)(uint64_t)tc->cost_den;
    __uint128_t c_n =
        4U * (__uint128_t)(uint64_t)tc->cost_num * cd1 * cd2 +
        4U * (__uint128_t)(uint64_t)kc1->cost_num * cdt * cd2 +
        4U * (__uint128_t)(uint64_t)kc2->cost_num * cdt * cd1 +
        (__uint128_t)haz_cnt * cdt * cd1 * cd2;
    __uint128_t c_d = 4U * cdt * cd1 * cd2;

    __uint128_t r_n = ev_n * c_d;
    __uint128_t r_d = ev_d * c_n;
    __uint128_t a = r_n, b = r_d;
    while (b != 0) {
        __uint128_t t = a % b;
        a = b;
        b = t;
    }
    if (a == 0) a = 1;
    *num_out = (uint64_t)(r_n / a);
    *den_out = (uint64_t)(r_d / a);
}

static int cmp_pair_for_target_top(const void *pa, const void *pb) {
    const braid_pair_out_t *a = (const braid_pair_out_t *)pa;
    const braid_pair_out_t *b = (const braid_pair_out_t *)pb;
    /* Descending exact rational ratio: a.num/a.den > b.num/b.den <=> a.num*b.den > b.num*a.den */
    __uint128_t lhs = (__uint128_t)a->ratio_num * (__uint128_t)b->ratio_den;
    __uint128_t rhs = (__uint128_t)b->ratio_num * (__uint128_t)a->ratio_den;
    if (lhs != rhs) {
        return (lhs > rhs) ? -1 : 1;
    }
    if (a->key_card_idx != b->key_card_idx) {
        return (a->key_card_idx < b->key_card_idx) ? -1 : 1;
    }
    if (a->lock_idx != b->lock_idx) {
        return (a->lock_idx < b->lock_idx) ? -1 : 1;
    }
    if (a->key_entry_idx != b->key_entry_idx) {
        return (a->key_entry_idx < b->key_entry_idx) ? -1 : 1;
    }
    return 0;
}

typedef struct triple_sig_t {
    uint32_t k0;
    uint32_t k1;
    uint32_t l0;
    uint32_t l1;
} triple_sig_t;

static uint64_t fnv1a_mix_u64(uint64_t h, uint64_t v) {
    h ^= v;
    h *= 1099511628211ULL;
    return h;
}

int braid_match_cpu(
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
    braid_counts_t *counts_out
) {
    if (counts_out == NULL) {
        return BRAID_ERR_NULL_PTR;
    }
    int vrc = braid_validate_graph(g);
    if (vrc != BRAID_OK) {
        return vrc;
    }

    uint32_t *holder_pair_cnt = (uint32_t *)calloc(g->n_holders ? g->n_holders : 1U, sizeof(uint32_t));
    uint32_t *holder_rej_cnt  = (uint32_t *)calloc(g->n_holders ? g->n_holders : 1U, sizeof(uint32_t));
    uint8_t  *holder_unres    = (uint8_t *)calloc(g->n_holders ? g->n_holders : 1U, sizeof(uint8_t));
    if (holder_pair_cnt == NULL || holder_rej_cnt == NULL || holder_unres == NULL) {
        free(holder_pair_cnt);
        free(holder_rej_cnt);
        free(holder_unres);
        return BRAID_ERR_OVERFLOW;
    }

    /* Pass 1: AVX2-accelerated bitmask firewall scan per holder (parallelizable via OpenMP) */
#ifdef _OPENMP
    #pragma omp parallel for schedule(static) if(g->n_holders >= 1024U)
#endif
    for (uint32_t h = 0U; h < g->n_holders; ++h) {
        const braid_holder_t hd = g->holders[h];
        const uint32_t lid = hd.lock_idx;
        const uint32_t tcard = hd.card_idx;
        const uint32_t lbit = hd.space_bit;
        const uint32_t k_beg = g->key_offsets[lid];
        const uint32_t k_end = g->key_offsets[lid + 1U];
        const uint32_t k_len = k_end - k_beg;

        uint32_t pcnt = 0U;
        uint32_t scnt = 0U;
        uint32_t rcnt = 0U;
        uint32_t j = 0U;

#if defined(__AVX2__)
        if (k_len >= 8U) {
            const __m256i v_lbit = _mm256_set1_epi32((int)lbit);
            const __m256i v_zero = _mm256_setzero_si256();
            const __m256i v_tcard = _mm256_set1_epi32((int)tcard);
            uint32_t vec_end = k_len & ~7U;
            for (; j < vec_end; j += 8U) {
                uint32_t kc_arr[8], cm_arr[8], fm_arr[8];
                for (int lane = 0; lane < 8; ++lane) {
                    const braid_key_entry_t *ke = &g->key_entries[k_beg + j + (uint32_t)lane];
                    kc_arr[lane] = ke->card_idx;
                    cm_arr[lane] = ke->compat_mask;
                    fm_arr[lane] = ke->forbid_mask;
                }
                __m256i v_kc = _mm256_loadu_si256((const __m256i *)(const void *)kc_arr);
                __m256i v_cm = _mm256_loadu_si256((const __m256i *)(const void *)cm_arr);
                __m256i v_fm = _mm256_loadu_si256((const __m256i *)(const void *)fm_arr);

                __m256i v_self   = _mm256_cmpeq_epi32(v_kc, v_tcard);
                __m256i v_forb_z = _mm256_cmpeq_epi32(_mm256_and_si256(v_fm, v_lbit), v_zero);
                __m256i v_comp_z = _mm256_cmpeq_epi32(_mm256_and_si256(v_cm, v_lbit), v_zero);
                /* ok_mask = (forbid & lbit == 0) AND (compat & lbit != 0) */
                __m256i v_ok = _mm256_andnot_si256(v_comp_z, v_forb_z);

                uint32_t self_bits = (uint32_t)_mm256_movemask_ps(_mm256_castsi256_ps(v_self));
                uint32_t ok_bits   = (uint32_t)_mm256_movemask_ps(_mm256_castsi256_ps(v_ok));

                uint32_t non_self = (~self_bits) & 0xFFU;
                pcnt += u32_popcount(ok_bits & non_self);
                scnt += u32_popcount(ok_bits & self_bits);
                rcnt += u32_popcount((~ok_bits) & non_self);
            }
        }
#endif
        for (; j < k_len; ++j) {
            const braid_key_entry_t *ke = &g->key_entries[k_beg + j];
            int ok = ((ke->forbid_mask & lbit) == 0U) && ((ke->compat_mask & lbit) != 0U);
            if (ke->card_idx == tcard) {
                if (ok) {
                    scnt += 1U;
                }
            } else if (ok) {
                pcnt += 1U;
            } else {
                rcnt += 1U;
            }
        }
        holder_pair_cnt[h] = pcnt;
        holder_rej_cnt[h] = rcnt;
        holder_unres[h] = (pcnt == 0U && scnt == 0U) ? 1U : 0U;
    }

    /* Exclusive prefix sums */
    size_t *pair_off = (size_t *)malloc((g->n_holders + 1U) * sizeof(size_t));
    size_t *rej_off  = (size_t *)malloc((g->n_holders + 1U) * sizeof(size_t));
    size_t *card_in_cnt = (size_t *)calloc(g->n_cards, sizeof(size_t));
    if (pair_off == NULL || rej_off == NULL || card_in_cnt == NULL) {
        free(holder_pair_cnt);
        free(holder_rej_cnt);
        free(holder_unres);
        free(pair_off);
        free(rej_off);
        free(card_in_cnt);
        return BRAID_ERR_OVERFLOW;
    }

    size_t tot_pairs = 0U, tot_rejs = 0U, tot_unres = 0U;
    for (uint32_t h = 0U; h < g->n_holders; ++h) {
        pair_off[h] = tot_pairs;
        rej_off[h] = tot_rejs;
        tot_pairs += holder_pair_cnt[h];
        tot_rejs += holder_rej_cnt[h];
        card_in_cnt[g->holders[h].card_idx] += holder_pair_cnt[h];
        if (holder_unres[h]) {
            if (unresolved_holder_out != NULL && tot_unres < unresolved_cap) {
                unresolved_holder_out[tot_unres] = h;
            }
            tot_unres += 1U;
        }
    }
    pair_off[g->n_holders] = tot_pairs;
    rej_off[g->n_holders] = tot_rejs;

    int cap_err = 0;
    if ((pair_out != NULL && tot_pairs > pair_cap) ||
        (rej_out != NULL && tot_rejs > rej_cap) ||
        (unresolved_holder_out != NULL && tot_unres > unresolved_cap)) {
        cap_err = 1;
    }

    braid_pair_out_t *all_pairs = (braid_pair_out_t *)malloc((tot_pairs ? tot_pairs : 1U) * sizeof(braid_pair_out_t));
    if (all_pairs == NULL) {
        free(holder_pair_cnt);
        free(holder_rej_cnt);
        free(holder_unres);
        free(pair_off);
        free(rej_off);
        free(card_in_cnt);
        return BRAID_ERR_OVERFLOW;
    }

    /* Pass 2: Deterministic exact pairwise & rejection emit */
#ifdef _OPENMP
    #pragma omp parallel for schedule(static) if(g->n_holders >= 1024U)
#endif
    for (uint32_t h = 0U; h < g->n_holders; ++h) {
        const braid_holder_t hd = g->holders[h];
        const uint32_t lid = hd.lock_idx;
        const uint32_t tcard = hd.card_idx;
        const braid_card_t *tc = &g->cards[tcard];
        const uint32_t lbit = hd.space_bit;
        const uint32_t k_beg = g->key_offsets[lid];
        const uint32_t k_end = g->key_offsets[lid + 1U];

        size_t p_pos = pair_off[h];
        size_t r_pos = rej_off[h];

        for (uint32_t k = k_beg; k < k_end; ++k) {
            const braid_key_entry_t *ke = &g->key_entries[k];
            if (ke->card_idx == tcard) {
                continue;
            }
            int is_forb = (ke->forbid_mask & lbit) != 0U;
            int is_comp = (!is_forb) && ((ke->compat_mask & lbit) != 0U);
            if (!is_comp) {
                if (rej_out != NULL && r_pos < rej_cap) {
                    braid_rej_out_t ro;
                    ro.key_card_idx = ke->card_idx;
                    ro.key_entry_idx = k;
                    ro.target_card_idx = tcard;
                    ro.lock_idx = lid;
                    ro.reason = is_forb ? BRAID_REJ_FORBIDDEN : BRAID_REJ_MISMATCH;
                    ro._pad = 0U;
                    rej_out[r_pos] = ro;
                }
                r_pos += 1U;
            } else {
                const braid_card_t *kc = &g->cards[ke->card_idx];
                uint32_t all_kflags = ke->key_flags | tc->target_key_flags;
                uint32_t haz_mask = compute_di_hazards_one_lock(
                    ke->haz_mask, all_kflags, tc, lbit, hd.lock_flags
                );
                uint32_t pcnt_b = 0U;
                uint64_t rnum = 0ULL, rden = 1ULL;
                compute_smith_ratio_pair(kc, tc, u32_popcount(haz_mask), &pcnt_b, &rnum, &rden);

                braid_pair_out_t po;
                po.key_card_idx = ke->card_idx;
                po.key_entry_idx = k;
                po.target_card_idx = tcard;
                po.lock_idx = lid;
                po.holder_idx = h;
                po.haz_mask = haz_mask;
                po.pillars_count = pcnt_b;
                po.deadline_priority = (kc->deadline_priority > tc->deadline_priority)
                    ? kc->deadline_priority : tc->deadline_priority;
                po.ratio_num = rnum;
                po.ratio_den = rden;
                all_pairs[p_pos] = po;
                if (pair_out != NULL && p_pos < pair_cap) {
                    pair_out[p_pos] = po;
                }
                p_pos += 1U;
            }
        }
    }

    /* Group pairwise edges by target card for Stage 2 3-way co-lock triplewise braiding */
    size_t *card_off = (size_t *)malloc((g->n_cards + 1U) * sizeof(size_t));
    size_t *card_cur = (size_t *)malloc(g->n_cards * sizeof(size_t));
    braid_pair_out_t *by_target = (braid_pair_out_t *)malloc((tot_pairs ? tot_pairs : 1U) * sizeof(braid_pair_out_t));
    size_t *card_tri_cnt = (size_t *)calloc(g->n_cards, sizeof(size_t));
    if (card_off == NULL || card_cur == NULL || by_target == NULL || card_tri_cnt == NULL) {
        free(holder_pair_cnt); free(holder_rej_cnt); free(holder_unres);
        free(pair_off); free(rej_off); free(card_in_cnt); free(all_pairs);
        free(card_off); free(card_cur); free(by_target); free(card_tri_cnt);
        return BRAID_ERR_OVERFLOW;
    }

    size_t running = 0U;
    for (uint32_t c = 0U; c < g->n_cards; ++c) {
        card_off[c] = running;
        card_cur[c] = running;
        running += card_in_cnt[c];
    }
    card_off[g->n_cards] = running;

    for (size_t p = 0U; p < tot_pairs; ++p) {
        uint32_t tc = all_pairs[p].target_card_idx;
        by_target[card_cur[tc]++] = all_pairs[p];
    }

    /* Sort each target card's incoming edges deterministically, then count unique co-lock triples */
#ifdef _OPENMP
    #pragma omp parallel for schedule(dynamic, 32) if(g->n_cards >= 512U)
#endif
    for (uint32_t c = 0U; c < g->n_cards; ++c) {
        size_t beg = card_off[c];
        size_t cnt = card_off[c + 1U] - beg;
        if (cnt < 2U) {
            continue;
        }
        qsort(by_target + beg, cnt, sizeof(braid_pair_out_t), cmp_pair_for_target_top);
        size_t lim = (top_k_per_target > 0U && cnt > top_k_per_target) ? (size_t)top_k_per_target : cnt;

        /* Stack fast path for top_k <= 16 (C(16,2)=120 -> 0 malloc/free contention in OpenMP!) */
        size_t max_pairs = (lim * (lim - 1U)) / 2U;
        triple_sig_t stack_seen[128];
        triple_sig_t *seen = (max_pairs <= 128U)
            ? stack_seen
            : (triple_sig_t *)malloc(max_pairs * sizeof(triple_sig_t));
        size_t n_seen = 0U;
        if (seen != NULL) {
            for (size_t i = 0U; i < lim; ++i) {
                const braid_pair_out_t *r1 = &by_target[beg + i];
                for (size_t j = i + 1U; j < lim; ++j) {
                    const braid_pair_out_t *r2 = &by_target[beg + j];
                    if (r1->key_card_idx == r2->key_card_idx || r1->lock_idx == r2->lock_idx) {
                        continue;
                    }
                    uint32_t k0 = (r1->key_card_idx < r2->key_card_idx) ? r1->key_card_idx : r2->key_card_idx;
                    uint32_t k1 = (r1->key_card_idx < r2->key_card_idx) ? r2->key_card_idx : r1->key_card_idx;
                    uint32_t l0 = (r1->lock_idx < r2->lock_idx) ? r1->lock_idx : r2->lock_idx;
                    uint32_t l1 = (r1->lock_idx < r2->lock_idx) ? r2->lock_idx : r1->lock_idx;
                    int dup = 0;
                    for (size_t s = 0U; s < n_seen; ++s) {
                        if (seen[s].k0 == k0 && seen[s].k1 == k1 && seen[s].l0 == l0 && seen[s].l1 == l1) {
                            dup = 1;
                            break;
                        }
                    }
                    if (!dup) {
                        seen[n_seen].k0 = k0;
                        seen[n_seen].k1 = k1;
                        seen[n_seen].l0 = l0;
                        seen[n_seen].l1 = l1;
                        n_seen += 1U;
                    }
                }
            }
            if (seen != stack_seen) {
                free(seen);
            }
        }
        card_tri_cnt[c] = n_seen;
    }

    size_t *tri_off = (size_t *)malloc((g->n_cards + 1U) * sizeof(size_t));
    if (tri_off == NULL) {
        free(holder_pair_cnt); free(holder_rej_cnt); free(holder_unres);
        free(pair_off); free(rej_off); free(card_in_cnt); free(all_pairs);
        free(card_off); free(card_cur); free(by_target); free(card_tri_cnt);
        return BRAID_ERR_OVERFLOW;
    }
    size_t tot_triples = 0U;
    for (uint32_t c = 0U; c < g->n_cards; ++c) {
        tri_off[c] = tot_triples;
        tot_triples += card_tri_cnt[c];
    }
    tri_off[g->n_cards] = tot_triples;
    if (triple_out != NULL && tot_triples > triple_cap) {
        cap_err = 1;
    }

    /* Emit deterministic triples + compute order-independent XOR-sum checksum */
    uint64_t *card_hash = (uint64_t *)calloc(g->n_cards, sizeof(uint64_t));
    if (card_hash == NULL) {
        free(holder_pair_cnt); free(holder_rej_cnt); free(holder_unres);
        free(pair_off); free(rej_off); free(card_in_cnt); free(all_pairs);
        free(card_off); free(card_cur); free(by_target); free(card_tri_cnt);
        free(tri_off);
        return BRAID_ERR_OVERFLOW;
    }

#ifdef _OPENMP
    #pragma omp parallel for schedule(dynamic, 32) if(g->n_cards >= 512U)
#endif
    for (uint32_t c = 0U; c < g->n_cards; ++c) {
        size_t beg = card_off[c];
        size_t cnt = card_off[c + 1U] - beg;
        if (cnt < 2U) {
            continue;
        }
        size_t lim = (top_k_per_target > 0U && cnt > top_k_per_target) ? (size_t)top_k_per_target : cnt;
        size_t max_pairs = (lim * (lim - 1U)) / 2U;
        triple_sig_t stack_seen[128];
        triple_sig_t *seen = (max_pairs <= 128U)
            ? stack_seen
            : (triple_sig_t *)malloc(max_pairs * sizeof(triple_sig_t));
        size_t n_seen = 0U;
        size_t out_pos = tri_off[c];
        const braid_card_t *tc = &g->cards[c];
        uint64_t chash = 14695981039346656037ULL;

        if (seen != NULL) {
            for (size_t i = 0U; i < lim; ++i) {
                const braid_pair_out_t *r1 = &by_target[beg + i];
                for (size_t j = i + 1U; j < lim; ++j) {
                    const braid_pair_out_t *r2 = &by_target[beg + j];
                    if (r1->key_card_idx == r2->key_card_idx || r1->lock_idx == r2->lock_idx) {
                        continue;
                    }
                    uint32_t k0 = (r1->key_card_idx < r2->key_card_idx) ? r1->key_card_idx : r2->key_card_idx;
                    uint32_t k1 = (r1->key_card_idx < r2->key_card_idx) ? r2->key_card_idx : r1->key_card_idx;
                    uint32_t l0 = (r1->lock_idx < r2->lock_idx) ? r1->lock_idx : r2->lock_idx;
                    uint32_t l1 = (r1->lock_idx < r2->lock_idx) ? r2->lock_idx : r1->lock_idx;
                    int dup = 0;
                    for (size_t s = 0U; s < n_seen; ++s) {
                        if (seen[s].k0 == k0 && seen[s].k1 == k1 && seen[s].l0 == l0 && seen[s].l1 == l1) {
                            dup = 1;
                            break;
                        }
                    }
                    if (dup) {
                        continue;
                    }
                    seen[n_seen].k0 = k0;
                    seen[n_seen].k1 = k1;
                    seen[n_seen].l0 = l0;
                    seen[n_seen].l1 = l1;
                    n_seen += 1U;

                    const braid_card_t *kc1 = &g->cards[r1->key_card_idx];
                    const braid_card_t *kc2 = &g->cards[r2->key_card_idx];
                    const braid_key_entry_t *ko1 = &g->key_entries[r1->key_entry_idx];
                    const braid_key_entry_t *ko2 = &g->key_entries[r2->key_entry_idx];
                    const braid_holder_t *hd1 = &g->holders[r1->holder_idx];
                    const braid_holder_t *hd2 = &g->holders[r2->holder_idx];

                    uint32_t khaz = ko1->haz_mask | ko2->haz_mask;
                    uint32_t kflags = ko1->key_flags | ko2->key_flags | tc->target_key_flags;
                    uint32_t h1 = compute_di_hazards_one_lock(khaz, kflags, tc, hd1->space_bit, hd1->lock_flags);
                    uint32_t h2 = compute_di_hazards_one_lock(khaz, kflags, tc, hd2->space_bit, hd2->lock_flags);
                    uint32_t comb_haz = h1 | h2;

                    uint32_t pcnt_t = 0U;
                    uint64_t rnum = 0ULL, rden = 1ULL;
                    compute_smith_ratio_triple(kc1, kc2, tc, u32_popcount(comb_haz), &pcnt_t, &rnum, &rden);

                    int32_t prio = tc->deadline_priority;
                    if (kc1->deadline_priority > prio) prio = kc1->deadline_priority;
                    if (kc2->deadline_priority > prio) prio = kc2->deadline_priority;

                    chash = fnv1a_mix_u64(chash, ((uint64_t)k0 << 32) | k1);
                    chash = fnv1a_mix_u64(chash, ((uint64_t)l0 << 32) | l1);
                    chash = fnv1a_mix_u64(chash, ((uint64_t)c << 32) | comb_haz);
                    chash = fnv1a_mix_u64(chash, rnum);
                    chash = fnv1a_mix_u64(chash, rden);

                    if (triple_out != NULL && out_pos < triple_cap) {
                        braid_triple_out_t tr;
                        tr.key_card_a = r1->key_card_idx;
                        tr.key_card_b = r2->key_card_idx;
                        tr.key_entry_a = r1->key_entry_idx;
                        tr.key_entry_b = r2->key_entry_idx;
                        tr.target_card_idx = c;
                        tr.lock_a = l0;
                        tr.lock_b = l1;
                        tr.haz_mask = comb_haz;
                        tr.pillars_count = pcnt_t;
                        tr.deadline_priority = prio;
                        tr.ratio_num = rnum;
                        tr.ratio_den = rden;
                        triple_out[out_pos] = tr;
                    }
                    out_pos += 1U;
                }
            }
            if (seen != stack_seen) {
                free(seen);
            }
        }
        card_hash[c] = chash;
    }

    uint64_t final_hash = 14695981039346656037ULL;
    final_hash = fnv1a_mix_u64(final_hash, (uint64_t)tot_pairs);
    final_hash = fnv1a_mix_u64(final_hash, (uint64_t)tot_rejs);
    final_hash = fnv1a_mix_u64(final_hash, (uint64_t)tot_unres);
    final_hash = fnv1a_mix_u64(final_hash, (uint64_t)tot_triples);
    for (uint32_t c = 0U; c < g->n_cards; ++c) {
        if (card_tri_cnt[c] > 0U) {
            final_hash = fnv1a_mix_u64(final_hash, card_hash[c]);
        }
    }

    counts_out->pairwise_count = (uint64_t)tot_pairs;
    counts_out->rejection_count = (uint64_t)tot_rejs;
    counts_out->unresolved_count = (uint64_t)tot_unres;
    counts_out->triplewise_count = (uint64_t)tot_triples;
    counts_out->checksum_fnv1a = final_hash;

    free(holder_pair_cnt);
    free(holder_rej_cnt);
    free(holder_unres);
    free(pair_off);
    free(rej_off);
    free(card_in_cnt);
    free(all_pairs);
    free(card_off);
    free(card_cur);
    free(by_target);
    free(card_tri_cnt);
    free(tri_off);
    free(card_hash);

    (void)u64_gcd;
    return cap_err ? BRAID_ERR_CAPACITY : BRAID_OK;
}

#ifndef BRAID_ENABLE_CUDA
int braid_cuda_available(void) {
    return 0;
}

int braid_match_cuda(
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
    (void)g; (void)top_k_per_target; (void)pair_out; (void)pair_cap;
    (void)rej_out; (void)rej_cap; (void)unresolved_holder_out; (void)unresolved_cap;
    (void)triple_out; (void)triple_cap; (void)counts_out;
    (void)kernel_ms_out; (void)e2e_ms_out;
    return BRAID_ERR_CUDA_UNAVAIL;
}
#endif
