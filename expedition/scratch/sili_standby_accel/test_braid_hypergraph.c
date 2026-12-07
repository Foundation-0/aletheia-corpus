/* SPDX-License-Identifier: Apache-2.0 */
#include "braid_hypergraph.h"

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int fail(const char *msg) {
    fprintf(stderr, "FAIL: %s\n", msg);
    return 1;
}

int main(void) {
    /* 3 cards across 3 pillars, 2 locks:
     *   Card 2 holds Lock 0 (CAUSAL_DAG) and Lock 1 (BOUNDED_GRAPH_BUS).
     *   Card 0 has Key canceling Lock 0 (compat=CAUSAL_DAG, forbid=PROBABILITY_SIMPLEX).
     *   Card 1 has Key canceling Lock 1 (compat=BOUNDED_GRAPH_BUS) AND Lock 0 (compat=CAUSAL_DAG, forbid=CAUSAL_DAG -> forbidden overrides!).
     *   Card 2 also has self-key canceling Lock 0 (must be suppressed from pairwise!).
     */
    braid_card_t cards[3] = {
        { 1U << 0, BRAID_EVMULT_PROVED_LEAN, 0U, BRAID_KEY_FLAG_D3_SENSOR, 90, 0, 80, 1, 2, 1 },
        { 1U << 1, BRAID_EVMULT_BLIND_15_SEED, 0U, BRAID_KEY_FLAG_QSI, 85, 0, 60, 1, 2, 1 },
        { 1U << 2, BRAID_EVMULT_HONEST_KILLED, 0U, 0U, 95, 0, 100, 1, 4, 1 },
    };
    uint32_t h_off[3] = { 0U, 1U, 2U };
    braid_holder_t holders[2] = {
        { 2U, 0U, BRAID_SPACE_CAUSAL_DAG, 0U },
        { 2U, 1U, BRAID_SPACE_BOUNDED_GRAPH_BUS, 0U },
    };
    uint32_t k_off[4] = { 0U, 3U, 4U, 4U }; /* only first 3 used */
    braid_key_entry_t keys[4] = {
        { 0U, 0U, BRAID_SPACE_CAUSAL_DAG, BRAID_SPACE_PROBABILITY_SIMPLEX, 0U, BRAID_KEY_FLAG_D3_SENSOR },
        { 1U, 1U, BRAID_SPACE_CAUSAL_DAG, BRAID_SPACE_CAUSAL_DAG, 0U, BRAID_KEY_FLAG_QSI }, /* forbidden overrides compat! */
        { 2U, 2U, BRAID_SPACE_CAUSAL_DAG, 0U, 0U, 0U }, /* self-card suppressed! */
        { 1U, 3U, BRAID_SPACE_BOUNDED_GRAPH_BUS, 0U, 0U, BRAID_KEY_FLAG_QSI },
    };

    braid_graph_csr_t g = { 3U, 2U, 2U, 4U, cards, h_off, holders, k_off, keys };
    braid_pair_out_t pairs[8];
    braid_rej_out_t rejs[8];
    uint32_t unres[8];
    braid_triple_out_t tris[8];
    braid_counts_t cnt = { 0, 0, 0, 0, 0 };

    if (braid_match_cpu(&g, 16U, pairs, 8U, rejs, 8U, unres, 8U, tris, 8U, &cnt) != BRAID_OK) {
        return fail("basic braid_match_cpu failed");
    }
    if (cnt.pairwise_count != 2ULL || cnt.rejection_count != 1ULL ||
        cnt.unresolved_count != 0ULL || cnt.triplewise_count != 1ULL) {
        return fail("unexpected counts on 3-card test");
    }
    /* Forbidden-override rejection reason must be BRAID_REJ_FORBIDDEN */
    if (rejs[0].reason != BRAID_REJ_FORBIDDEN) {
        return fail("forbidden did not override compatible");
    }
    /* Cross-key QSI + D3_SENSOR in triple must trigger BRAID_HAZ_BIT_DI2_QUENCH */
    if ((tris[0].haz_mask & BRAID_HAZ_BIT_DI2_QUENCH) == 0U || tris[0].pillars_count != 3U) {
        return fail("cross-key DI-2 hazard or 3-pillar count missed");
    }

    /* --- 8 Domain-Valid R5 Negative Controls --- */
    /* R5-1: NULL graph */
    if (braid_match_cpu(NULL, 16U, NULL, 0U, NULL, 0U, NULL, 0U, NULL, 0U, &cnt) != BRAID_ERR_NULL_PTR) {
        return fail("R5-1 NULL graph not rejected");
    }
    /* R5-2: NULL counts_out */
    if (braid_match_cpu(&g, 16U, NULL, 0U, NULL, 0U, NULL, 0U, NULL, 0U, NULL) != BRAID_ERR_NULL_PTR) {
        return fail("R5-2 NULL counts_out not rejected");
    }
    /* R5-3: Zero cards rejected */
    braid_graph_csr_t g_bad_dim = g;
    g_bad_dim.n_cards = 0U;
    if (braid_match_cpu(&g_bad_dim, 16U, NULL, 0U, NULL, 0U, NULL, 0U, NULL, 0U, &cnt) != BRAID_ERR_BAD_DIM) {
        return fail("R5-3 zero cards not rejected");
    }
    /* R5-4: Invalid state-space bitmask on holder (multi-bit or out-of-range) */
    braid_holder_t bad_holders[2] = { holders[0], holders[1] };
    bad_holders[0].space_bit = (1U << 12);
    braid_graph_csr_t g_bad_space = g;
    g_bad_space.holders = bad_holders;
    if (braid_match_cpu(&g_bad_space, 16U, NULL, 0U, NULL, 0U, NULL, 0U, NULL, 0U, &cnt) != BRAID_ERR_BAD_SPACE) {
        return fail("R5-4 invalid holder space bit not rejected");
    }
    /* R5-5: Zero/negative rational denominator rejected */
    braid_card_t bad_cards[3] = { cards[0], cards[1], cards[2] };
    bad_cards[1].cost_den = 0;
    braid_graph_csr_t g_bad_rat = g;
    g_bad_rat.cards = bad_cards;
    if (braid_match_cpu(&g_bad_rat, 16U, NULL, 0U, NULL, 0U, NULL, 0U, NULL, 0U, &cnt) != BRAID_ERR_BAD_RATIONAL) {
        return fail("R5-5 zero cost_den not rejected");
    }
    /* R5-6: Non-monotonic CSR offset rejected */
    uint32_t bad_k_off[3] = { 0U, 4U, 2U };
    braid_graph_csr_t g_bad_csr = g;
    g_bad_csr.key_offsets = bad_k_off;
    if (braid_match_cpu(&g_bad_csr, 16U, NULL, 0U, NULL, 0U, NULL, 0U, NULL, 0U, &cnt) != BRAID_ERR_BAD_DIM) {
        return fail("R5-6 non-monotonic CSR offset not rejected");
    }
    /* R5-7: Output buffer capacity underflow fails closed with BRAID_ERR_CAPACITY */
    if (braid_match_cpu(&g, 16U, pairs, 1U, rejs, 8U, unres, 8U, tris, 8U, &cnt) != BRAID_ERR_CAPACITY) {
        return fail("R5-7 insufficient pair_cap not rejected");
    }
    /* R5-8: Invalid key compat mask outside 10 valid spaces rejected */
    braid_key_entry_t bad_keys[4] = { keys[0], keys[1], keys[2], keys[3] };
    bad_keys[0].compat_mask |= (1U << 15);
    braid_graph_csr_t g_bad_kspace = g;
    g_bad_kspace.key_entries = bad_keys;
    if (braid_match_cpu(&g_bad_kspace, 16U, NULL, 0U, NULL, 0U, NULL, 0U, NULL, 0U, &cnt) != BRAID_ERR_BAD_SPACE) {
        return fail("R5-8 out-of-range key space mask not rejected");
    }

    printf("PASS braid_hypergraph C11 ASan+UBSan (8/8 R5 controls, pairs=%llu triples=%llu rejs=%llu)\n",
           (unsigned long long)cnt.pairwise_count,
           (unsigned long long)cnt.triplewise_count,
           (unsigned long long)cnt.rejection_count);
    return 0;
}
