/* SPDX-License-Identifier: Apache-2.0 */
#ifndef BRAID_HYPERGRAPH_H
#define BRAID_HYPERGRAPH_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define BRAID_OK                 0
#define BRAID_ERR_NULL_PTR      -1
#define BRAID_ERR_BAD_DIM       -2
#define BRAID_ERR_BAD_SPACE     -3
#define BRAID_ERR_BAD_RATIONAL  -4
#define BRAID_ERR_OVERFLOW      -5
#define BRAID_ERR_CAPACITY      -6
#define BRAID_ERR_CUDA_UNAVAIL  -7
#define BRAID_ERR_CUDA_RUNTIME  -8

/* 10 typed state spaces (bits 0..9) */
#define BRAID_SPACE_NONNEGATIVE_CONE       (1U << 0)
#define BRAID_SPACE_PROBABILITY_SIMPLEX    (1U << 1)
#define BRAID_SPACE_SIGNED_LATENT_VEC      (1U << 2)
#define BRAID_SPACE_EXACT_INTEGER_LATTICE  (1U << 3)
#define BRAID_SPACE_BOUNDED_GRAPH_BUS      (1U << 4)
#define BRAID_SPACE_CAUSAL_DAG             (1U << 5)
#define BRAID_SPACE_KERR_QUADRATIC         (1U << 6)
#define BRAID_SPACE_KERR_HIGHER_H4         (1U << 7)
#define BRAID_SPACE_MEMORY_HIERARCHY       (1U << 8)
#define BRAID_SPACE_FORMAL_AST_KERNEL      (1U << 9)
#define BRAID_SPACE_VALID_MASK             ((1U << 10) - 1U)

/* Key / Card / Lock DI-hazard trigger flags */
#define BRAID_KEY_FLAG_QSI        (1U << 0)
#define BRAID_KEY_FLAG_D3_SENSOR  (1U << 1)
#define BRAID_KEY_FLAG_LOOP_CLAMP (1U << 2)

#define BRAID_CARD_FLAG_HERITAGE  (1U << 0)
#define BRAID_CARD_FLAG_D3_NAME   (1U << 1)
#define BRAID_CARD_FLAG_LOOP_NAME (1U << 2)

#define BRAID_LOCK_FLAG_D3_TRIG   (1U << 0)
#define BRAID_LOCK_FLAG_LOOP_TRIG (1U << 1)

/* Reserved bit positions for conditional/cross-key hazards in uint32_t haz_mask */
#define BRAID_HAZ_BIT_SIMPLEX     (1U << 0) /* SIMPLEX_CONSERVATION_VIOLATION */
#define BRAID_HAZ_BIT_H2_KERR     (1U << 1) /* H2_KERR_GAIN_FLOOR_OBSTRUCTION */
#define BRAID_HAZ_BIT_DI2_QUENCH  (1U << 2) /* POST_QUENCH_MASKING_DI2 */
#define BRAID_HAZ_BIT_DI1_LOOP    (1U << 3) /* SHARED_LOOP_BLEED_DI1 */
#define BRAID_HAZ_BIT_ANACHRONISM (1U << 4) /* ANACHRONISM_BRIDGE_HAZARD */

/* Rejection reason codes */
#define BRAID_REJ_FORBIDDEN 1U
#define BRAID_REJ_MISMATCH  2U

/* Evidence multipliers scaled by 20 (exact Q):
 *   PROVED_LEAN = 6/5 = 24/20
 *   LIVE_SILICON = 23/20
 *   BLIND_15_SEED = 11/10 = 22/20
 *   HONEST_KILLED = 1/1 = 20/20
 */
#define BRAID_EVMULT_PROVED_LEAN   24U
#define BRAID_EVMULT_LIVE_SILICON  23U
#define BRAID_EVMULT_BLIND_15_SEED 22U
#define BRAID_EVMULT_HONEST_KILLED 20U

typedef struct braid_card_t {
    uint32_t pillar_bit;       /* single bit (1U << pillar_idx) */
    uint32_t ev_mult_num20;    /* 20, 22, 23, or 24 */
    uint32_t card_flags;       /* BRAID_CARD_FLAG_* */
    uint32_t target_key_flags; /* OR of BRAID_KEY_FLAG_* over this card's own keys */
    int32_t  deadline_priority;
    int32_t  _pad;
    int64_t  ev_num;
    int64_t  ev_den;
    int64_t  cost_num;
    int64_t  cost_den;
} braid_card_t;

typedef struct braid_holder_t {
    uint32_t card_idx;
    uint32_t lock_idx;
    uint32_t space_bit;  /* single valid bit in BRAID_SPACE_VALID_MASK */
    uint32_t lock_flags; /* BRAID_LOCK_FLAG_* */
} braid_holder_t;

typedef struct braid_key_entry_t {
    uint32_t card_idx;
    uint32_t key_uid;
    uint32_t compat_mask;
    uint32_t forbid_mask;
    uint32_t haz_mask;
    uint32_t key_flags;
} braid_key_entry_t;

typedef struct braid_pair_out_t {
    uint32_t key_card_idx;
    uint32_t key_entry_idx;
    uint32_t target_card_idx;
    uint32_t lock_idx;
    uint32_t holder_idx;
    uint32_t haz_mask;
    uint32_t pillars_count;
    int32_t  deadline_priority;
    uint64_t ratio_num;
    uint64_t ratio_den;
} braid_pair_out_t;

typedef struct braid_rej_out_t {
    uint32_t key_card_idx;
    uint32_t key_entry_idx;
    uint32_t target_card_idx;
    uint32_t lock_idx;
    uint32_t reason; /* BRAID_REJ_FORBIDDEN or BRAID_REJ_MISMATCH */
    uint32_t _pad;
} braid_rej_out_t;

typedef struct braid_triple_out_t {
    uint32_t key_card_a;
    uint32_t key_card_b;
    uint32_t key_entry_a;
    uint32_t key_entry_b;
    uint32_t target_card_idx;
    uint32_t lock_a;
    uint32_t lock_b;
    uint32_t haz_mask;
    uint32_t pillars_count;
    int32_t  deadline_priority;
    uint64_t ratio_num;
    uint64_t ratio_den;
} braid_triple_out_t;

typedef struct braid_graph_csr_t {
    uint32_t n_cards;
    uint32_t n_locks;
    uint32_t n_holders;
    uint32_t n_key_entries;
    const braid_card_t      *cards;
    const uint32_t          *holder_offsets; /* len n_locks + 1 */
    const braid_holder_t    *holders;        /* len n_holders */
    const uint32_t          *key_offsets;    /* len n_locks + 1 */
    const braid_key_entry_t *key_entries;    /* len n_key_entries */
} braid_graph_csr_t;

typedef struct braid_counts_t {
    uint64_t pairwise_count;
    uint64_t rejection_count;
    uint64_t unresolved_count;
    uint64_t triplewise_count;
    uint64_t checksum_fnv1a;
} braid_counts_t;

int braid_validate_graph(const braid_graph_csr_t *g);

/* C11 AVX2 + OpenMP exact pairwise + triplewise hypergraph matcher.
 * If pair_out / rej_out / triple_out are non-NULL and capacity is sufficient,
 * fills deterministic exact records; always fills counts_out.
 * top_k_per_target == 16 matches tools/braid_matcher.py exactly (0 = unlimited).
 */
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
);

/* CUDA sm_86 exact pairwise + triplewise hypergraph matcher (<=48 regs, LDL/STL=0). */
int braid_cuda_available(void);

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
);

#ifdef __cplusplus
}
#endif

#endif /* BRAID_HYPERGRAPH_H */
