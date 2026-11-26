/*
 * razor_abi_4byte_sys.h — Cacheline-Aligned 64 B D2H .sys Telemetry & 16 B Rollback ABI
 *
 * Track S118 (HoloSphere-Razor): Bridges Track S117 inline [16, 11, 4] A_16 Block-H4
 * SECDED BER detection (~30 kHz / 33.3 us/tok) to Moissanite-Labs/silisense with
 * ZERO PCIe atomic traffic on clean cycles and drop-in offset-0 compatibility with a
 * 4-byte `uint32_t* host_ber_canary` pointer.
 *
 * SPDX-License-Identifier: Apache-2.0
 */

#ifndef HOLOSPHERE_RAZOR_ABI_4BYTE_SYS_H
#define HOLOSPHERE_RAZOR_ABI_4BYTE_SYS_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
#include <atomic>
#define RAZOR_ALIGNAS(n) alignas(n)
#define RAZOR_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
extern "C" {
#else
#include <stdatomic.h>
#define RAZOR_ALIGNAS(n) _Alignas(n)
#define RAZOR_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

#define HOLOSPHERE_RAZOR_CANARY_BYTES   64u
#define HOLOSPHERE_RAZOR_ROLLBACK_BYTES 16u
#define HOLOSPHERE_RAZOR_CHUNK_TOKENS   32u
#define HOLOSPHERE_RAZOR_ABI_VERSION    1u

/*
 * Cacheline-aligned 64-byte D2H telemetry record placed in cacheable
 * `cudaHostAllocMapped` host memory (`cudaHostAllocDefault` / mapped, NOT WC).
 *
 * Offset 0 (`sec_count_u32`) is deliberately layout-compatible with the 4-byte
 * `uint32_t* host_ber_canary` argument in `s117_uniform_cell_16warp_d512_sm86`.
 * GPU writes ONLY via `atom.release.sys.global.add.u32` (strictly `.sys` scope)
 * guarded behind `__ballot_sync(0xFFFFFFFFu, fault != 0u)` -> 0 PCIe writes when clean.
 */
typedef struct HoloSphereRazorCanary64 {
    RAZOR_ALIGNAS(64) uint32_t sec_count_u32;       /* [0..3]   Tier-1 1-bit LSB SEC count (synd != 0 && (synd & 1) == 1) */
    uint32_t ded_count_u32;                         /* [4..7]   Tier-2 2-bit LSB DED count (synd != 0 && (synd & 1) == 0) */
    uint32_t epoch_u32;                             /* [8..11]  Monotonic rollback / chunk epoch */
    uint32_t rollback_token_u32;                    /* [12..15] Last clean C=32 chunk boundary token index t_0 */
    uint32_t non_lsb_canary_u32;                    /* [16..19] Upper-bit (bits 1..3) CRC/dual-parity fault count -> Tier 2 */
    uint32_t last_syndrome_u32;                     /* [20..23] Diagnostic: (lane_grp << 8) | (is_ded << 5) | (synd & 0x1F) */
    uint32_t reserved_u32[10];                      /* [24..63] Explicit zero padding to 64 B (1 L1 cacheline) */
} HoloSphereRazorCanary64;

RAZOR_STATIC_ASSERT(sizeof(HoloSphereRazorCanary64) == 64u, "HoloSphereRazorCanary64 must be exactly 64 bytes");
RAZOR_STATIC_ASSERT(offsetof(HoloSphereRazorCanary64, sec_count_u32) == 0u, "sec_count_u32 must be at offset 0");
RAZOR_STATIC_ASSERT(offsetof(HoloSphereRazorCanary64, ded_count_u32) == 4u, "ded_count_u32 must be at offset 4");
RAZOR_STATIC_ASSERT(offsetof(HoloSphereRazorCanary64, epoch_u32) == 8u, "epoch_u32 must be at offset 8");
RAZOR_STATIC_ASSERT(offsetof(HoloSphereRazorCanary64, rollback_token_u32) == 12u, "rollback_token_u32 must be at offset 12");
RAZOR_STATIC_ASSERT(offsetof(HoloSphereRazorCanary64, non_lsb_canary_u32) == 16u, "non_lsb_canary_u32 must be at offset 16");
RAZOR_STATIC_ASSERT(offsetof(HoloSphereRazorCanary64, last_syndrome_u32) == 20u, "last_syndrome_u32 must be at offset 20");
RAZOR_STATIC_ASSERT(offsetof(HoloSphereRazorCanary64, reserved_u32) == 24u, "reserved_u32 must be at offset 24");

#ifdef __cplusplus
RAZOR_STATIC_ASSERT(alignof(HoloSphereRazorCanary64) == 64u, "HoloSphereRazorCanary64 must be 64-byte aligned");
#else
RAZOR_STATIC_ASSERT(_Alignof(HoloSphereRazorCanary64) == 64u, "HoloSphereRazorCanary64 must be 64-byte aligned");
#endif

/*
 * Exact 16-byte Weft SU(2) holonomy rollback snapshot Pi_{t_0} = (w, x, y, z) in S^3.
 * Snaps U_t back to the last clean C=32 chunk boundary in O(1) without KV-cache copy.
 */
typedef struct HoloSpherePiRollback16 {
    RAZOR_ALIGNAS(16) float w;
    float x;
    float y;
    float z;
} HoloSpherePiRollback16;

RAZOR_STATIC_ASSERT(sizeof(HoloSpherePiRollback16) == 16u, "HoloSpherePiRollback16 must be exactly 16 bytes");
RAZOR_STATIC_ASSERT(offsetof(HoloSpherePiRollback16, w) == 0u, "w offset must be 0");
RAZOR_STATIC_ASSERT(offsetof(HoloSpherePiRollback16, x) == 4u, "x offset must be 4");
RAZOR_STATIC_ASSERT(offsetof(HoloSpherePiRollback16, y) == 8u, "y offset must be 8");
RAZOR_STATIC_ASSERT(offsetof(HoloSpherePiRollback16, z) == 12u, "z offset must be 12");

#ifdef __cplusplus
} /* extern "C" */
#endif

/* --------------------------------------------------------------------------
 * Host-side acquire snapshot helper (C11 / C++17) for polling mapped D2H line
 * -------------------------------------------------------------------------- */
typedef struct HoloSphereRazorSnapshot {
    uint32_t sec_count_u32;
    uint32_t ded_count_u32;
    uint32_t epoch_u32;
    uint32_t rollback_token_u32;
    uint32_t non_lsb_canary_u32;
    uint32_t last_syndrome_u32;
} HoloSphereRazorSnapshot;

#ifdef __cplusplus
static inline HoloSphereRazorSnapshot holosphere_razor_poll_acquire(const HoloSphereRazorCanary64* line) {
    HoloSphereRazorSnapshot out;
    const auto* sec_p = reinterpret_cast<const std::atomic<uint32_t>*>(&line->sec_count_u32);
    const auto* ded_p = reinterpret_cast<const std::atomic<uint32_t>*>(&line->ded_count_u32);
    const auto* ep_p  = reinterpret_cast<const std::atomic<uint32_t>*>(&line->epoch_u32);
    const auto* tok_p = reinterpret_cast<const std::atomic<uint32_t>*>(&line->rollback_token_u32);
    const auto* nlb_p = reinterpret_cast<const std::atomic<uint32_t>*>(&line->non_lsb_canary_u32);
    const auto* syn_p = reinterpret_cast<const std::atomic<uint32_t>*>(&line->last_syndrome_u32);
    out.sec_count_u32      = sec_p->load(std::memory_order_acquire);
    out.ded_count_u32      = ded_p->load(std::memory_order_acquire);
    out.epoch_u32          = ep_p->load(std::memory_order_acquire);
    out.rollback_token_u32 = tok_p->load(std::memory_order_acquire);
    out.non_lsb_canary_u32 = nlb_p->load(std::memory_order_acquire);
    out.last_syndrome_u32  = syn_p->load(std::memory_order_acquire);
    return out;
}
#else
static inline HoloSphereRazorSnapshot holosphere_razor_poll_acquire(const HoloSphereRazorCanary64* line) {
    HoloSphereRazorSnapshot out;
    out.sec_count_u32      = atomic_load_explicit((const _Atomic uint32_t*)&line->sec_count_u32, memory_order_acquire);
    out.ded_count_u32      = atomic_load_explicit((const _Atomic uint32_t*)&line->ded_count_u32, memory_order_acquire);
    out.epoch_u32          = atomic_load_explicit((const _Atomic uint32_t*)&line->epoch_u32, memory_order_acquire);
    out.rollback_token_u32 = atomic_load_explicit((const _Atomic uint32_t*)&line->rollback_token_u32, memory_order_acquire);
    out.non_lsb_canary_u32 = atomic_load_explicit((const _Atomic uint32_t*)&line->non_lsb_canary_u32, memory_order_acquire);
    out.last_syndrome_u32  = atomic_load_explicit((const _Atomic uint32_t*)&line->last_syndrome_u32, memory_order_acquire);
    return out;
}
#endif

/* --------------------------------------------------------------------------
 * CUDA Device Helpers (sm_86+): [16, 11, 4] Inline SECDED + .sys BER Canary
 * -------------------------------------------------------------------------- */
#ifdef __CUDACC__

__device__ __forceinline__ uint32_t razor_a16_secded_syndrome(uint32_t w16) {
    uint32_t p0 = uint32_t(__popc(w16 & 0xFFFFu)) & 1u;
    uint32_t p1 = uint32_t(__popc(w16 & 0xAAAAu)) & 1u;
    uint32_t p2 = uint32_t(__popc(w16 & 0xCCCCu)) & 1u;
    uint32_t p3 = uint32_t(__popc(w16 & 0xF0F0u)) & 1u;
    uint32_t p4 = uint32_t(__popc(w16 & 0xFF00u)) & 1u;
    return p0 | (p1 << 1) | (p2 << 2) | (p3 << 3) | (p4 << 4);
}

/*
 * Inline 1-bit LSB SECDED heal BEFORE IMMA.16832:
 *   - synd == 0:             CLEAN (0 flips)
 *   - (synd & 1u) == 1u:     SEC   (1-bit LSB error at lane j = (synd >> 1) & 0xFu -> flip LSB!)
 *   - synd != 0 && !(s & 1): DED   (2-bit LSB error -> do NOT miscorrect; trip Tier 2 rollback!)
 */
__device__ __forceinline__ int8_t razor_a16_inline_secded_fix_lane(
    int8_t w_raw,
    uint32_t synd,
    uint32_t lane16
) {
    if ((synd & 1u) != 0u) {
        uint32_t j = (synd >> 1) & 0xFu;
        if (lane16 == j) {
            w_raw = int8_t(int(w_raw) ^ 1);
        }
    }
    return w_raw;
}

__device__ __forceinline__ void razor_atom_release_sys_add_u32(uint32_t* host_ptr, uint32_t delta) {
    asm volatile(
        "atom.release.sys.global.add.u32 _, [%0], %1;"
        :
        : "l"(host_ptr), "r"(delta)
        : "memory"
    );
}

__device__ __forceinline__ void razor_st_release_sys_u32(uint32_t* host_ptr, uint32_t val) {
    asm volatile(
        "st.release.sys.global.u32 [%0], %1;"
        :
        : "l"(host_ptr), "r"(val)
        : "memory"
    );
}

/*
 * Warp-aggregated zero-overhead D2H .sys canary emitter.
 * Clean cycles execute ONLY __ballot_sync and exit -> ZERO PCIe traffic.
 */
__device__ __forceinline__ void razor_canary_emit_sys(
    HoloSphereRazorCanary64* host_canary,
    uint32_t lane_sec_fault,
    uint32_t lane_ded_fault,
    uint32_t lane_non_lsb_fault,
    uint32_t diag_word,
    int lane
) {
    uint32_t sec_mask     = __ballot_sync(0xFFFFFFFFu, lane_sec_fault != 0u);
    uint32_t ded_mask     = __ballot_sync(0xFFFFFFFFu, lane_ded_fault != 0u);
    uint32_t non_lsb_mask = __ballot_sync(0xFFFFFFFFu, lane_non_lsb_fault != 0u);
    uint32_t any_mask     = sec_mask | ded_mask | non_lsb_mask;
    if (any_mask != 0u && lane == 0 && host_canary != nullptr) {
        if (sec_mask != 0u) {
            razor_atom_release_sys_add_u32(&host_canary->sec_count_u32, uint32_t(__popc(sec_mask)));
        }
        if (ded_mask != 0u) {
            razor_atom_release_sys_add_u32(&host_canary->ded_count_u32, uint32_t(__popc(ded_mask)));
        }
        if (non_lsb_mask != 0u) {
            razor_atom_release_sys_add_u32(&host_canary->non_lsb_canary_u32, uint32_t(__popc(non_lsb_mask)));
        }
        razor_st_release_sys_u32(&host_canary->last_syndrome_u32, diag_word);
    }
}

#endif /* __CUDACC__ */

#endif /* HOLOSPHERE_RAZOR_ABI_4BYTE_SYS_H */
