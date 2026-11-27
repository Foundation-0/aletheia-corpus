// SPDX-License-Identifier: Apache-2.0
// ============================================================================
// Track S180 (EXP-Q74a/b/c): SiliNative / HoloSphere-V5 Bare-Metal Ampere (sm_86)
// Zero-Abstraction Pure C++20/CUDA Fused A_16 Block-H4 + Rank-4 Tangent-Lane Kernel
//
// Architectural Co-Design & Geometric Synergies (G-ALIGN-1 / G-ALIGN-2 / G-ALIGN-3):
//   1. Sphere-Native Cayley-SU(2) Laminar Transport (0 B HBM input/output vocab):
//      Eliminates Transformer boundary cliffs (S179: 50.44x L0 & 5.09x edge step_norm_rel)
//      and keeps residual norm strictly on S^{D-1} (Re_sil = 0/1).
//   2. G-ALIGN-1 (Bulk-plus-Needle Co-Decomposition):
//      Rank-4 needles B_0 A_0 peeled prior to Block-H4 A_16 [16,11,4] packing so
//      bulk quantization MSE drops while the rank-4 lane tracks anisotropic residuals
//      and continuous ES/Weft steering without touching discrete A_16 codewords.
//   3. G-ALIGN-3 (Shared H_4 Register Frame):
//      Loads x ONCE from HBM per K-tile, computes x_rot = 0.5 * H_4(x) ONCE in warp
//      registers, and feeds BOTH the A_16 bulk (with 1-LOP3 + 5-POPC Extended Hamming
//      [16,11,4] SECDED verify/repair & .sys Razor canary) AND the rank-4 aligned
//      tangent lane A_rot = A * (0.5 * H_4) in a single launch (0 extra HBM reads of x).
//   4. G-ALIGN-2 (Manifold-Aligned Skew-Symmetric Cayley-Woodbury Tangent LoRA):
//      Skew-symmetric Omega = B A^T - A B^T = U V^T (U=[B,-A], V=[A,B]) retracted via
//      exact 8x8 rank-2r Woodbury solve y = x + U (I_8 - 0.5 V^T U)^{-1} (V^T x)
//      with unconditional partial pivoting (det >= 1), preserving ||y|| == ||x|| exactly.
//   5. Static Zero-Malloc C++20/CUDA Arena + CUDA Graph + 30 kHz PLC Governance:
//      Single pre-allocated contiguous slab, 0 dynamic allocations in decode loop,
//      ScanCycle (100/3 us), FT_RMP slew limiter, FT_PIWL conditional anti-windup.
//
// Compile-Only Gate (DO NOT run GPU workloads while sibling s179 holds RTX 3080):
//   nvcc -O3 -std=c++20 -arch=sm_86 --ptxas-options=-v --Werror all-warnings
//     -c silinative_a16_lora4_sm86.cu -o /tmp/silinative.o && rm -f /tmp/silinative.o
// ============================================================================

#include <cuda_fp16.h>
#include <cuda_runtime.h>
#include <cstddef>
#include <cstdint>
#include <cmath>
#include <cstring>

namespace silinative_sm86 {

// ----------------------------------------------------------------------------
// Compile-Time ABI & Resource Constants (Zero-Spill, <= 20,480 B SMEM)
// ----------------------------------------------------------------------------

static constexpr int TILE_K = 1024;
static constexpr int TILE_K_F4 = TILE_K / 4;       // 256 float4s -> 4,096 B SMEM
static constexpr int TILE_K_G32 = TILE_K / 32;     // 32 groups of 32 weights
static constexpr int LORA_RANK = 4;
static constexpr int WOODBURY_DIM = 2 * LORA_RANK; // 8
static constexpr int MAX_SMEM_CAP_BYTES = 20480;
static constexpr int PLC_SCAN_PERIOD_NS = 33333;   // 30 kHz -> 33.333 us (100/3 us)
static_assert(sizeof(float4) * (TILE_K_F4 + 4 + 1) + sizeof(int32_t) * TILE_K_F4 + sizeof(float) * TILE_K_G32 <= MAX_SMEM_CAP_BYTES,
              "Max fused SMEM budget must stay <= 20,480 B");

// 64 B Cacheline-Aligned .sys Fault Telemetry Canary (Moissanite-Labs/silisense ABI)
struct alignas(64) HoloSphereRazorCanary64 {
    uint32_t sec_count_u32;            // [0..3]   Tier-1 1-bit LSB SEC count
    uint32_t ded_count_u32;            // [4..7]   Tier-2 2-bit LSB DED count
    uint32_t epoch_u32;                // [8..11]  Monotonic epoch
    uint32_t rollback_token_u32;       // [12..15] Last clean C=32 chunk boundary
    uint32_t non_lsb_canary_u32;       // [16..19] Upper-bit canary count
    uint32_t last_syndrome_u32;        // [20..23] Diagnostic 5-bit syndrome word
    uint32_t ewma_ber_q16_u32;         // [24..27] Q16 EWMA bit-error rate
    uint32_t clean_streak_u32;         // [28..31] Consecutive clean epochs
    uint32_t hold_remaining_u32;       // [32..35] Min-dwell hold epochs
    uint32_t ded_latch_remaining_u32;  // [36..39] DED recovery latch epochs
    uint32_t reserved_u32[6];          // [40..63] Reserved zero padding
};
static_assert(sizeof(HoloSphereRazorCanary64) == 64u, "Razor canary must be exactly 64 B");
static_assert(offsetof(HoloSphereRazorCanary64, sec_count_u32) == 0u, "sec_count offset");
static_assert(offsetof(HoloSphereRazorCanary64, ded_count_u32) == 4u, "ded_count offset");
static_assert(offsetof(HoloSphereRazorCanary64, last_syndrome_u32) == 20u, "last_syndrome offset");

// Read-Only Descriptor for One Fused SiliNativeLinear (A_16 Block-H4 + Rank-4 Tangent)
struct alignas(16) SiliNativeLinearDesc {
    const uint64_t* w_packed_u64;  // [out_dim, in_dim / 16] A_16 [16,11,4] nibbles
    const __half*   w_scales_f16;  // [out_dim, in_dim / 32] group-32 FP16 scales
    const float4*   a_rot_f4;      // [4, in_dim / 4] rank-4 A pre-rotated in 0.5*H_4 frame
    const float4*   b_f4;          // [out_dim] rank-4 B columns packed as float4
    float           lora_alpha;    // continuous tangent scale (e.g. 1/sqrt(2*r))
    int32_t         out_dim;       // output rows (multiple of 8 recommended)
    int32_t         in_dim;        // input cols (multiple of 32 required)
};

// 30 kHz PLC Governance State (ScanCycle + FT_RMP + FT_PIWL + SafeHalt)
enum class WatchdogAction : uint32_t {
    CONTINUE = 0u,
    RAMP_SLEW_CAPPED = 1u,
    SAFE_HALT_DED_ROLLBACK = 2u,
    SAFE_HALT_DEADLINE_OVERRUN = 3u,
};

struct SiliNativePlcGovernor {
    int32_t  slew_kr_q16;          // FT_RMP max step delta per cycle in Q16
    int32_t  current_val_q16;      // current ramped control value in Q16
    int32_t  piwl_integ_q16;       // FT_PIWL integrator state
    int32_t  piwl_lim_min_q16;     // FT_PIWL lower saturation limit
    int32_t  piwl_lim_max_q16;     // FT_PIWL upper saturation limit
    uint32_t scan_deadline_ns;     // 33,333 ns (30 kHz)
    uint32_t halt_count;
    bool     safe_halted;
};

constexpr size_t align_up_256(size_t n) noexcept {
    return (n + 255u) & ~size_t(255u);
}

// Static Zero-Malloc Arena Layout Descriptor (Single Contiguous Device Slab)
struct SiliNativeArenaLayout {
    size_t off_conv_ring_f32;
    size_t off_s_fast_f32;
    size_t off_u_state_f32;
    size_t off_k_ring_f32;
    size_t off_v_ring_f32;
    size_t off_weft_ckpt_f32;
    size_t off_x_cur_f32;
    size_t off_x_tmp_f32;
    size_t off_q_ring_f32;
    size_t off_k_ring_raw_f32;
    size_t off_ctrl_raw_f32;
    size_t off_y_cell_f32;
    size_t off_ffn_gate_f32;
    size_t off_ffn_up_f32;
    size_t off_logits_f32;
    size_t off_conv_pos_i32;
    size_t off_tok_in_i32;
    size_t off_tok_out_i32;
    size_t off_argmax_score_f32;
    size_t total_slab_bytes;
    size_t state_snapshot_bytes;
};

constexpr SiliNativeArenaLayout compute_arena_layout(
    int n_layers,
    int d_model,
    int n_heads,
    int d_ff,
    int vocab_out
) noexcept {
    SiliNativeArenaLayout lay{};
    size_t cursor = 0u;

    const size_t sz_conv = size_t(4) * size_t(d_model) * sizeof(float);
    const size_t sz_sfast = size_t(n_layers) * size_t(n_heads) * size_t(1024) * sizeof(float);
    const size_t sz_ustate = size_t(n_layers) * size_t(n_heads) * size_t(32) * sizeof(float);
    const size_t sz_kring = size_t(n_layers) * size_t(n_heads) * size_t(256) * sizeof(float);
    const size_t sz_vring = size_t(n_layers) * size_t(n_heads) * size_t(256) * sizeof(float);
    const size_t sz_state_floats = sz_conv + sz_sfast + sz_ustate + sz_kring + sz_vring;

    lay.off_conv_ring_f32 = cursor; cursor += align_up_256(sz_conv);
    lay.off_s_fast_f32    = cursor; cursor += align_up_256(sz_sfast);
    lay.off_u_state_f32   = cursor; cursor += align_up_256(sz_ustate);
    lay.off_k_ring_f32    = cursor; cursor += align_up_256(sz_kring);
    lay.off_v_ring_f32    = cursor; cursor += align_up_256(sz_vring);
    lay.off_weft_ckpt_f32 = cursor; cursor += align_up_256(sz_state_floats + 256u);
    lay.state_snapshot_bytes = sz_state_floats + sizeof(int32_t);

    const size_t sz_d = size_t(d_model) * sizeof(float);
    const size_t sz_ff = size_t(d_ff) * sizeof(float);
    const size_t sz_ctrl = size_t(3) * size_t(n_heads) * sizeof(float);
    const size_t sz_logits = size_t(vocab_out) * sizeof(float);

    lay.off_x_cur_f32      = cursor; cursor += align_up_256(sz_d);
    lay.off_x_tmp_f32      = cursor; cursor += align_up_256(sz_d);
    lay.off_q_ring_f32     = cursor; cursor += align_up_256(sz_d);
    lay.off_k_ring_raw_f32 = cursor; cursor += align_up_256(sz_d);
    lay.off_ctrl_raw_f32   = cursor; cursor += align_up_256(sz_ctrl);
    lay.off_y_cell_f32     = cursor; cursor += align_up_256(sz_d);
    lay.off_ffn_gate_f32   = cursor; cursor += align_up_256(sz_ff);
    lay.off_ffn_up_f32     = cursor; cursor += align_up_256(sz_ff);
    lay.off_logits_f32     = cursor; cursor += align_up_256(sz_logits);

    lay.off_conv_pos_i32     = cursor; cursor += 256u;
    lay.off_tok_in_i32       = cursor; cursor += 256u;
    lay.off_tok_out_i32      = cursor; cursor += 256u;
    lay.off_argmax_score_f32 = cursor; cursor += 256u;
    lay.total_slab_bytes     = cursor;
    return lay;
}

// ----------------------------------------------------------------------------
// Inline PTX & Device Primitives (sm_86, 0-Spill Guaranteed)
// ----------------------------------------------------------------------------

__device__ __forceinline__ uint32_t ptx_lop3_xor_and(uint32_t a, uint32_t b, uint32_t c) {
    uint32_t r;
    asm("lop3.b32 %0, %1, %2, %3, 0x28;" : "=r"(r) : "r"(a), "r"(b), "r"(c));
    return r;
}

__device__ __forceinline__ int32_t ptx_dp4a_s32(int32_t a_s8x4, int32_t b_s8x4, int32_t c) {
    int32_t d;
    asm("dp4a.s32.s32 %0, %1, %2, %3;" : "=r"(d) : "r"(a_s8x4), "r"(b_s8x4), "r"(c));
    return d;
}

__device__ __forceinline__ int32_t pack4_s8(int32_t c0, int32_t c1, int32_t c2, int32_t c3) {
    return (c0 & 0xFF) | ((c1 & 0xFF) << 8) | ((c2 & 0xFF) << 16) | ((c3 & 0xFF) << 24);
}

// Exact 1-LOP3 + 5-POPC Extended Hamming [16, 11, 4] 5-bit syndrome on 16 packed nibbles:
//   - w0 = lo32 (nibbles 0..7), w1 = hi32 (nibbles 8..15)
//   - Returns 0 iff valid codeword; odd syndrome -> 1-bit SEC at nibble (syn >> 1) & 15;
//     even non-zero syndrome -> 2-bit DED fault.
__device__ __forceinline__ uint32_t a16_secded_lop3_popc_syndrome(uint64_t w64) {
    uint32_t w0 = uint32_t(w64);
    uint32_t w1 = uint32_t(w64 >> 32);
    uint32_t px = ptx_lop3_xor_and(w0, w1, 0x11111111u);
    uint32_t p0 = uint32_t(__popc(px)) & 1u;
    uint32_t s0 = uint32_t(__popc(px & 0x10101010u)) & 1u;
    uint32_t s1 = uint32_t(__popc(px & 0x11001100u)) & 1u;
    uint32_t s2 = uint32_t(__popc(px & 0x11110000u)) & 1u;
    uint32_t s3 = uint32_t(__popc(w1 & 0x11111111u)) & 1u;
    return p0 | (s0 << 1) | (s1 << 2) | (s2 << 3) | (s3 << 4);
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

__device__ __forceinline__ void razor_canary_emit_sys(
    HoloSphereRazorCanary64* host_canary,
    uint32_t lane_sec,
    uint32_t lane_ded,
    uint32_t diag_word,
    int lane
) {
    uint32_t sec_mask = __ballot_sync(0xFFFFFFFFu, lane_sec != 0u);
    uint32_t ded_mask = __ballot_sync(0xFFFFFFFFu, lane_ded != 0u);
    uint32_t any_mask = sec_mask | ded_mask;
    if (any_mask != 0u) {
        int      src_lane = __ffs(int(any_mask)) - 1;
        uint32_t diag_out = __shfl_sync(0xFFFFFFFFu, diag_word, src_lane);
        if (lane == 0 && host_canary != nullptr) {
            if (sec_mask != 0u) {
                razor_atom_release_sys_add_u32(&host_canary->sec_count_u32, uint32_t(__popc(sec_mask)));
            }
            if (ded_mask != 0u) {
                razor_atom_release_sys_add_u32(&host_canary->ded_count_u32, uint32_t(__popc(ded_mask)));
            }
            razor_st_release_sys_u32(&host_canary->last_syndrome_u32, diag_out);
        }
    }
}

__device__ __forceinline__ float warp_sum_32(float v) {
    #pragma unroll
    for (int mask = 16; mask >= 1; mask >>= 1) {
        v += __shfl_xor_sync(0xFFFFFFFFu, v, mask);
    }
    return v;
}

__device__ __forceinline__ float4 cayley_su2(float3 w) {
    float w2  = fmaf(w.x, w.x, fmaf(w.y, w.y, w.z * w.z));
    float inv = 1.0f / (1.0f + w2);
    return make_float4((1.0f - w2) * inv, (2.0f * w.x) * inv, (2.0f * w.y) * inv, (2.0f * w.z) * inv);
}

__device__ __forceinline__ float4 quat_conj(float4 q) {
    return make_float4(q.x, -q.y, -q.z, -q.w);
}

__device__ __forceinline__ float4 quat_mul(float4 a, float4 b) {
    return make_float4(
        fmaf(a.x, b.x, -fmaf(a.y, b.y, fmaf(a.z, b.z, a.w * b.w))),
        fmaf(a.x, b.y,  fmaf(a.y, b.x, fmaf(a.z, b.w, -a.w * b.z))),
        fmaf(a.x, b.z,  fmaf(-a.y, b.w, fmaf(a.z, b.x, a.w * b.y))),
        fmaf(a.x, b.w,  fmaf(a.y, b.z, fmaf(-a.z, b.y, a.w * b.x)))
    );
}

__device__ __forceinline__ float4 quat_unit_norm(float4 q) {
    float n2 = fmaf(q.x, q.x, fmaf(q.y, q.y, fmaf(q.z, q.z, q.w * q.w)));
    float s  = rsqrtf(n2 + 1e-24f);
    return make_float4(q.x * s, q.y * s, q.z * s, q.w * s);
}

__device__ __forceinline__ float4 gather_spinor4(float x_i, int base) {
    return make_float4(
        __shfl_sync(0xFFFFFFFFu, x_i, base + 0),
        __shfl_sync(0xFFFFFFFFu, x_i, base + 1),
        __shfl_sync(0xFFFFFFFFu, x_i, base + 2),
        __shfl_sync(0xFFFFFFFFu, x_i, base + 3)
    );
}

__device__ __forceinline__ float select_lane4(float4 q, int lmod4) {
    float v01 = (lmod4 & 1) ? q.y : q.x;
    float v23 = (lmod4 & 1) ? q.w : q.z;
    return (lmod4 & 2) ? v23 : v01;
}

// Dot 16 signed 4-bit nibbles (already in H_4 frame) against 4 float4s of x_rot = 0.5*H_4(x).
// Note: 0.5 factor is already absorbed into x_rot, eliminating O(M*K) weight butterflies!
__device__ __forceinline__ float a16_nibble_dot16_xrot(uint64_t w64, const float4* __restrict__ xrot4) {
    float acc = 0.0f;
    #pragma unroll
    for (int g = 0; g < 4; ++g) {
        uint32_t nibs = uint32_t((w64 >> (g * 16)) & 0xFFFFULL);
        int c0 = int(nibs << 28) >> 28;
        int c1 = int(nibs << 24) >> 28;
        int c2 = int(nibs << 20) >> 28;
        int c3 = int(nibs << 16) >> 28;
        float4 xv = xrot4[g];
        acc = fmaf(float(c0), xv.x, acc);
        acc = fmaf(float(c1), xv.y, acc);
        acc = fmaf(float(c2), xv.z, acc);
        acc = fmaf(float(c3), xv.w, acc);
    }
    return acc;
}

// Pack 16 signed 4-bit nibbles into 4 int8x4 words and run PTX dp4a.s32.s32 against x_rot_q8.
__device__ __forceinline__ int32_t a16_nibble_dp4a16_xrot(uint64_t w64, const int32_t* __restrict__ xrot_q8_4) {
    int32_t idot = 0;
    #pragma unroll
    for (int g = 0; g < 4; ++g) {
        uint32_t nibs = uint32_t((w64 >> (g * 16)) & 0xFFFFULL);
        int32_t c0 = int32_t(nibs << 28) >> 28;
        int32_t c1 = int32_t(nibs << 24) >> 28;
        int32_t c2 = int32_t(nibs << 20) >> 28;
        int32_t c3 = int32_t(nibs << 16) >> 28;
        int32_t wp = pack4_s8(c0, c1, c2, c3);
        idot = ptx_dp4a_s32(wp, xrot_q8_4[g], idot);
    }
    return idot;
}

// ----------------------------------------------------------------------------
// Kernel 1 (G-ALIGN-3 Exact FP32): Fused A_16 Block-H4 + Rank-4 Tangent Lane
//   - Single HBM load of x into warp registers -> x_rot = 0.5 * H_4(x) ONCE
//   - Feeds BOTH A_16 LOP3+POPC bulk AND A_rot @ x_rot tangent lane in 1 launch
//   - SMEM = 4,176 B (<= 20,480 B), 0 B stack, 0 B spills
// ----------------------------------------------------------------------------

__global__ __launch_bounds__(128, 4)
void silinative_a16_h4_lora4_fp32_gemv_sm86(
    const float* __restrict__ x_in,
    const uint64_t* __restrict__ w_packed_u64,
    const __half* __restrict__ w_scales_f16,
    const float4* __restrict__ a_rot_f4,   // [4, in_dim / 4]
    const float4* __restrict__ b_f4,       // [out_dim]
    float* __restrict__ y_out,
    HoloSphereRazorCanary64* host_canary,
    float lora_alpha,
    int out_dim,
    int in_dim
) {
    __shared__ float4 smem_x_rot4[TILE_K_F4]; // 4,096 B
    __shared__ float4 smem_u_warp[4];         // 64 B
    __shared__ float4 smem_u;                 // 16 B
    // Total SMEM: 4,176 B <= 20,480 B

    const int tid        = threadIdx.x;
    const int warp_id    = tid >> 5;
    const int lane       = tid & 31;
    const int hw_in_cta  = tid >> 4;
    const int hlane      = tid & 15;
    const int row        = blockIdx.x * 8 + hw_in_cta;
    const bool active_row = (row < out_dim);

    const int n_grp32_total = in_dim >> 5;
    const uint64_t* row_u64 = active_row ? (w_packed_u64 + int64_t(row) * int64_t(n_grp32_total * 2)) : nullptr;
    const __half*   row_sc  = active_row ? (w_scales_f16 + int64_t(row) * int64_t(n_grp32_total)) : nullptr;
    const float4* x_g4 = reinterpret_cast<const float4*>(x_in);
    const int in_f4 = in_dim >> 2;

    float acc_bulk = 0.0f;
    float u0 = 0.0f, u1 = 0.0f, u2 = 0.0f, u3 = 0.0f;

    #pragma unroll 1
    for (int tile_base = 0; tile_base < in_dim; tile_base += TILE_K) {
        const int rem_elems = in_dim - tile_base;
        const int tile_elems = (rem_elems < TILE_K) ? rem_elems : TILE_K;
        const int tile_f4 = tile_elems >> 2;
        const int tile_base_f4 = tile_base >> 2;
        const int tile_base_g32 = tile_base >> 5;
        const int tile_g32 = tile_elems >> 5;

        // 1. Single HBM read of x -> compute x_rot = 0.5 * H_4(x) ONCE in registers
        for (int i = tid; i < tile_f4; i += 128) {
            float4 xv = __ldg(&x_g4[tile_base_f4 + i]);
            float s01 = xv.x + xv.y;
            float d01 = xv.x - xv.y;
            float s23 = xv.z + xv.w;
            float d23 = xv.z - xv.w;
            smem_x_rot4[i] = make_float4(
                0.5f * (s01 + s23),
                0.5f * (d01 + d23),
                0.5f * (s01 - s23),
                0.5f * (d01 - d23)
            );
        }
        __syncthreads();

        // 2. Tangent Lane (r = 4) consumes smem_x_rot4 with ZERO extra HBM reads of x
        for (int i = tid; i < tile_f4; i += 128) {
            float4 xr = smem_x_rot4[i];
            int k4 = tile_base_f4 + i;
            float4 a0 = __ldg(&a_rot_f4[0 * in_f4 + k4]);
            float4 a1 = __ldg(&a_rot_f4[1 * in_f4 + k4]);
            float4 a2 = __ldg(&a_rot_f4[2 * in_f4 + k4]);
            float4 a3 = __ldg(&a_rot_f4[3 * in_f4 + k4]);
            u0 = fmaf(a0.x, xr.x, fmaf(a0.y, xr.y, fmaf(a0.z, xr.z, fmaf(a0.w, xr.w, u0))));
            u1 = fmaf(a1.x, xr.x, fmaf(a1.y, xr.y, fmaf(a1.z, xr.z, fmaf(a1.w, xr.w, u1))));
            u2 = fmaf(a2.x, xr.x, fmaf(a2.y, xr.y, fmaf(a2.z, xr.z, fmaf(a2.w, xr.w, u2))));
            u3 = fmaf(a3.x, xr.x, fmaf(a3.y, xr.y, fmaf(a3.z, xr.z, fmaf(a3.w, xr.w, u3))));
        }

        // 3. Bulk A_16 LOP3+POPC SECDED + Nibble Dot consumes same smem_x_rot4
        const int n_iters = (tile_g32 + 15) >> 4;
        #pragma unroll 1
        for (int it = 0; it < n_iters; ++it) {
            int g_local = it * 16 + hlane;
            bool valid_g = active_row && (g_local < tile_g32);
            int g_glob = tile_base_g32 + g_local;

            uint64_t w0 = 0ULL, w1 = 0ULL;
            float sc = 0.0f;
            uint32_t syn0 = 0u, syn1 = 0u;
            if (valid_g) {
                w0 = __ldg(&row_u64[2 * g_glob + 0]);
                w1 = __ldg(&row_u64[2 * g_glob + 1]);
                sc = __half2float(__ldg(&row_sc[g_glob]));
                syn0 = a16_secded_lop3_popc_syndrome(w0);
                syn1 = a16_secded_lop3_popc_syndrome(w1);
            }
            uint32_t any = __ballot_sync(0xFFFFFFFFu, (syn0 | syn1) != 0u);
            if (__builtin_expect(any != 0u, 0)) {
                uint32_t l_sec = 0u, l_ded = 0u, diag = 0u;
                if (syn0 != 0u) {
                    if (syn0 & 1u) {
                        uint32_t j = (syn0 >> 1) & 15u;
                        w0 ^= (1ULL << (j * 4u));
                        l_sec = 1u;
                        diag = syn0 & 0x1Fu;
                    } else {
                        l_ded = 1u;
                        diag = (1u << 5) | (syn0 & 0x1Fu);
                    }
                }
                if (syn1 != 0u) {
                    if (syn1 & 1u) {
                        uint32_t j = (syn1 >> 1) & 15u;
                        w1 ^= (1ULL << (j * 4u));
                        l_sec = 1u;
                        if (diag == 0u) diag = (1u << 8) | (syn1 & 0x1Fu);
                    } else {
                        l_ded = 1u;
                        diag = (1u << 8) | (1u << 5) | (syn1 & 0x1Fu);
                    }
                }
                razor_canary_emit_sys(host_canary, l_sec, l_ded, diag, lane);
            }
            if (valid_g) {
                float dot32 = a16_nibble_dot16_xrot(w0, smem_x_rot4 + g_local * 8 + 0)
                            + a16_nibble_dot16_xrot(w1, smem_x_rot4 + g_local * 8 + 4);
                acc_bulk = fmaf(dot32, sc, acc_bulk);
            }
        }
        __syncthreads();
    }

    // Reduce u[0..3] across CTA (4 warps) and bulk accumulator across half-warps
    u0 = warp_sum_32(u0);
    u1 = warp_sum_32(u1);
    u2 = warp_sum_32(u2);
    u3 = warp_sum_32(u3);
    if (lane == 0) {
        smem_u_warp[warp_id] = make_float4(u0, u1, u2, u3);
    }
    #pragma unroll
    for (int mask = 8; mask >= 1; mask >>= 1) {
        acc_bulk += __shfl_xor_sync(0xFFFFFFFFu, acc_bulk, mask);
    }
    __syncthreads();

    if (tid == 0) {
        float4 s0 = smem_u_warp[0];
        float4 s1 = smem_u_warp[1];
        float4 s2 = smem_u_warp[2];
        float4 s3 = smem_u_warp[3];
        smem_u = make_float4(
            s0.x + s1.x + s2.x + s3.x,
            s0.y + s1.y + s2.y + s3.y,
            s0.z + s1.z + s2.z + s3.z,
            s0.w + s1.w + s2.w + s3.w
        );
    }
    __syncthreads();

    if (active_row && hlane == 0) {
        float4 uv = smem_u;
        float4 bv = __ldg(&b_f4[row]);
        float tangent = fmaf(bv.x, uv.x, fmaf(bv.y, uv.y, fmaf(bv.z, uv.z, bv.w * uv.w)));
        y_out[row] = fmaf(lora_alpha, tangent, acc_bulk);
    }
}

// ----------------------------------------------------------------------------
// Kernel 1B (G-ALIGN-3 dp4a.s32.s32): Shared H_4 Frame + Per-32 INT8 dp4a
//   - Computes x_rot = 0.5 * H_4(x) ONCE in registers, quantizes to s8 in SMEM
//   - Runs A_16 LOP3+POPC + dp4a.s32.s32 bulk AND FP32 A_rot @ x_rot tangent
//   - SMEM = 5,328 B (<= 20,480 B), 0 B stack, 0 B spills
// ----------------------------------------------------------------------------

__global__ __launch_bounds__(128, 4)
void silinative_a16_h4_lora4_dp4a_gemv_sm86(
    const float* __restrict__ x_in,
    const uint64_t* __restrict__ w_packed_u64,
    const __half* __restrict__ w_scales_f16,
    const float4* __restrict__ a_rot_f4,
    const float4* __restrict__ b_f4,
    float* __restrict__ y_out,
    HoloSphereRazorCanary64* host_canary,
    float lora_alpha,
    int out_dim,
    int in_dim
) {
    __shared__ float4  smem_x_rot4[TILE_K_F4]; // 4,096 B
    __shared__ int32_t smem_x_q8[TILE_K_F4];   // 1,024 B (4x int8 packed per word)
    __shared__ float   smem_x_sc[TILE_K_G32];  // 128 B
    __shared__ float4  smem_u_warp[4];         // 64 B
    __shared__ float4  smem_u;                 // 16 B
    // Total SMEM: 5,328 B <= 20,480 B

    const int tid        = threadIdx.x;
    const int warp_id    = tid >> 5;
    const int lane       = tid & 31;
    const int hw_in_cta  = tid >> 4;
    const int hlane      = tid & 15;
    const int row        = blockIdx.x * 8 + hw_in_cta;
    const bool active_row = (row < out_dim);

    const int n_grp32_total = in_dim >> 5;
    const uint64_t* row_u64 = active_row ? (w_packed_u64 + int64_t(row) * int64_t(n_grp32_total * 2)) : nullptr;
    const __half*   row_sc  = active_row ? (w_scales_f16 + int64_t(row) * int64_t(n_grp32_total)) : nullptr;
    const float4* x_g4 = reinterpret_cast<const float4*>(x_in);
    const int in_f4 = in_dim >> 2;

    float acc_bulk = 0.0f;
    float u0 = 0.0f, u1 = 0.0f, u2 = 0.0f, u3 = 0.0f;

    #pragma unroll 1
    for (int tile_base = 0; tile_base < in_dim; tile_base += TILE_K) {
        const int rem_elems = in_dim - tile_base;
        const int tile_elems = (rem_elems < TILE_K) ? rem_elems : TILE_K;
        const int tile_f4 = tile_elems >> 2;
        const int tile_base_f4 = tile_base >> 2;
        const int tile_base_g32 = tile_base >> 5;
        const int tile_g32 = tile_elems >> 5;

        // 1. Single HBM load of x -> H_4 butterfly + per-32 group s8 quant in sub-warp (8 lanes/group)
        for (int i = tid; i < TILE_K_F4; i += 128) {
            bool active_f4 = (i < tile_f4);
            float4 xr = make_float4(0.0f, 0.0f, 0.0f, 0.0f);
            if (active_f4) {
                float4 xv = __ldg(&x_g4[tile_base_f4 + i]);
                float s01 = xv.x + xv.y;
                float d01 = xv.x - xv.y;
                float s23 = xv.z + xv.w;
                float d23 = xv.z - xv.w;
                xr = make_float4(
                    0.5f * (s01 + s23),
                    0.5f * (d01 + d23),
                    0.5f * (s01 - s23),
                    0.5f * (d01 - d23)
                );
                smem_x_rot4[i] = xr;
            }
            float amax = fmaxf(fmaxf(fabsf(xr.x), fabsf(xr.y)), fmaxf(fabsf(xr.z), fabsf(xr.w)));
            #pragma unroll
            for (int mask = 4; mask >= 1; mask >>= 1) {
                amax = fmaxf(amax, __shfl_xor_sync(0xFFFFFFFFu, amax, mask));
            }
            float sc = (amax > 1.0e-12f) ? (amax * (1.0f / 127.0f)) : 1.0e-12f;
            float inv_sc = 1.0f / sc;
            if (active_f4) {
                int32_t q0 = __float2int_rn(fminf(127.0f, fmaxf(-127.0f, xr.x * inv_sc)));
                int32_t q1 = __float2int_rn(fminf(127.0f, fmaxf(-127.0f, xr.y * inv_sc)));
                int32_t q2 = __float2int_rn(fminf(127.0f, fmaxf(-127.0f, xr.z * inv_sc)));
                int32_t q3 = __float2int_rn(fminf(127.0f, fmaxf(-127.0f, xr.w * inv_sc)));
                smem_x_q8[i] = pack4_s8(q0, q1, q2, q3);
                if ((i & 7) == 0) {
                    smem_x_sc[i >> 3] = sc;
                }
            }
        }
        __syncthreads();

        // 2. Tangent Lane (r = 4) consumes smem_x_rot4
        for (int i = tid; i < tile_f4; i += 128) {
            float4 xr = smem_x_rot4[i];
            int k4 = tile_base_f4 + i;
            float4 a0 = __ldg(&a_rot_f4[0 * in_f4 + k4]);
            float4 a1 = __ldg(&a_rot_f4[1 * in_f4 + k4]);
            float4 a2 = __ldg(&a_rot_f4[2 * in_f4 + k4]);
            float4 a3 = __ldg(&a_rot_f4[3 * in_f4 + k4]);
            u0 = fmaf(a0.x, xr.x, fmaf(a0.y, xr.y, fmaf(a0.z, xr.z, fmaf(a0.w, xr.w, u0))));
            u1 = fmaf(a1.x, xr.x, fmaf(a1.y, xr.y, fmaf(a1.z, xr.z, fmaf(a1.w, xr.w, u1))));
            u2 = fmaf(a2.x, xr.x, fmaf(a2.y, xr.y, fmaf(a2.z, xr.z, fmaf(a2.w, xr.w, u2))));
            u3 = fmaf(a3.x, xr.x, fmaf(a3.y, xr.y, fmaf(a3.z, xr.z, fmaf(a3.w, xr.w, u3))));
        }

        // 3. Bulk A_16 LOP3+POPC SECDED + PTX dp4a.s32.s32 consumes smem_x_q8
        const int n_iters = (tile_g32 + 15) >> 4;
        #pragma unroll 1
        for (int it = 0; it < n_iters; ++it) {
            int g_local = it * 16 + hlane;
            bool valid_g = active_row && (g_local < tile_g32);
            int g_glob = tile_base_g32 + g_local;

            uint64_t w0 = 0ULL, w1 = 0ULL;
            float sc = 0.0f;
            uint32_t syn0 = 0u, syn1 = 0u;
            if (valid_g) {
                w0 = __ldg(&row_u64[2 * g_glob + 0]);
                w1 = __ldg(&row_u64[2 * g_glob + 1]);
                sc = __half2float(__ldg(&row_sc[g_glob])) * smem_x_sc[g_local];
                syn0 = a16_secded_lop3_popc_syndrome(w0);
                syn1 = a16_secded_lop3_popc_syndrome(w1);
            }
            uint32_t any = __ballot_sync(0xFFFFFFFFu, (syn0 | syn1) != 0u);
            if (__builtin_expect(any != 0u, 0)) {
                uint32_t l_sec = 0u, l_ded = 0u, diag = 0u;
                if (syn0 != 0u) {
                    if (syn0 & 1u) {
                        w0 ^= (1ULL << (((syn0 >> 1) & 15u) * 4u));
                        l_sec = 1u;
                        diag = syn0 & 0x1Fu;
                    } else {
                        l_ded = 1u;
                        diag = (1u << 5) | (syn0 & 0x1Fu);
                    }
                }
                if (syn1 != 0u) {
                    if (syn1 & 1u) {
                        w1 ^= (1ULL << (((syn1 >> 1) & 15u) * 4u));
                        l_sec = 1u;
                        if (diag == 0u) diag = (1u << 8) | (syn1 & 0x1Fu);
                    } else {
                        l_ded = 1u;
                        diag = (1u << 8) | (1u << 5) | (syn1 & 0x1Fu);
                    }
                }
                razor_canary_emit_sys(host_canary, l_sec, l_ded, diag, lane);
            }
            if (valid_g) {
                int32_t idot32 = a16_nibble_dp4a16_xrot(w0, smem_x_q8 + g_local * 8 + 0)
                               + a16_nibble_dp4a16_xrot(w1, smem_x_q8 + g_local * 8 + 4);
                acc_bulk = fmaf(float(idot32), sc, acc_bulk);
            }
        }
        __syncthreads();
    }

    u0 = warp_sum_32(u0);
    u1 = warp_sum_32(u1);
    u2 = warp_sum_32(u2);
    u3 = warp_sum_32(u3);
    if (lane == 0) smem_u_warp[warp_id] = make_float4(u0, u1, u2, u3);
    #pragma unroll
    for (int mask = 8; mask >= 1; mask >>= 1) {
        acc_bulk += __shfl_xor_sync(0xFFFFFFFFu, acc_bulk, mask);
    }
    __syncthreads();

    if (tid == 0) {
        float4 s0 = smem_u_warp[0], s1 = smem_u_warp[1], s2 = smem_u_warp[2], s3 = smem_u_warp[3];
        smem_u = make_float4(
            s0.x + s1.x + s2.x + s3.x,
            s0.y + s1.y + s2.y + s3.y,
            s0.z + s1.z + s2.z + s3.z,
            s0.w + s1.w + s2.w + s3.w
        );
    }
    __syncthreads();

    if (active_row && hlane == 0) {
        float4 uv = smem_u;
        float4 bv = __ldg(&b_f4[row]);
        float tangent = fmaf(bv.x, uv.x, fmaf(bv.y, uv.y, fmaf(bv.z, uv.z, bv.w * uv.w)));
        y_out[row] = fmaf(lora_alpha, tangent, acc_bulk);
    }
}

// ----------------------------------------------------------------------------
// Kernel 2 (G-ALIGN-2): Manifold-Aligned Skew-Symmetric Cayley-Woodbury r=4
//   - Omega = B A^T - A B^T = U V^T, U = [B, -A], V = [A, B]
//   - y = (I - 0.5 Omega)^{-1} (I + 0.5 Omega) x = x + U c, where
//     (I_8 - 0.5 V^T U) c = V^T x
//   - Solved via exact 8x8 partial-pivoted Gauss-Jordan in 288 B SMEM!
//   - Preserves ||y||_2 == ||x||_2 identically (0 radial turbulence)
// ----------------------------------------------------------------------------

__global__ __launch_bounds__(256, 2)
void silinative_cayley_woodbury_r4_sm86(
    const float* __restrict__ x_in,   // [d_model]
    const float4* __restrict__ a_f4,  // [d_model] float4s: (A[i,0..3])
    const float4* __restrict__ b_f4,  // [d_model] float4s: (B[i,0..3])
    float* __restrict__ y_out,        // [d_model]
    float alpha_scale,                // continuous scale applied to A, B -> alpha*Omega
    int d_model                       // multiple of 4 (or arbitrary)
) {
    __shared__ float smem_M[8][9]; // 288 B: [M | z]
    // Total SMEM: 288 B <= 20,480 B

    const int tid     = threadIdx.x;
    const int warp_id = tid >> 5; // 0..7 -> row w of M = I_8 - 0.5 V^T U and z_w = V_w^T x
    const int lane    = tid & 31;

    float m0 = 0.0f, m1 = 0.0f, m2 = 0.0f, m3 = 0.0f;
    float m4 = 0.0f, m5 = 0.0f, m6 = 0.0f, m7 = 0.0f;
    float zi = 0.0f;

    // 8 warps compute rows 0..7 of V^T U and V^T x independently in registers
    for (int i = lane; i < d_model; i += 32) {
        float4 av = __ldg(&a_f4[i]);
        float4 bv = __ldg(&b_f4[i]);
        float  xi = __ldg(&x_in[i]);

        // Select v_w = V[i, warp_id] with V = [alpha*A, alpha*B] (skew-symmetric scaling via alpha on U)
        float vw = 0.0f;
        if (warp_id == 0) vw = av.x;
        else if (warp_id == 1) vw = av.y;
        else if (warp_id == 2) vw = av.z;
        else if (warp_id == 3) vw = av.w;
        else if (warp_id == 4) vw = bv.x;
        else if (warp_id == 5) vw = bv.y;
        else if (warp_id == 6) vw = bv.z;
        else vw = bv.w;

        // U = alpha_scale * [B, -A]
        m0 = fmaf(vw, bv.x, m0);
        m1 = fmaf(vw, bv.y, m1);
        m2 = fmaf(vw, bv.z, m2);
        m3 = fmaf(vw, bv.w, m3);
        m4 = fmaf(vw, -av.x, m4);
        m5 = fmaf(vw, -av.y, m5);
        m6 = fmaf(vw, -av.z, m6);
        m7 = fmaf(vw, -av.w, m7);
        zi = fmaf(vw, xi, zi);
    }

    m0 = warp_sum_32(m0); m1 = warp_sum_32(m1); m2 = warp_sum_32(m2); m3 = warp_sum_32(m3);
    m4 = warp_sum_32(m4); m5 = warp_sum_32(m5); m6 = warp_sum_32(m6); m7 = warp_sum_32(m7);
    zi = warp_sum_32(zi);

    if (lane == 0) {
        const float half_s = 0.5f * alpha_scale;
        smem_M[warp_id][0] = ((warp_id == 0) ? 1.0f : 0.0f) - half_s * m0;
        smem_M[warp_id][1] = ((warp_id == 1) ? 1.0f : 0.0f) - half_s * m1;
        smem_M[warp_id][2] = ((warp_id == 2) ? 1.0f : 0.0f) - half_s * m2;
        smem_M[warp_id][3] = ((warp_id == 3) ? 1.0f : 0.0f) - half_s * m3;
        smem_M[warp_id][4] = ((warp_id == 4) ? 1.0f : 0.0f) - half_s * m4;
        smem_M[warp_id][5] = ((warp_id == 5) ? 1.0f : 0.0f) - half_s * m5;
        smem_M[warp_id][6] = ((warp_id == 6) ? 1.0f : 0.0f) - half_s * m6;
        smem_M[warp_id][7] = ((warp_id == 7) ? 1.0f : 0.0f) - half_s * m7;
        smem_M[warp_id][8] = zi;
    }
    __syncthreads();

    // Warp 0 solves 8x8 system M c = z with partial pivoting (det(M) >= 1 always!)
    if (warp_id == 0) {
        #pragma unroll 1
        for (int col = 0; col < WOODBURY_DIM; ++col) {
            float best_val = (lane >= col && lane < WOODBURY_DIM) ? fabsf(smem_M[lane][col]) : -1.0f;
            int   best_row = lane;
            #pragma unroll
            for (int mask = 4; mask >= 1; mask >>= 1) {
                float ov = __shfl_xor_sync(0xFFFFFFFFu, best_val, mask);
                int   orow = __shfl_xor_sync(0xFFFFFFFFu, best_row, mask);
                bool  take = (ov > best_val) || ((ov == best_val) && (orow < best_row));
                best_val = fmaxf(best_val, ov);
                best_row = take ? orow : best_row;
            }
            int piv = __shfl_sync(0xFFFFFFFFu, best_row, 0);
            if (piv != col && lane < 9) {
                float tmp = smem_M[col][lane];
                smem_M[col][lane] = smem_M[piv][lane];
                smem_M[piv][lane] = tmp;
            }
            __syncwarp();

            float piv_val = smem_M[col][col];
            float inv_piv = 1.0f / piv_val;
            if (lane < 9) {
                smem_M[col][lane] *= inv_piv;
            }
            __syncwarp();

            #pragma unroll
            for (int r = 0; r < WOODBURY_DIM; ++r) {
                if (r != col) {
                    float factor = smem_M[r][col];
                    __syncwarp();
                    if (lane < 9) {
                        smem_M[r][lane] = fmaf(-factor, smem_M[col][lane], smem_M[r][lane]);
                    }
                    __syncwarp();
                } else {
                    __syncwarp();
                    __syncwarp();
                }
            }
        }
    }
    __syncthreads();

    // Apply y = x + alpha_scale * U c, U = [B, -A]
    const float c0 = smem_M[0][8] * alpha_scale;
    const float c1 = smem_M[1][8] * alpha_scale;
    const float c2 = smem_M[2][8] * alpha_scale;
    const float c3 = smem_M[3][8] * alpha_scale;
    const float c4 = smem_M[4][8] * alpha_scale;
    const float c5 = smem_M[5][8] * alpha_scale;
    const float c6 = smem_M[6][8] * alpha_scale;
    const float c7 = smem_M[7][8] * alpha_scale;

    for (int i = tid; i < d_model; i += 256) {
        float4 av = __ldg(&a_f4[i]);
        float4 bv = __ldg(&b_f4[i]);
        float delta = fmaf(bv.x, c0, fmaf(bv.y, c1, fmaf(bv.z, c2, bv.w * c3)))
                    - fmaf(av.x, c4, fmaf(av.y, c5, fmaf(av.z, c6, av.w * c7)));
        y_out[i] = x_in[i] + delta;
    }
}

// ----------------------------------------------------------------------------
// Kernel 3: Sphere-Native Cayley-SU(2) Laminar Transport + S_fast State Step
//   - Identical laminar invariant as HoloSphere-V4 (Re_sil = 0/1, 8.87x E_BB cut)
//   - SMEM = 2,112 B <= 20,480 B, 0 B stack, 0 B spills
// ----------------------------------------------------------------------------

__global__ __launch_bounds__(512, 1)
void silinative_cayley_su2_sfast_step_sm86(
    const float* __restrict__ h_gen,
    const float3* __restrict__ raw_w_su2,
    const float* __restrict__ omega_scale,
    const float* __restrict__ W_q_fast,
    float* __restrict__ S_fast_io,
    float4* __restrict__ U_state_io,
    float* __restrict__ y_cell_out,
    float cayley_t,
    float gamma,
    float eta,
    float eps,
    int n_heads
) {
    __shared__ float smem_xt[16][33]; // 2,112 B

    const int tid     = threadIdx.x;
    const int warp_id = tid >> 5;
    const int lane    = tid & 31;
    if (warp_id >= n_heads) return;

    const int spin_id = lane >> 2;
    const int base    = spin_id << 2;
    const int lmod4   = lane & 3;
    const int sp_glob = warp_id * 8 + spin_id;

    float3 rw = raw_w_su2[sp_glob];
    float  sc = omega_scale[sp_glob];
    float3 ws = make_float3(rw.x * sc, rw.y * sc, rw.z * sc);
    float  n2 = fmaf(ws.x, ws.x, fmaf(ws.y, ws.y, ws.z * ws.z));
    float  cl = 8.0f * rsqrtf(64.0f + n2);
    ws = make_float3(ws.x * cl, ws.y * cl, ws.z * cl);

    float4 U_cur = U_state_io[sp_glob];
    U_cur = quat_unit_norm(quat_mul(cayley_su2(ws), U_cur));
    if (lmod4 == 0) U_state_io[sp_glob] = U_cur;

    float  x_i = h_gen[tid];
    float4 xs  = gather_spinor4(x_i, base);
    float  xt  = select_lane4(quat_mul(quat_conj(U_cur), xs), lmod4);
    smem_xt[warp_id][lane] = xt;
    __syncwarp();

    const float* Wh = W_q_fast  + warp_id * 1024 + lane * 32;
    float*       Sh = S_fast_io + warp_id * 1024 + lane * 32;
    float z_slow = 0.0f;
    float s_pred = 0.0f;
    #pragma unroll
    for (int c = 0; c < 32; ++c) {
        float xtc = smem_xt[warp_id][c];
        z_slow = fmaf(__ldg(&Wh[c]), xtc, z_slow);
        s_pred = fmaf(Sh[c], xtc, s_pred);
    }

    float t2    = cayley_t * cayley_t;
    float inv_t = 1.0f / (1.0f + t2);
    float c_st  = (1.0f - t2) * inv_t;
    float s_st  = (2.0f * cayley_t) * inv_t;

    float z_i   = z_slow + s_pred;
    float v_i   = z_i - warp_sum_32(z_i * x_i) * x_i;
    float v_inv = rsqrtf(warp_sum_32(v_i * v_i) + eps);
    float y_i   = fmaf(c_st, x_i, s_st * (v_i * v_inv));
    y_cell_out[tid] = y_i;

    float er = eta * (y_i - s_pred);
    #pragma unroll
    for (int c = 0; c < 32; ++c) {
        Sh[c] = fmaf(gamma, Sh[c], er * smem_xt[warp_id][c]);
    }
}

// ----------------------------------------------------------------------------
// Kernel 4: Zero-HBM-Vocab H_256 x bent4 Byte Injection + Depthwise ByteConv4
//   - Maps tok_id in [0, 259] directly onto S^{D-1} with 0 B stored embedding table
//   - SMEM = 128 B <= 20,480 B, 0 B stack, 0 B spills
// ----------------------------------------------------------------------------

__global__ __launch_bounds__(512, 1)
void silinative_inject_byteconv4_sm86(
    const int32_t* __restrict__ tok_id_ptr,
    const float* __restrict__ conv_w,
    float* __restrict__ conv_ring,
    int32_t* __restrict__ conv_pos_io,
    float* __restrict__ x_out,
    int d_model
) {
    __shared__ float smem_sq[32];
    int tid = threadIdx.x;
    if (tid >= d_model) return;

    int tok     = tok_id_ptr[0];
    int t_pos   = conv_pos_io[0];
    int bank    = tid >> 8;
    int d_in256 = tid & 255;
    int lane    = d_in256 & 31;
    int db      = d_in256 ^ ((lane & 7) << 5);
    int b4_raw  = (lane & 3) & ((lane >> 2) & 3);
    int bent4   = (b4_raw ^ (b4_raw >> 1)) & 1;

    int b_u8        = tok & 0xFF;
    int special_tag = (tok >> 8) & 3;
    int b_eff       = (bank >= 2) ? (b_u8 ^ ((0xA5 * (bank - 1)) & 0xFF)) : b_u8;
    float sign_mult = (bank == 1) ? -1.0f : 1.0f;

    int sp_flip = special_tag & ((d_in256 >> 5) & 1);
    int parity  = (__popc(b_eff & db) ^ bent4 ^ sp_flip) & 1;
    const float inv_sqrt32 = 0.17677669529663688f;
    float emb = (parity ? -1.0f : 1.0f) * (inv_sqrt32 * sign_mult);

    conv_ring[(t_pos & 3) * d_model + tid] = emb;

    float c_out = 0.0f;
    #pragma unroll
    for (int tap = 0; tap < 4; ++tap) {
        int age = 3 - tap;
        float v = (t_pos >= age) ? conv_ring[((t_pos - age) & 3) * d_model + tid] : 0.0f;
        c_out = fmaf(__ldg(&conv_w[tid * 4 + tap]), v, c_out);
    }

    float wsum = warp_sum_32(c_out * c_out);
    int warp_id = tid >> 5;
    int n_warps = (d_model + 31) >> 5;
    if ((tid & 31) == 0) smem_sq[warp_id] = wsum;
    __syncthreads();

    if (warp_id == 0) {
        float v = (tid < n_warps) ? smem_sq[tid] : 0.0f;
        float tot_sq = warp_sum_32(v);
        if (tid == 0) {
            smem_sq[0] = rsqrtf(tot_sq + 1e-12f);
            conv_pos_io[0] = t_pos + 1;
        }
    }
    __syncthreads();
    x_out[tid] = c_out * smem_sq[0];
}

// ----------------------------------------------------------------------------
// Host Pure-C++20 PLC Governance & Zero-Malloc Static-Arena CUDA Graph Runtime
// ----------------------------------------------------------------------------

inline WatchdogAction plc_scan_cycle_step(
    SiliNativePlcGovernor& gov,
    int32_t target_q16,
    int32_t err_q16,
    uint32_t elapsed_ns,
    const HoloSphereRazorCanary64* canary_host
) noexcept {
    if (canary_host != nullptr) {
        uint32_t ded = __atomic_load_n(&canary_host->ded_count_u32, __ATOMIC_ACQUIRE);
        if (ded != 0u) {
            gov.safe_halted = true;
            gov.halt_count += 1u;
            return WatchdogAction::SAFE_HALT_DED_ROLLBACK;
        }
    }
    if (elapsed_ns > gov.scan_deadline_ns) {
        gov.safe_halted = true;
        gov.halt_count += 1u;
        return WatchdogAction::SAFE_HALT_DEADLINE_OVERRUN;
    }

    // FT_PIWL conditional anti-windup: freeze integrator on rail saturation against same sign
    const bool sat_hi = (gov.piwl_integ_q16 >= gov.piwl_lim_max_q16) && (err_q16 > 0);
    const bool sat_lo = (gov.piwl_integ_q16 <= gov.piwl_lim_min_q16) && (err_q16 < 0);
    if (!sat_hi && !sat_lo) {
        int64_t next_i = int64_t(gov.piwl_integ_q16) + int64_t(err_q16);
        if (next_i > int64_t(gov.piwl_lim_max_q16)) next_i = int64_t(gov.piwl_lim_max_q16);
        if (next_i < int64_t(gov.piwl_lim_min_q16)) next_i = int64_t(gov.piwl_lim_min_q16);
        gov.piwl_integ_q16 = int32_t(next_i);
    }

    // FT_RMP slew-rate cap
    int32_t diff = target_q16 - gov.current_val_q16;
    if (diff > gov.slew_kr_q16) {
        gov.current_val_q16 += gov.slew_kr_q16;
        return WatchdogAction::RAMP_SLEW_CAPPED;
    }
    if (diff < -gov.slew_kr_q16) {
        gov.current_val_q16 -= gov.slew_kr_q16;
        return WatchdogAction::RAMP_SLEW_CAPPED;
    }
    gov.current_val_q16 = target_q16;
    return WatchdogAction::CONTINUE;
}

struct SiliNativeRuntime {
    uint8_t*                device_slab;
    SiliNativeArenaLayout   layout;
    HoloSphereRazorCanary64* host_canary;
    HoloSphereRazorCanary64* dev_canary;
    cudaStream_t            stream;
    cudaGraph_t             graph;
    cudaGraphExec_t         graph_exec;
    SiliNativePlcGovernor   governor;
    int32_t                 d_model;
    int32_t                 n_heads;
    int32_t                 n_layers;
    int32_t                 d_ff;
    int32_t                 vocab_out;
    bool                    graph_ready;
};

} // namespace silinative_sm86

extern "C" {

size_t silinative_query_arena_slab_bytes(int n_layers, int d_model, int n_heads, int d_ff, int vocab_out) {
    return silinative_sm86::compute_arena_layout(n_layers, d_model, n_heads, d_ff, vocab_out).total_slab_bytes;
}

int silinative_runtime_init(
    silinative_sm86::SiliNativeRuntime* rt,
    int n_layers,
    int d_model,
    int n_heads,
    int d_ff,
    int vocab_out
) {
    if (rt == nullptr) return -1;
    std::memset(rt, 0, sizeof(silinative_sm86::SiliNativeRuntime));
    rt->n_layers  = n_layers;
    rt->d_model   = d_model;
    rt->n_heads   = n_heads;
    rt->d_ff      = d_ff;
    rt->vocab_out = vocab_out;
    rt->layout    = silinative_sm86::compute_arena_layout(n_layers, d_model, n_heads, d_ff, vocab_out);

    rt->governor.slew_kr_q16      = 3 << 16;
    rt->governor.piwl_lim_min_q16 = -(32 << 16);
    rt->governor.piwl_lim_max_q16 = (32 << 16);
    rt->governor.scan_deadline_ns = silinative_sm86::PLC_SCAN_PERIOD_NS;

    cudaError_t err = cudaStreamCreateWithFlags(&rt->stream, cudaStreamNonBlocking);
    if (err != cudaSuccess) return int(err);

    // Single static contiguous slab allocation (0 allocations during decode)
    err = cudaMalloc(&rt->device_slab, rt->layout.total_slab_bytes);
    if (err != cudaSuccess) {
        cudaStreamDestroy(rt->stream);
        rt->stream = nullptr;
        return int(err);
    }
    err = cudaMemsetAsync(rt->device_slab, 0, rt->layout.total_slab_bytes, rt->stream);
    if (err != cudaSuccess) {
        cudaFree(rt->device_slab);
        cudaStreamDestroy(rt->stream);
        rt->device_slab = nullptr;
        rt->stream = nullptr;
        return int(err);
    }

    err = cudaHostAlloc(reinterpret_cast<void**>(&rt->host_canary), sizeof(silinative_sm86::HoloSphereRazorCanary64), cudaHostAllocMapped);
    if (err != cudaSuccess) {
        cudaFree(rt->device_slab);
        cudaStreamDestroy(rt->stream);
        rt->device_slab = nullptr;
        rt->stream = nullptr;
        return int(err);
    }
    std::memset(rt->host_canary, 0, sizeof(silinative_sm86::HoloSphereRazorCanary64));
    err = cudaHostGetDevicePointer(reinterpret_cast<void**>(&rt->dev_canary), rt->host_canary, 0);
    if (err != cudaSuccess) {
        cudaFreeHost(rt->host_canary);
        cudaFree(rt->device_slab);
        cudaStreamDestroy(rt->stream);
        rt->host_canary = nullptr;
        rt->device_slab = nullptr;
        rt->stream = nullptr;
        return int(err);
    }
    return int(cudaStreamSynchronize(rt->stream));
}

void silinative_runtime_destroy(silinative_sm86::SiliNativeRuntime* rt) {
    if (rt == nullptr) return;
    if (rt->graph_exec != nullptr) cudaGraphExecDestroy(rt->graph_exec);
    if (rt->graph != nullptr) cudaGraphDestroy(rt->graph);
    if (rt->host_canary != nullptr) cudaFreeHost(rt->host_canary);
    if (rt->device_slab != nullptr) cudaFree(rt->device_slab);
    if (rt->stream != nullptr) cudaStreamDestroy(rt->stream);
    std::memset(rt, 0, sizeof(silinative_sm86::SiliNativeRuntime));
}

// Zero-malloc CUDA Graph capture for 1 fused SiliNative layer step + byte injection
int silinative_capture_layer_graph(
    silinative_sm86::SiliNativeRuntime* rt,
    const float* conv_w,
    const silinative_sm86::SiliNativeLinearDesc* proj_q_desc,
    const float4* woodbury_a_f4,
    const float4* woodbury_b_f4,
    const float* raw_w_su2,
    const float* omega_scale,
    const float* w_q_fast,
    float cayley_t,
    float gamma,
    float eta,
    float woodbury_alpha
) {
    if (rt == nullptr || !rt->device_slab || !proj_q_desc) return -1;
    uint8_t* slab = rt->device_slab;
    const auto& L = rt->layout;

    auto* tok_in     = reinterpret_cast<int32_t*>(slab + L.off_tok_in_i32);
    auto* conv_ring  = reinterpret_cast<float*>(slab + L.off_conv_ring_f32);
    auto* conv_pos   = reinterpret_cast<int32_t*>(slab + L.off_conv_pos_i32);
    auto* x_cur      = reinterpret_cast<float*>(slab + L.off_x_cur_f32);
    auto* x_tmp      = reinterpret_cast<float*>(slab + L.off_x_tmp_f32);
    auto* s_fast     = reinterpret_cast<float*>(slab + L.off_s_fast_f32);
    auto* u_state    = reinterpret_cast<float4*>(slab + L.off_u_state_f32);
    auto* y_cell     = reinterpret_cast<float*>(slab + L.off_y_cell_f32);

    cudaError_t err = cudaStreamBeginCapture(rt->stream, cudaStreamCaptureModeThreadLocal);
    if (err != cudaSuccess) return int(err);

    silinative_sm86::silinative_inject_byteconv4_sm86<<<1, rt->d_model, 0, rt->stream>>>(
        tok_in, conv_w, conv_ring, conv_pos, x_cur, rt->d_model
    );

    const int blocks_proj = (proj_q_desc->out_dim + 7) / 8;
    silinative_sm86::silinative_a16_h4_lora4_fp32_gemv_sm86<<<blocks_proj, 128, 0, rt->stream>>>(
        x_cur, proj_q_desc->w_packed_u64, proj_q_desc->w_scales_f16,
        proj_q_desc->a_rot_f4, proj_q_desc->b_f4, x_tmp,
        rt->dev_canary, proj_q_desc->lora_alpha, proj_q_desc->out_dim, proj_q_desc->in_dim
    );

    silinative_sm86::silinative_cayley_woodbury_r4_sm86<<<1, 256, 0, rt->stream>>>(
        x_tmp, woodbury_a_f4, woodbury_b_f4, x_cur, woodbury_alpha, rt->d_model
    );

    silinative_sm86::silinative_cayley_su2_sfast_step_sm86<<<1, rt->n_heads * 32, 0, rt->stream>>>(
        x_cur, reinterpret_cast<const float3*>(raw_w_su2), omega_scale,
        w_q_fast, s_fast, u_state, y_cell, cayley_t, gamma, eta, 1.0e-6f, rt->n_heads
    );

    err = cudaStreamEndCapture(rt->stream, &rt->graph);
    if (err != cudaSuccess) return int(err);
    err = cudaGraphInstantiate(&rt->graph_exec, rt->graph, nullptr, nullptr, 0);
    if (err != cudaSuccess) return int(err);
    rt->graph_ready = true;
    return 0;
}

// Strict zero-malloc decode step: 0 cudaMalloc/malloc/new, PLC governed
int silinative_decode_step_zero_malloc(
    silinative_sm86::SiliNativeRuntime* rt,
    int32_t tok_id,
    uint32_t prev_cycle_ns
) {
    if (rt == nullptr || !rt->graph_ready) return -1;
    auto action = silinative_sm86::plc_scan_cycle_step(
        rt->governor, 1 << 16, 0, prev_cycle_ns, rt->host_canary
    );
    if (action == silinative_sm86::WatchdogAction::SAFE_HALT_DED_ROLLBACK ||
        action == silinative_sm86::WatchdogAction::SAFE_HALT_DEADLINE_OVERRUN) {
        return -2;
    }
    auto* d_tok_in = reinterpret_cast<int32_t*>(rt->device_slab + rt->layout.off_tok_in_i32);
    cudaError_t err = cudaMemcpyAsync(d_tok_in, &tok_id, sizeof(int32_t), cudaMemcpyHostToDevice, rt->stream);
    if (err != cudaSuccess) return int(err);
    err = cudaGraphLaunch(rt->graph_exec, rt->stream);
    if (err != cudaSuccess) return int(err);
    return int(cudaStreamSynchronize(rt->stream));
}

int launch_silinative_a16_h4_lora4_fp32_gemv(
    const float* x_in, const uint64_t* w_packed_u64, const void* w_scales_f16,
    const void* a_rot_f4, const void* b_f4, float* y_out, void* host_canary,
    float lora_alpha, int out_dim, int in_dim, cudaStream_t stream
) {
    int blocks = (out_dim + 7) / 8;
    silinative_sm86::silinative_a16_h4_lora4_fp32_gemv_sm86<<<blocks, 128, 0, stream>>>(
        x_in, w_packed_u64, reinterpret_cast<const __half*>(w_scales_f16),
        reinterpret_cast<const float4*>(a_rot_f4), reinterpret_cast<const float4*>(b_f4),
        y_out, reinterpret_cast<silinative_sm86::HoloSphereRazorCanary64*>(host_canary),
        lora_alpha, out_dim, in_dim
    );
    return int(cudaGetLastError());
}

int launch_silinative_a16_h4_lora4_dp4a_gemv(
    const float* x_in, const uint64_t* w_packed_u64, const void* w_scales_f16,
    const void* a_rot_f4, const void* b_f4, float* y_out, void* host_canary,
    float lora_alpha, int out_dim, int in_dim, cudaStream_t stream
) {
    int blocks = (out_dim + 7) / 8;
    silinative_sm86::silinative_a16_h4_lora4_dp4a_gemv_sm86<<<blocks, 128, 0, stream>>>(
        x_in, w_packed_u64, reinterpret_cast<const __half*>(w_scales_f16),
        reinterpret_cast<const float4*>(a_rot_f4), reinterpret_cast<const float4*>(b_f4),
        y_out, reinterpret_cast<silinative_sm86::HoloSphereRazorCanary64*>(host_canary),
        lora_alpha, out_dim, in_dim
    );
    return int(cudaGetLastError());
}

int launch_silinative_cayley_woodbury_r4(
    const float* x_in, const void* a_f4, const void* b_f4,
    float* y_out, float alpha_scale, int d_model, cudaStream_t stream
) {
    silinative_sm86::silinative_cayley_woodbury_r4_sm86<<<1, 256, 0, stream>>>(
        x_in, reinterpret_cast<const float4*>(a_f4), reinterpret_cast<const float4*>(b_f4),
        y_out, alpha_scale, d_model
    );
    return int(cudaGetLastError());
}

} // extern "C"
