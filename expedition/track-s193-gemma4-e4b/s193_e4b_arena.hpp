// SPDX-License-Identifier: Apache-2.0
// Track S193 (EXP-Q90): Gemma-4-E4B-it Bare-Metal Form B Static Arena,
// Sloane Had.16.3 Sign Masks, Hamming(72,64) SECDED, IRIS Watchdog, & NVML Sampler.
// Pure C++20 header (compiles standalone under g++ -std=c++20 AND nvcc -arch=sm_86).

#ifndef S193_E4B_ARENA_HPP
#define S193_E4B_ARENA_HPP

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <dlfcn.h>
#include <thread>
#include <utility>
#include <vector>

namespace s193 {

// ----------------------------------------------------------------------------
// 1. Pinned Gemma-4-E4B-it Text Architectural & Wire Constants
// ----------------------------------------------------------------------------

static constexpr uint32_t SLGB_MAGIC                 = 0x534C4734u;  // "SLG4"
static constexpr uint32_t SLGB_VERSION_V3            = 3u;
static constexpr uint32_t GEMMA4_BOS_TOKEN_ID        = 2u;
static constexpr uint32_t GEMMA4_EOS_TOKEN_ID_0      = 1u;
static constexpr uint32_t GEMMA4_EOS_TOKEN_ID_1      = 106u;
static constexpr uint32_t GEMMA4_PAD_TOKEN_ID        = 0u;
static constexpr uint32_t GEMMA4_VOCAB_SIZE          = 262144u;
static constexpr uint32_t GEMMA4_HIDDEN_SIZE         = 2560u;
static constexpr uint32_t GEMMA4_INTERM_SIZE         = 10240u;       // uniform across all 42 layers
static constexpr uint32_t GEMMA4_NUM_LAYERS          = 42u;
static constexpr uint32_t GEMMA4_NUM_KV_LAYERS       = 24u;          // L0..L23 write KV
static constexpr uint32_t GEMMA4_NUM_KV_SHARED       = 18u;          // L24..L41 reuse L22/L23
static constexpr uint32_t GEMMA4_FIRST_SHARED_LAYER  = 24u;
static constexpr uint32_t GEMMA4_KV_STORE_SLIDING    = 22u;
static constexpr uint32_t GEMMA4_KV_STORE_FULL       = 23u;
static constexpr uint32_t GEMMA4_NUM_ATTN_HEADS      = 8u;
static constexpr uint32_t GEMMA4_NUM_KV_HEADS        = 2u;
static constexpr uint32_t GEMMA4_SLIDING_HEAD_DIM    = 256u;
static constexpr uint32_t GEMMA4_GLOBAL_HEAD_DIM     = 512u;
static constexpr uint32_t GEMMA4_SLIDING_WINDOW      = 512u;
static constexpr uint32_t GEMMA4_PLE_DIM             = 256u;
static constexpr float    GEMMA4_FINAL_SOFTCAP       = 30.0f;
static constexpr float    GEMMA4_RMS_NORM_EPS        = 1.0e-6f;
static constexpr float    GEMMA4_ROPE_THETA_SLIDING  = 10000.0f;
static constexpr float    GEMMA4_ROPE_THETA_FULL     = 1000000.0f;
static constexpr float    GEMMA4_FULL_PARTIAL_ROTARY = 0.25f;
static constexpr uint32_t GEMMA4_FULL_ROTATED_PAIRS  = 64u;

// Linear count: 24 * 9 + 18 * 7 + 1 (per_layer_model_projection) = 343 (+ lm_head_g32 => 344)
static constexpr uint32_t LIVE_LINEAR_COUNT          = 343u;
static constexpr uint32_t DEAD_KV_TENSORS_OMITTED    = 54u;          // 18 * (k_proj, v_proj, k_norm)
static constexpr uint64_t LIVE_LINEAR_PARAMS         = 3972792320ULL;
static constexpr uint32_t NORM_SCALAR_PARAMS_FP32    = 560170u;
static constexpr uint64_t EMBED_TOKENS_PARAMS        = 671088640ULL; // 262144 * 2560
static constexpr uint64_t EMBED_TOKENS_BF16_BYTES    = 1342177280ULL;
static constexpr uint64_t LM_HEAD_SHADOW_G32_BYTES   = 377487360ULL;
static constexpr uint64_t WIRE_BYTES_G32_45BPW       = 2234695680ULL;
static constexpr uint32_t PLE_DMA_BYTES_PER_TOKEN    = 21504u;       // 42 * 256 * 2 B

static constexpr uint64_t PLE_STAGE_BYTES            = 2ULL * 16ULL * static_cast<uint64_t>(PLE_DMA_BYTES_PER_TOKEN);
static constexpr uint64_t ACTIVATION_SCRATCH_BYTES   = 25165824ULL;  // 24 MiB P7 static workspace
static constexpr uint64_t CANARY_TELEMETRY_BYTES     = 65536ULL;
static constexpr uint64_t LOOP_CONTROLLER_BF16_BYTES = 0ULL;         // zero-extra-bulk LoopCD-Hidden path
static constexpr uint64_t WEIGHT_ECC72_BYTES         = 290242560ULL; // (124149760 + 20971520) * 2 B
static constexpr double   MAX_128K_VRAM_MIB          = 5939.2;       // 5.8 GiB ceiling

static constexpr int U4_LOOP_START                   = 32;           // L32..L40 inclusive (9 KV-shared layers)
static constexpr int U4_LOOP_END                     = 40;
static constexpr int WOODBURY_HUB_START              = 18;
static constexpr int WOODBURY_HUB_END                = 23;
static constexpr int WOODBURY_RANK                   = 8;
static constexpr int BATCH_ENVELOPE_MAX              = 16;
static constexpr double RICCATI_RHO_LIMIT            = 0.6180;

// Sloane Had.16.3 row & column negative sign bitmasks (16x16 orthogonal Hadamard * 0.25)
static constexpr uint16_t kHad163RowNegMask[16] = {
    0x0000u, 0xaaaau, 0xccccu, 0x6666u, 0xf0f0u, 0x5a5au, 0x3c3cu, 0x9696u,
    0xff00u, 0x17e8u, 0x8b74u, 0x639cu, 0x2dd2u, 0xc53au, 0x59a6u, 0xb14eu
};
static constexpr uint16_t kHad163ColNegMask[16] = {
    0x0000u, 0xf0aau, 0xccccu, 0xaa66u, 0x3cf0u, 0x665au, 0x963cu, 0x5a96u,
    0xff00u, 0x0faau, 0x33ccu, 0x5566u, 0xc3f0u, 0x995au, 0x693cu, 0xa596u
};

// ----------------------------------------------------------------------------
// 2. IRIS + Hamming(72,64) Canary ABI & Runtime Descriptors
// ----------------------------------------------------------------------------

struct alignas(64) HoloSphereRazorCanary64 {
    uint64_t iris_state;
    uint64_t checksum;
    uint32_t sec_cnt;
    uint32_t ded_cnt;
    uint32_t poisoned;
    uint32_t step_ctr;
    uint32_t u4_passes;
    uint32_t wb_applied;
    uint32_t iris_runtime_crc_u32;
    uint32_t iris_mismatch_count_u32;
    uint32_t last_syndrome_u32;
    uint32_t reserved_u32[3];
};
static_assert(sizeof(HoloSphereRazorCanary64) == 64u, "HoloSphereRazorCanary64 must be 64 B");

enum class WatchdogAction : uint32_t {
    CONTINUE = 0u,
    SAFE_HALT_DED_ROLLBACK = 2u,
    SAFE_HALT_BOS_CONTRACT = 4u,
};

enum LinearId : uint32_t {
    LIN_Q = 0,
    LIN_K = 1,
    LIN_V = 2,
    LIN_O = 3,
    LIN_GATE = 4,
    LIN_UP = 5,
    LIN_DOWN = 6,
    LIN_PLE_GATE = 7,
    LIN_PLE_PROJ = 8,
    LIN_PLE_MODEL_PROJ = 9,
    LIN_LM_HEAD_G32 = 10
};

struct SlgbRuntimeLinearDesc {
    uint32_t layer_idx;
    uint32_t kind;
    uint32_t out_features;
    uint32_t in_features;
    uint64_t offset_u4;
    uint64_t offset_sc;
};
static_assert(sizeof(SlgbRuntimeLinearDesc) == 32u, "SlgbRuntimeLinearDesc must be 32 B");

struct SlgbRuntimeLayerDesc {
    uint32_t layer_idx;
    uint32_t is_full_attn;
    uint32_t is_kv_shared;
    uint32_t kv_slot;
    uint32_t head_dim;
    uint32_t interm_size;
    int32_t sliding_window;
    float layer_scalar;
    uint64_t off_in_nw;
    uint64_t off_qn_w;
    uint64_t off_kn_w;
    uint64_t off_pa_nw;
    uint64_t off_pf_nw;
    uint64_t off_pff_nw;
    uint64_t off_ppl_nw;
    uint32_t lin_q;
    uint32_t lin_k;
    uint32_t lin_v;
    uint32_t lin_o;
    uint32_t lin_gate;
    uint32_t lin_up;
    uint32_t lin_down;
    uint32_t lin_ple_gate;
    uint32_t lin_ple_proj;
    uint32_t pad_;
};
static_assert(sizeof(SlgbRuntimeLayerDesc) == 128u, "SlgbRuntimeLayerDesc must be 128 B");

struct SlgbRuntimeHeader {
    uint32_t magic;
    uint32_t version;
    uint32_t num_layers;
    uint32_t num_kv_layers;
    uint32_t hidden_size;
    uint32_t vocab_size;
    uint32_t ple_dim;
    uint32_t num_linears;       // 343 (+ optional lm_head_g32 => 344)
    uint32_t has_lm_head_g32;
    uint32_t has_lm_head_bf16;
    uint32_t rot_mode;          // 0=Block-H4, 1=Sloane Had.16.3
    uint32_t header_crc32;
    uint64_t total_u4_count;
    uint64_t total_sc_count;
    uint64_t total_norm_f32_count;
    uint64_t total_ecc_count;   // persisted Hamming(72,64) ecc16 count (== total_u4_count)
    float embed_scale;
    float ple_model_proj_scale;
    float ple_input_scale;
    float softcap;
    int32_t guard_dims[4];
    uint32_t loop_start;
    uint32_t loop_end;
    float loopcd_w;
    float tau_sr;
    float tau_cos;
    uint32_t payload_crc32;     // IEEE CRC-32 over all bytes following the 136-byte header
};
static_assert(sizeof(SlgbRuntimeHeader) == 136u, "SlgbRuntimeHeader size check");

constexpr uint64_t align_up_n(uint64_t n, uint64_t align) noexcept {
    return (n + (align - 1ULL)) & ~(align - 1ULL);
}

struct E4BArenaLayout {
    uint32_t t_max;
    bool     with_embed_bf16;
    bool     with_lm_head_shadow;
    bool     bf16_kv;
    uint32_t batch_cap;

    uint64_t off_p1_wire_weights;
    uint64_t sz_p1_wire_weights;
    uint64_t off_p2_embed_bf16;
    uint64_t sz_p2_embed_bf16;
    uint64_t off_p2_lm_shadow;
    uint64_t sz_p2_lm_shadow;
    uint64_t off_p3_norms_f32;
    uint64_t sz_p3_norms_f32;
    uint64_t off_p5_zed_kv_ring;
    uint64_t sz_p5_zed_kv_ring;
    uint64_t off_p6_ple_stage;
    uint64_t sz_p6_ple_stage;
    uint64_t off_p7_act_scratch;
    uint64_t sz_p7_act_scratch;
    uint64_t off_p8_canary_telem;
    uint64_t sz_p8_canary_telem;
    uint64_t total_arena_bytes;
};

constexpr E4BArenaLayout compute_e4b_arena_layout(
    uint32_t t_max,
    uint32_t batch_cap,
    bool bf16_kv,
    bool with_embed_bf16,
    bool with_lm_head_shadow
) noexcept {
    E4BArenaLayout lay{};
    lay.t_max = t_max;
    lay.batch_cap = batch_cap;
    lay.bf16_kv = bf16_kv;
    lay.with_embed_bf16 = with_embed_bf16;
    lay.with_lm_head_shadow = with_lm_head_shadow;

    uint64_t cur = 0ULL;
    lay.off_p1_wire_weights = cur;
    lay.sz_p1_wire_weights = WIRE_BYTES_G32_45BPW;
    cur = align_up_n(cur + lay.sz_p1_wire_weights, 256ULL);

    lay.off_p2_embed_bf16 = cur;
    lay.sz_p2_embed_bf16 = with_embed_bf16 ? EMBED_TOKENS_BF16_BYTES : 0ULL;
    cur = align_up_n(cur + lay.sz_p2_embed_bf16, 256ULL);

    lay.off_p2_lm_shadow = cur;
    lay.sz_p2_lm_shadow = with_lm_head_shadow ? LM_HEAD_SHADOW_G32_BYTES : 0ULL;
    cur = align_up_n(cur + lay.sz_p2_lm_shadow, 256ULL);

    lay.off_p3_norms_f32 = cur;
    lay.sz_p3_norms_f32 = align_up_n(uint64_t(NORM_SCALAR_PARAMS_FP32) * sizeof(float), 256ULL);
    cur = align_up_n(cur + lay.sz_p3_norms_f32, 256ULL);

    lay.off_p5_zed_kv_ring = cur;
    const uint64_t kv_elem = bf16_kv ? 2ULL : 4ULL;
    uint64_t kv_off = 0ULL;
    for (uint32_t l = 0u; l < GEMMA4_FIRST_SHARED_LAYER; ++l) {
        const bool is_full = ((l % 6u) == 5u);
        const uint64_t t_slot = is_full ? uint64_t(t_max) : (uint64_t(t_max) < GEMMA4_SLIDING_WINDOW ? uint64_t(t_max) : uint64_t(GEMMA4_SLIDING_WINDOW));
        const uint64_t hd = is_full ? uint64_t(GEMMA4_GLOBAL_HEAD_DIM) : uint64_t(GEMMA4_SLIDING_HEAD_DIM);
        const uint64_t one = align_up_n(uint64_t(batch_cap) * t_slot * uint64_t(GEMMA4_NUM_KV_HEADS) * hd * kv_elem, 256ULL);
        kv_off += 2ULL * one;
    }
    lay.sz_p5_zed_kv_ring = align_up_n(kv_off, 256ULL);
    cur = align_up_n(cur + lay.sz_p5_zed_kv_ring, 256ULL);

    lay.off_p6_ple_stage = cur;
    lay.sz_p6_ple_stage = PLE_STAGE_BYTES;
    cur = align_up_n(cur + lay.sz_p6_ple_stage, 256ULL);

    lay.off_p7_act_scratch = cur;
    lay.sz_p7_act_scratch = ACTIVATION_SCRATCH_BYTES;
    cur = align_up_n(cur + lay.sz_p7_act_scratch, 256ULL);

    lay.off_p8_canary_telem = cur;
    lay.sz_p8_canary_telem = CANARY_TELEMETRY_BYTES;
    cur += lay.sz_p8_canary_telem;
    lay.total_arena_bytes = cur;
    return lay;
}

static constexpr E4BArenaLayout kArena128K_FormB_G32 = compute_e4b_arena_layout(131072u, 1u, true, false, true);
static constexpr uint64_t kArena128K_WithEcc72_Bytes = kArena128K_FormB_G32.total_arena_bytes + WEIGHT_ECC72_BYTES;
static_assert(
    static_cast<double>(kArena128K_WithEcc72_Bytes) / (1024.0 * 1024.0) <= MAX_128K_VRAM_MIB,
    "Gemma-4-E4B 128K Form B + Hamming(72,64) ECC72 must fit <= 5.8 GiB static VRAM"
);

// ----------------------------------------------------------------------------
// 3. Pure-CPU Reference Primitives (CRC32, 0-ULP Tree, SECDED, IRIS, NVML)
// ----------------------------------------------------------------------------

constexpr std::array<uint32_t, 256> make_crc32_ieee_table() noexcept {
    std::array<uint32_t, 256> tbl{};
    for (uint32_t i = 0u; i < 256u; ++i) {
        uint32_t c = i;
        for (int k = 0; k < 8; ++k) {
            c = (c & 1u) ? ((c >> 1) ^ 0xEDB88320u) : (c >> 1);
        }
        tbl[i] = c;
    }
    return tbl;
}

inline uint32_t crc32_ieee_stream(uint32_t crc_state, const void* data, size_t len) noexcept {
    static constexpr std::array<uint32_t, 256> kCrcTbl = make_crc32_ieee_table();
    const auto* p = reinterpret_cast<const uint8_t*>(data);
    uint32_t crc = crc_state ^ 0xFFFFFFFFu;
    for (size_t i = 0u; i < len; ++i) {
        crc = kCrcTbl[(crc ^ p[i]) & 0xFFu] ^ (crc >> 8);
    }
    return crc ^ 0xFFFFFFFFu;
}

inline uint32_t crc32_ieee(const void* data, size_t len) noexcept {
    return crc32_ieee_stream(0u, data, len);
}

inline uint32_t compute_slgb_v3_header_crc32(const SlgbRuntimeHeader& hdr_in) noexcept {
    SlgbRuntimeHeader hdr = hdr_in;
    hdr.header_crc32 = 0u;
    return crc32_ieee(&hdr, sizeof(hdr));
}

inline float tree_reduce_128_cpu(std::array<float, 128>& tile) noexcept {
    float warps[4];
    for (int w = 0; w < 4; ++w) {
        float lane[32];
        for (int i = 0; i < 32; ++i) lane[i] = tile[static_cast<size_t>(w * 32 + i)];
        for (int stride = 1; stride <= 16; stride <<= 1) {
            float nxt[32];
            for (int i = 0; i < 32; ++i) nxt[i] = lane[i] + lane[i ^ stride];
            for (int i = 0; i < 32; ++i) lane[i] = nxt[i];
        }
        warps[w] = lane[0];
    }
    tile[0] = (warps[0] + warps[1]) + (warps[2] + warps[3]);
    return tile[0];
}

inline uint8_t secded72_encode_cpu(uint64_t w64) noexcept {
    const uint32_t w0 = static_cast<uint32_t>(w64);
    const uint32_t w1 = static_cast<uint32_t>(w64 >> 32);
    static constexpr uint32_t kLo[7] = {
        0x56aaad5bu, 0x9b33366du, 0xe3c3c78eu, 0x03fc07f0u, 0x03fff800u, 0xfc000000u, 0x00000000u
    };
    static constexpr uint32_t kHi[7] = {
        0xab555555u, 0xcd999999u, 0xf1e1e1e1u, 0x01fe01feu, 0x01fffe00u, 0x01ffffffu, 0xfe000000u
    };
    uint32_t p7 = 0u;
    for (int k = 0; k < 7; ++k) {
        const uint32_t pk = static_cast<uint32_t>(__builtin_popcount(w0 & kLo[k]) + __builtin_popcount(w1 & kHi[k])) & 1u;
        p7 |= (pk << k);
    }
    const uint32_t pall = static_cast<uint32_t>(__builtin_popcount(w0) + __builtin_popcount(w1) + __builtin_popcount(p7)) & 1u;
    return static_cast<uint8_t>(p7 | (pall << 7));
}

inline int secded72_decode_heal_cpu(uint64_t& w64, uint8_t ecc8) noexcept {
    const uint32_t w0 = static_cast<uint32_t>(w64);
    const uint32_t w1 = static_cast<uint32_t>(w64 >> 32);
    static constexpr uint32_t kLo[7] = {
        0x56aaad5bu, 0x9b33366du, 0xe3c3c78eu, 0x03fc07f0u, 0x03fff800u, 0xfc000000u, 0x00000000u
    };
    static constexpr uint32_t kHi[7] = {
        0xab555555u, 0xcd999999u, 0xf1e1e1e1u, 0x01fe01feu, 0x01fffe00u, 0x01ffffffu, 0xfe000000u
    };
    uint32_t syn = static_cast<uint32_t>(ecc8 & 0x7Fu);
    for (int k = 0; k < 7; ++k) {
        const uint32_t pk = static_cast<uint32_t>(__builtin_popcount(w0 & kLo[k]) + __builtin_popcount(w1 & kHi[k])) & 1u;
        syn ^= (pk << k);
    }
    const uint32_t perr = static_cast<uint32_t>(__builtin_popcount(w0) + __builtin_popcount(w1) + __builtin_popcount(ecc8)) & 1u;
    if (syn == 0u && perr == 0u) return 0;
    if (perr == 1u) {
        if (syn == 0u || (syn & (syn - 1u)) == 0u) return 1;
        if (syn > 71u) return 2;
        const uint32_t p2_le = 32u - static_cast<uint32_t>(__builtin_clz(syn));
        const uint32_t bit = syn - 1u - p2_le;
        w64 ^= (1ULL << bit);
        return 1;
    }
    return 2;
}

inline uint64_t iris_mix_u64_cpu(uint64_t s, uint64_t val) noexcept {
    s ^= val + 0x9E3779B97F4A7C15ULL + (s << 6) + (s >> 2);
    s *= 0xBF58476D1CE4E5B9ULL;
    s ^= (s >> 31);
    return s;
}

inline uint64_t iris_hash_host_cpu(const float* h_in, int B, int D) noexcept {
    uint64_t acc = 0ULL;
    const int n = B * D;
    for (int i = 0; i < n; ++i) {
        uint32_t u = 0u;
        std::memcpy(&u, &h_in[i], sizeof(u));
        acc ^= static_cast<uint64_t>(u) * 0x9E3779B97F4A7C15ULL + static_cast<uint64_t>(i);
    }
    return acc;
}

inline uint64_t iris_advance_state_cpu(
    uint64_t st, uint64_t h_hash, uint32_t sec_cnt = 0u, uint32_t ded_cnt = 0u, uint32_t step_ctr = 0u, uint32_t u4_passes = 0u
) noexcept {
    (void)sec_cnt;
    st = iris_mix_u64_cpu(st, h_hash);
    st = iris_mix_u64_cpu(st, static_cast<uint64_t>(ded_cnt));
    st = iris_mix_u64_cpu(st, (static_cast<uint64_t>(step_ctr) << 32) | static_cast<uint64_t>(u4_passes));
    return st;
}

inline uint32_t iris_crc32_fold_cpu(uint64_t st) noexcept {
    return static_cast<uint32_t>(st ^ (st >> 32));
}

inline WatchdogAction evaluate_canary_watchdog(
    const HoloSphereRazorCanary64& canary, uint32_t expected_iris_crc, bool check_iris
) noexcept {
    if (canary.ded_cnt > 0u || canary.poisoned != 0u) return WatchdogAction::SAFE_HALT_DED_ROLLBACK;
    if (check_iris && canary.iris_runtime_crc_u32 != expected_iris_crc) return WatchdogAction::SAFE_HALT_DED_ROLLBACK;
    if (canary.iris_mismatch_count_u32 > 0u) return WatchdogAction::SAFE_HALT_DED_ROLLBACK;
    return WatchdogAction::CONTINUE;
}

inline WatchdogAction record_iris_watchdog_result(
    HoloSphereRazorCanary64& canary, uint32_t expected_iris_crc, bool check_iris
) noexcept {
    if (check_iris && canary.iris_runtime_crc_u32 != expected_iris_crc) {
        ++canary.iris_mismatch_count_u32;
        canary.poisoned = 1u;
        canary.checksum = canary.iris_state ^ static_cast<uint64_t>(canary.poisoned);
    }
    return evaluate_canary_watchdog(canary, expected_iris_crc, check_iris);
}

inline void had16_3_row_mul_cpu(const float* in16, float* out16) noexcept {
    for (int i = 0; i < 16; ++i) {
        const uint16_t m = kHad163RowNegMask[i];
        float acc = 0.0f;
        for (int j = 0; j < 16; ++j) acc += ((m >> j) & 1u) ? -in16[j] : in16[j];
        out16[i] = acc * 0.25f;
    }
}

inline void had16_3_col_mul_cpu(const float* in16, float* out16) noexcept {
    for (int i = 0; i < 16; ++i) {
        const uint16_t m = kHad163ColNegMask[i];
        float acc = 0.0f;
        for (int j = 0; j < 16; ++j) acc += ((m >> j) & 1u) ? -in16[j] : in16[j];
        out16[i] = acc * 0.25f;
    }
}

inline bool invert_8x8_cpu(const float* mat_in, float* mat_out) noexcept {
    double a[8][16]{};
    for (int r = 0; r < 8; ++r) {
        for (int c = 0; c < 8; ++c) {
            a[r][c] = static_cast<double>(mat_in[r * 8 + c]);
            a[r][8 + c] = (r == c) ? 1.0 : 0.0;
        }
    }
    for (int col = 0; col < 8; ++col) {
        int piv = col;
        double best = std::fabs(a[col][col]);
        for (int r = col + 1; r < 8; ++r) {
            const double v = std::fabs(a[r][col]);
            if (v > best) { best = v; piv = r; }
        }
        if (best < 1.0e-12) return false;
        if (piv != col) {
            for (int c = 0; c < 16; ++c) std::swap(a[col][c], a[piv][c]);
        }
        const double inv_p = 1.0 / a[col][col];
        for (int c = 0; c < 16; ++c) a[col][c] *= inv_p;
        for (int r = 0; r < 8; ++r) {
            if (r == col) continue;
            const double f = a[r][col];
            if (f != 0.0) {
                for (int c = 0; c < 16; ++c) a[r][c] -= f * a[col][c];
            }
        }
    }
    for (int r = 0; r < 8; ++r) {
        for (int c = 0; c < 8; ++c) mat_out[r * 8 + c] = static_cast<float>(a[r][8 + c]);
    }
    return true;
}

struct NvmlSampleWindow {
    double avg_power_w = 0.0;
    double energy_j = 0.0;
    double energy_wh = 0.0;
    double duration_s = 0.0;
    double effective_hz = 0.0;
    double peak_temp_c = 0.0;
    uint32_t sample_count = 0u;
    bool valid = false;
};

class NvmlSampler100Hz {
public:
    NvmlSampler100Hz() = default;
    ~NvmlSampler100Hz() { shutdown(); }

    bool init(int gpu_index = 0) {
        if (ready_) return true;
        handle_ = dlopen("libnvidia-ml.so.1", RTLD_LAZY);
        if (!handle_) return false;
        using InitFn = int (*)();
        using ShutFn = int (*)();
        using DevFn = int (*)(unsigned int, void**);
        using PowFn = int (*)(void*, unsigned int*);
        using TmpFn = int (*)(void*, int, unsigned int*);
        fn_init_ = reinterpret_cast<InitFn>(dlsym(handle_, "nvmlInit_v2"));
        fn_shut_ = reinterpret_cast<ShutFn>(dlsym(handle_, "nvmlShutdown"));
        fn_dev_ = reinterpret_cast<DevFn>(dlsym(handle_, "nvmlDeviceGetHandleByIndex_v2"));
        fn_pow_ = reinterpret_cast<PowFn>(dlsym(handle_, "nvmlDeviceGetPowerUsage"));
        fn_tmp_ = reinterpret_cast<TmpFn>(dlsym(handle_, "nvmlDeviceGetTemperature"));
        if (!fn_init_ || !fn_dev_ || !fn_pow_ || !fn_tmp_) return false;
        if (fn_init_() != 0) return false;
        if (fn_dev_(static_cast<unsigned int>(gpu_index), &dev_) != 0 || !dev_) return false;
        ready_ = true;
        return true;
    }

    bool start() {
        if (!ready_ || worker_.joinable()) return false;
        stop_flag_.store(false, std::memory_order_release);
        samples_t_mw_.clear();
        peak_c_ = 0.0;
        t0_ = std::chrono::steady_clock::now();
        worker_ = std::thread([this]() {
            auto next_tick = t0_;
            while (!stop_flag_.load(std::memory_order_acquire)) {
                unsigned int mw = 0, tc = 0;
                const auto now = std::chrono::steady_clock::now();
                const double t_s = std::chrono::duration<double>(now - t0_).count();
                if (fn_pow_(dev_, &mw) == 0 && mw > 0) samples_t_mw_.emplace_back(t_s, mw);
                if (fn_tmp_(dev_, 0, &tc) == 0) peak_c_ = std::max(peak_c_, static_cast<double>(tc));
                next_tick += std::chrono::milliseconds(10);
                const auto after = std::chrono::steady_clock::now();
                if (next_tick <= after) next_tick = after + std::chrono::milliseconds(10);
                std::this_thread::sleep_until(next_tick);
            }
        });
        return true;
    }

    NvmlSampleWindow stop() {
        NvmlSampleWindow out{};
        if (!ready_) return out;
        stop_flag_.store(true, std::memory_order_release);
        if (worker_.joinable()) worker_.join();
        const auto t1 = std::chrono::steady_clock::now();
        out.duration_s = std::chrono::duration<double>(t1 - t0_).count();
        if (samples_t_mw_.empty() || out.duration_s <= 0.0) return out;
        out.sample_count = static_cast<uint32_t>(samples_t_mw_.size());
        out.effective_hz = static_cast<double>(out.sample_count) / out.duration_s;
        out.peak_temp_c = peak_c_;
        if (samples_t_mw_.size() >= 2u) {
            double e_j = 0.0;
            const double first_w = static_cast<double>(samples_t_mw_.front().second) * 1.0e-3;
            const double last_w = static_cast<double>(samples_t_mw_.back().second) * 1.0e-3;
            if (samples_t_mw_.front().first > 0.0) e_j += first_w * samples_t_mw_.front().first;
            for (size_t i = 1u; i < samples_t_mw_.size(); ++i) {
                const double dt = std::max(0.0, samples_t_mw_[i].first - samples_t_mw_[i - 1u].first);
                const double p0 = static_cast<double>(samples_t_mw_[i - 1u].second) * 1.0e-3;
                const double p1 = static_cast<double>(samples_t_mw_[i].second) * 1.0e-3;
                e_j += 0.5 * (p0 + p1) * dt;
            }
            if (out.duration_s > samples_t_mw_.back().first) e_j += last_w * (out.duration_s - samples_t_mw_.back().first);
            out.energy_j = e_j;
            out.avg_power_w = e_j / out.duration_s;
        } else {
            out.avg_power_w = static_cast<double>(samples_t_mw_[0].second) * 1.0e-3;
            out.energy_j = out.avg_power_w * out.duration_s;
        }
        out.energy_wh = out.energy_j / 3600.0;
        out.valid = (out.sample_count >= 10u);
        return out;
    }

    void shutdown() {
        if (worker_.joinable()) {
            stop_flag_.store(true, std::memory_order_release);
            worker_.join();
        }
        if (ready_ && fn_shut_) fn_shut_();
        if (handle_) { dlclose(handle_); handle_ = nullptr; }
        ready_ = false;
    }

private:
    void* handle_ = nullptr;
    void* dev_ = nullptr;
    int (*fn_init_)() = nullptr;
    int (*fn_shut_)() = nullptr;
    int (*fn_dev_)(unsigned int, void**) = nullptr;
    int (*fn_pow_)(void*, unsigned int*) = nullptr;
    int (*fn_tmp_)(void*, int, unsigned int*) = nullptr;
    bool ready_ = false;
    std::atomic<bool> stop_flag_{false};
    std::thread worker_;
    std::vector<std::pair<double, unsigned int>> samples_t_mw_;
    double peak_c_ = 0.0;
    std::chrono::steady_clock::time_point t0_{};
};

}  // namespace s193

#endif  // S193_E4B_ARENA_HPP
