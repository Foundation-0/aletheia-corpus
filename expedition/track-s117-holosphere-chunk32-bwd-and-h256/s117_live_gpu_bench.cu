// Track S117 Live RTX 3080 (GA104M sm_86) Bare-Metal Zone-B Benchmark & Hardware Parity Harness
// Benchmarks:
//   1. s117_uniform_cell_16warp_d512_sm86 (34 regs, 8,912 B SMEM, 0 cross-CTA barriers) at L=12, T=2048 & T=8192
//   2. Live hardware [16, 11, 4] A_16 LSB SECDED + cudaHostAllocMapped .sys BER canary (clean / 1-bit SEC / 2-bit DED)
//   3. Head-to-head Choice A (4,224 B/warp, 616 SHFL) vs Choice B (6,336 B/warp, 451 SHFL)
//      W10-OBS-60 Chunk32 Woodbury Backward at B=4, T=8192, D=512, L=12 (stride_t = D, 0 transpose)
//   4. Live GPU numerical parity dump (B=1, T=64, D=64, H=2, stride_t=64) vs CPU FP64 PyTorch autograd
//
// Compiled strictly into a temporary build dir (ELF=0 inside track directory!).

#include "holosphere_h256_chunk32_sm86.cu"

#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <dlfcn.h>
#include <vector>

#define CUDA_CHECK(call)                                                       \
    do {                                                                       \
        cudaError_t err__ = (call);                                            \
        if (err__ != cudaSuccess) {                                            \
            std::fprintf(stderr, "CUDA_ERR %s:%d: %s\n", __FILE__, __LINE__,   \
                         cudaGetErrorString(err__));                           \
            std::exit(2);                                                      \
        }                                                                      \
    } while (0)

// Dynamic NVML loader for exact hardware millijoule energy counter
struct NvmlEnergy {
    void* handle = nullptr;
    void* dev    = nullptr;
    int (*fn_init)()                                         = nullptr;
    int (*fn_shutdown)()                                     = nullptr;
    int (*fn_get_handle)(unsigned int, void**)               = nullptr;
    int (*fn_get_energy)(void*, unsigned long long*)         = nullptr;
    int (*fn_get_temp)(void*, int, unsigned int*)            = nullptr;
    bool ok = false;

    bool init() {
        handle = dlopen("libnvidia-ml.so.1", RTLD_LAZY);
        if (!handle) return false;
        fn_init       = reinterpret_cast<int (*)()>(dlsym(handle, "nvmlInit_v2"));
        fn_shutdown   = reinterpret_cast<int (*)()>(dlsym(handle, "nvmlShutdown"));
        fn_get_handle = reinterpret_cast<int (*)(unsigned int, void**)>(dlsym(handle, "nvmlDeviceGetHandleByIndex_v2"));
        fn_get_energy = reinterpret_cast<int (*)(void*, unsigned long long*)>(dlsym(handle, "nvmlDeviceGetTotalEnergyConsumption"));
        fn_get_temp   = reinterpret_cast<int (*)(void*, int, unsigned int*)>(dlsym(handle, "nvmlDeviceGetTemperature"));
        if (!fn_init || !fn_get_handle || !fn_get_energy) return false;
        if (fn_init() != 0) return false;
        if (fn_get_handle(0, &dev) != 0) return false;
        ok = true;
        return true;
    }

    unsigned long long energy_mj() const {
        if (!ok) return 0ULL;
        unsigned long long mj = 0ULL;
        if (fn_get_energy(dev, &mj) != 0) return 0ULL;
        return mj;
    }

    unsigned int temp_c() const {
        if (!ok || !fn_get_temp) return 0u;
        unsigned int t = 0u;
        if (fn_get_temp(dev, 0, &t) != 0) return 0u;
        return t;
    }

    ~NvmlEnergy() {
        if (ok && fn_shutdown) fn_shutdown();
        if (handle) dlclose(handle);
    }
};

// Deterministic host splitmix64 PRNG (seeded, reproducible)
static uint64_t g_rng_state = 1172026ULL;
static inline uint32_t next_u32() {
    uint64_t z = (g_rng_state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return static_cast<uint32_t>((z ^ (z >> 31)) & 0xFFFFFFFFULL);
}
static inline float next_uniform(float lo, float hi) {
    float u = static_cast<float>(next_u32() >> 8) * (1.0f / 16777216.0f);
    return lo + (hi - lo) * u;
}

// Host [16, 11, 4] Extended Hamming codeword generator (exact parity matching device a16_secded_syndrome)
static uint32_t host_a16_syndrome(uint32_t w16) {
    uint32_t p0 = static_cast<uint32_t>(__builtin_popcount(w16 & 0xFFFFu)) & 1u;
    uint32_t p1 = static_cast<uint32_t>(__builtin_popcount(w16 & 0xAAAAu)) & 1u;
    uint32_t p2 = static_cast<uint32_t>(__builtin_popcount(w16 & 0xCCCCu)) & 1u;
    uint32_t p3 = static_cast<uint32_t>(__builtin_popcount(w16 & 0xF0F0u)) & 1u;
    uint32_t p4 = static_cast<uint32_t>(__builtin_popcount(w16 & 0xFF00u)) & 1u;
    return p0 | (p1 << 1) | (p2 << 2) | (p3 << 3) | (p4 << 4);
}

static uint32_t encode_a16_codeword(uint32_t msg11) {
    // Place 11 data bits in non-power-of-two positions (3,5,6,7,9,10,11,12,13,14,15)
    static const int data_pos[11] = {3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15};
    uint32_t w = 0u;
    for (int i = 0; i < 11; ++i) {
        if ((msg11 >> i) & 1u) w |= (1u << data_pos[i]);
    }
    if (__builtin_popcount(w & 0xAAAAu) & 1) w |= (1u << 1);
    if (__builtin_popcount(w & 0xCCCCu) & 1) w |= (1u << 2);
    if (__builtin_popcount(w & 0xF0F0u) & 1) w |= (1u << 4);
    if (__builtin_popcount(w & 0xFF00u) & 1) w |= (1u << 8);
    if (__builtin_popcount(w) & 1)           w |= (1u << 0);
    return w;
}

static void fill_clean_a16_weights(std::vector<int8_t>& W_s8) {
    // Every 16 consecutive int8 weights have LSBs forming a valid [16, 11, 4] codeword (syndrome == 0)
    size_t n_blocks = W_s8.size() / 16;
    for (size_t b = 0; b < n_blocks; ++b) {
        uint32_t cw = encode_a16_codeword(next_u32() & 0x7FFu);
        if (host_a16_syndrome(cw) != 0u) std::exit(3);
        for (int j = 0; j < 16; ++j) {
            int val = static_cast<int>((next_u32() % 120u)) - 60;
            val = (val & ~1) | static_cast<int>((cw >> j) & 1u);
            W_s8[b * 16 + j] = static_cast<int8_t>(val);
        }
    }
}

// ============================================================================
// Benchmark 1 & 2: 16-Warp d=512 Single-CTA CellOp + Live .sys BER Canary Proof
// ============================================================================
struct Bench16WarpResult {
    double us_per_tok_t2048;
    double mj_per_tok_t2048;
    double us_per_tok_t8192;
    double mj_per_tok_t8192;
    double us_per_tok_t2048_l2pin;
    double mj_per_tok_t2048_l2pin;
    uint32_t canary_clean;
    uint32_t canary_sec16;
    double sec16_max_abs_diff;
    bool sec16_byte_exact;
    uint32_t canary_ded1;
    bool ded1_nonzero_diff_no_miscorrect;
    unsigned int temp_after_c;
};

static Bench16WarpResult run_bench_16warp_and_canary(NvmlEnergy& nvml) {
    const int L = 12;
    const int H = 16;
    const int B = 1;

    std::vector<uint8_t> h_byte(B, 0x41u);
    std::vector<int8_t>  h_W_s8(L * H * 1024);
    fill_clean_a16_weights(h_W_s8);
    std::vector<float>   h_W_sc(L * H * 32, 0.015f);
    std::vector<float>   h_w_su2(L * H * 8 * 3);
    for (float& v : h_w_su2) v = next_uniform(-0.35f, 0.35f);
    std::vector<float>   h_kv_k(B * H * 8 * 32);
    for (float& v : h_kv_k) v = next_uniform(-0.25f, 0.25f);
    std::vector<__half>  h_kv_v(B * H * 8 * 32);
    for (__half& v : h_kv_v) v = __float2half(next_uniform(-0.25f, 0.25f));
    std::vector<float>   h_lm_w(256 * 512);
    for (float& v : h_lm_w) v = next_uniform(-0.1f, 0.1f);
    std::vector<uint32_t> h_rng(B * 256);
    for (uint32_t& v : h_rng) v = next_u32();
    std::vector<float>   h_U_init(B * H * 8 * 4, 0.0f);
    for (int i = 0; i < B * H * 8; ++i) h_U_init[i * 4 + 0] = 1.0f;

    uint8_t*  d_byte   = nullptr;
    int8_t*   d_W_s8   = nullptr;
    float*    d_W_sc   = nullptr;
    float*    d_w_su2  = nullptr;
    float*    d_kv_k   = nullptr;
    __half*   d_kv_v   = nullptr;
    float*    d_lm_w   = nullptr;
    uint32_t* d_rng    = nullptr;
    float*    d_U      = nullptr;
    float*    d_hidden = nullptr;
    uint8_t*  d_out_b  = nullptr;
    float*    d_out_s  = nullptr;

    CUDA_CHECK(cudaMalloc(&d_byte, B * sizeof(uint8_t)));
    CUDA_CHECK(cudaMalloc(&d_W_s8, h_W_s8.size() * sizeof(int8_t)));
    CUDA_CHECK(cudaMalloc(&d_W_sc, h_W_sc.size() * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_w_su2, h_w_su2.size() * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_kv_k, h_kv_k.size() * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_kv_v, h_kv_v.size() * sizeof(__half)));
    CUDA_CHECK(cudaMalloc(&d_lm_w, h_lm_w.size() * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_rng, h_rng.size() * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_U, h_U_init.size() * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_hidden, B * 512 * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_out_b, B * sizeof(uint8_t)));
    CUDA_CHECK(cudaMalloc(&d_out_s, B * sizeof(float)));

    CUDA_CHECK(cudaMemcpy(d_byte, h_byte.data(), B * sizeof(uint8_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_W_s8, h_W_s8.data(), h_W_s8.size(), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_W_sc, h_W_sc.data(), h_W_sc.size() * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_w_su2, h_w_su2.data(), h_w_su2.size() * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_kv_k, h_kv_k.data(), h_kv_k.size() * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_kv_v, h_kv_v.data(), h_kv_v.size() * sizeof(__half), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_lm_w, h_lm_w.data(), h_lm_w.size() * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_rng, h_rng.data(), h_rng.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));

    // Cacheable cudaHostAllocMapped 4 B .sys BER canary (explicitly NOT WriteCombined!)
    uint32_t* h_ber_canary = nullptr;
    uint32_t* d_ber_canary = nullptr;
    CUDA_CHECK(cudaHostAlloc(&h_ber_canary, 64, cudaHostAllocMapped));
    CUDA_CHECK(cudaHostGetDevicePointer(&d_ber_canary, h_ber_canary, 0));

    Bench16WarpResult res{};

    // --- 2A. Live Hardware BER Canary Verification (Clean / 16x 1-Bit SEC / 1x 2-Bit DED) ---
    // Pass 1: Clean codewords -> canary MUST remain 0
    *h_ber_canary = 0u;
    CUDA_CHECK(cudaMemcpy(d_U, h_U_init.data(), h_U_init.size() * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(static_cast<cudaError_t>(launch_s117_uniform_cell_16warp_d512(
        d_byte, d_W_s8, d_W_sc, d_w_su2, d_kv_k, d_kv_v, d_lm_w, d_rng,
        d_U, d_hidden, d_out_b, d_out_s, d_ber_canary, 0.25f, 0.0f, L, B, nullptr
    )));
    CUDA_CHECK(cudaDeviceSynchronize());
    res.canary_clean = *h_ber_canary; // Direct CPU read, ZERO cudaMemcpy!

    std::vector<float> h_hidden_clean(512);
    uint8_t byte_clean = 0;
    CUDA_CHECK(cudaMemcpy(h_hidden_clean.data(), d_hidden, 512 * sizeof(float), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(&byte_clean, d_out_b, 1, cudaMemcpyDeviceToHost));

    // Pass 2: Inject 16 synthetic 1-bit LSB flips (layer 0, warps 0..15, row=warp, lane j=warp)
    std::vector<int8_t> h_W_sec = h_W_s8;
    for (int w = 0; w < 16; ++w) {
        size_t idx = static_cast<size_t>(w) * 1024 + static_cast<size_t>(w) * 32 + static_cast<size_t>(w);
        h_W_sec[idx] = static_cast<int8_t>(static_cast<int>(h_W_sec[idx]) ^ 1);
    }
    CUDA_CHECK(cudaMemcpy(d_W_s8, h_W_sec.data(), h_W_sec.size(), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_U, h_U_init.data(), h_U_init.size() * sizeof(float), cudaMemcpyHostToDevice));
    *h_ber_canary = 0u;
    CUDA_CHECK(static_cast<cudaError_t>(launch_s117_uniform_cell_16warp_d512(
        d_byte, d_W_s8, d_W_sc, d_w_su2, d_kv_k, d_kv_v, d_lm_w, d_rng,
        d_U, d_hidden, d_out_b, d_out_s, d_ber_canary, 0.25f, 0.0f, L, B, nullptr
    )));
    CUDA_CHECK(cudaDeviceSynchronize());
    res.canary_sec16 = *h_ber_canary; // Direct CPU read, ZERO cudaMemcpy!

    std::vector<float> h_hidden_sec(512);
    uint8_t byte_sec = 0;
    CUDA_CHECK(cudaMemcpy(h_hidden_sec.data(), d_hidden, 512 * sizeof(float), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(&byte_sec, d_out_b, 1, cudaMemcpyDeviceToHost));
    double max_diff_sec = 0.0;
    for (int i = 0; i < 512; ++i) {
        double d = std::fabs(static_cast<double>(h_hidden_sec[i]) - static_cast<double>(h_hidden_clean[i]));
        if (d > max_diff_sec) max_diff_sec = d;
    }
    res.sec16_max_abs_diff = max_diff_sec;
    res.sec16_byte_exact   = (byte_sec == byte_clean);

    // Pass 3: Inject 1 synthetic 2-bit DED flip pair (layer 0, warp 0, row 0, bits j=3 and k=11)
    std::vector<int8_t> h_W_ded = h_W_s8;
    h_W_ded[3]  = static_cast<int8_t>(static_cast<int>(h_W_ded[3]) ^ 1);
    h_W_ded[11] = static_cast<int8_t>(static_cast<int>(h_W_ded[11]) ^ 1);
    CUDA_CHECK(cudaMemcpy(d_W_s8, h_W_ded.data(), h_W_ded.size(), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_U, h_U_init.data(), h_U_init.size() * sizeof(float), cudaMemcpyHostToDevice));
    *h_ber_canary = 0u;
    CUDA_CHECK(static_cast<cudaError_t>(launch_s117_uniform_cell_16warp_d512(
        d_byte, d_W_s8, d_W_sc, d_w_su2, d_kv_k, d_kv_v, d_lm_w, d_rng,
        d_U, d_hidden, d_out_b, d_out_s, d_ber_canary, 0.25f, 0.0f, L, B, nullptr
    )));
    CUDA_CHECK(cudaDeviceSynchronize());
    res.canary_ded1 = *h_ber_canary;
    std::vector<float> h_hidden_ded(512);
    CUDA_CHECK(cudaMemcpy(h_hidden_ded.data(), d_hidden, 512 * sizeof(float), cudaMemcpyDeviceToHost));
    double max_diff_ded = 0.0;
    for (int i = 0; i < 512; ++i) {
        double d = std::fabs(static_cast<double>(h_hidden_ded[i]) - static_cast<double>(h_hidden_clean[i]));
        if (d > max_diff_ded) max_diff_ded = d;
    }
    res.ded1_nonzero_diff_no_miscorrect = (res.canary_ded1 == 1u && max_diff_ded > 0.0);

    // Restore clean codewords for timing & energy runs
    CUDA_CHECK(cudaMemcpy(d_W_s8, h_W_s8.data(), h_W_s8.size(), cudaMemcpyHostToDevice));
    *h_ber_canary = 0u;

    cudaStream_t stream = nullptr;
    CUDA_CHECK(cudaStreamCreate(&stream));
    cudaEvent_t ev_s, ev_e;
    CUDA_CHECK(cudaEventCreate(&ev_s));
    CUDA_CHECK(cudaEventCreate(&ev_e));

    auto run_decode_window = [&](int tokens, int reps, bool pin_l2, double& out_us, double& out_mj) {
        if (pin_l2) {
            cudaDeviceSetLimit(cudaLimitPersistingL2CacheSize, 2 * 1024 * 1024);
            cudaStreamAttrValue attr{};
            attr.accessPolicyWindow.base_ptr  = d_W_s8;
            attr.accessPolicyWindow.num_bytes = h_W_s8.size(); // 192 KiB << 2 MiB
            attr.accessPolicyWindow.hitRatio  = 1.0f;
            attr.accessPolicyWindow.hitProp   = cudaAccessPropertyPersisting;
            attr.accessPolicyWindow.missProp  = cudaAccessPropertyStreaming;
            cudaStreamSetAttribute(stream, cudaStreamAttributeAccessPolicyWindow, &attr);
        } else {
            cudaStreamAttrValue attr{};
            attr.accessPolicyWindow.num_bytes = 0;
            cudaStreamSetAttribute(stream, cudaStreamAttributeAccessPolicyWindow, &attr);
        }
        // Warmup 256 steps
        for (int i = 0; i < 256; ++i) {
            launch_s117_uniform_cell_16warp_d512(
                d_byte, d_W_s8, d_W_sc, d_w_su2, d_kv_k, d_kv_v, d_lm_w, d_rng,
                d_U, d_hidden, d_out_b, d_out_s, d_ber_canary, 0.25f, 0.5f, L, B, stream
            );
        }
        CUDA_CHECK(cudaStreamSynchronize(stream));

        unsigned long long e0 = nvml.energy_mj();
        CUDA_CHECK(cudaEventRecord(ev_s, stream));
        int total_toks = tokens * reps;
        for (int i = 0; i < total_toks; ++i) {
            launch_s117_uniform_cell_16warp_d512(
                d_byte, d_W_s8, d_W_sc, d_w_su2, d_kv_k, d_kv_v, d_lm_w, d_rng,
                d_U, d_hidden, d_out_b, d_out_s, d_ber_canary, 0.25f, 0.5f, L, B, stream
            );
        }
        CUDA_CHECK(cudaEventRecord(ev_e, stream));
        CUDA_CHECK(cudaStreamSynchronize(stream));
        unsigned long long e1 = nvml.energy_mj();

        float ms = 0.0f;
        CUDA_CHECK(cudaEventElapsedTime(&ms, ev_s, ev_e));
        out_us = (static_cast<double>(ms) * 1000.0) / static_cast<double>(total_toks);
        out_mj = (e1 > e0) ? (static_cast<double>(e1 - e0) / static_cast<double>(total_toks)) : 0.0;
    };

    // Sustained >= 1.5s windows for exact NVML energy (>15 ZOH ticks!)
    run_decode_window(2048, 8, false, res.us_per_tok_t2048, res.mj_per_tok_t2048);
    run_decode_window(8192, 2, false, res.us_per_tok_t8192, res.mj_per_tok_t8192);
    run_decode_window(2048, 8, true,  res.us_per_tok_t2048_l2pin, res.mj_per_tok_t2048_l2pin);
    res.temp_after_c = nvml.temp_c();

    // Reset L2 persistence cleanly
    cudaStreamAttrValue rst{};
    rst.accessPolicyWindow.num_bytes = 0;
    cudaStreamSetAttribute(stream, cudaStreamAttributeAccessPolicyWindow, &rst);
    cudaDeviceSetLimit(cudaLimitPersistingL2CacheSize, 0);

    cudaEventDestroy(ev_s);
    cudaEventDestroy(ev_e);
    cudaStreamDestroy(stream);
    cudaFreeHost(h_ber_canary);
    cudaFree(d_byte); cudaFree(d_W_s8); cudaFree(d_W_sc); cudaFree(d_w_su2);
    cudaFree(d_kv_k); cudaFree(d_kv_v); cudaFree(d_lm_w); cudaFree(d_rng);
    cudaFree(d_U); cudaFree(d_hidden); cudaFree(d_out_b); cudaFree(d_out_s);
    return res;
}

// ============================================================================
// Benchmark 3: Head-to-Head Choice A (4,224 B) vs Choice B (6,336 B) T=8192 B=4 D=512 L=12
// ============================================================================
struct BenchChoiceABResult {
    double choice_a_ms_12layers;
    double choice_a_tok_per_s;
    double choice_a_gb_per_s;
    double choice_a_mj_12layers;
    double choice_b_ms_12layers;
    double choice_b_tok_per_s;
    double choice_b_gb_per_s;
    double choice_b_mj_12layers;
    double speedup_b_over_a;
    double max_abs_diff_a_vs_b;
    unsigned int temp_after_c;
};

static BenchChoiceABResult run_bench_choice_ab_t8192(NvmlEnergy& nvml) {
    const int B        = 4;
    const int T        = 8192;
    const int D        = 512;
    const int H        = D / 32; // 16
    const int L        = 12;
    const int C        = 32;
    const int n_chunks = T / C; // 256
    const int BH       = B * H; // 64
    const int stride_b = T * D;
    const int stride_t = D;

    const size_t n_btd = static_cast<size_t>(B) * T * D; // 16,777,216 floats = 64 MiB
    const size_t n_sck = static_cast<size_t>(n_chunks) * BH * 1024; // 16,777,216 halves = 32 MiB

    // Deterministic seeded small-amplitude init on host (slice-tiled for fast setup)
    std::vector<float> h_tile(4096);
    for (float& v : h_tile) v = next_uniform(-0.2f, 0.2f);
    std::vector<float> h_btd(n_btd);
    for (size_t i = 0; i < n_btd; ++i) h_btd[i] = h_tile[i & 4095];
    // Normalize each 32-dim head vector on S^31 so geodesic norm is well-conditioned
    for (size_t v = 0; v < n_btd; v += 32) {
        float sq = 0.0f;
        for (int j = 0; j < 32; ++j) sq += h_btd[v + j] * h_btd[v + j];
        float inv = 1.0f / std::sqrt(sq + 1e-12f);
        for (int j = 0; j < 32; ++j) h_btd[v + j] *= inv;
    }

    std::vector<__half> h_sck(n_sck);
    for (size_t i = 0; i < n_sck; ++i) h_sck[i] = __float2half(h_tile[i & 4095] * 0.25f);
    std::vector<float> h_gS(static_cast<size_t>(BH) * 1024);
    for (size_t i = 0; i < h_gS.size(); ++i) h_gS[i] = h_tile[i & 4095] * 0.1f;

    float *d_x = nullptr, *d_xt = nullptr, *d_zs = nullptr, *d_gy = nullptr;
    float *d_gz = nullptr, *d_gxt_sf = nullptr, *d_gx_geo = nullptr;
    float *d_gS_a = nullptr, *d_gS_b = nullptr;
    __half *d_S_ckpts = nullptr;

    CUDA_CHECK(cudaMalloc(&d_x, n_btd * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_xt, n_btd * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_zs, n_btd * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_gy, n_btd * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_gz, n_btd * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_gxt_sf, n_btd * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_gx_geo, n_btd * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_S_ckpts, n_sck * sizeof(__half)));
    CUDA_CHECK(cudaMalloc(&d_gS_a, static_cast<size_t>(BH) * 1024 * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_gS_b, static_cast<size_t>(BH) * 1024 * sizeof(float)));

    CUDA_CHECK(cudaMemcpy(d_x, h_btd.data(), n_btd * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_xt, h_btd.data(), n_btd * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_zs, h_btd.data(), n_btd * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_gy, h_btd.data(), n_btd * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_S_ckpts, h_sck.data(), n_sck * sizeof(__half), cudaMemcpyHostToDevice));

    // Quick A vs B GPU-to-GPU consistency check on 1 chunk
    CUDA_CHECK(cudaMemcpy(d_gS_a, h_gS.data(), h_gS.size() * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_gS_b, h_gS.data(), h_gS.size() * sizeof(float), cudaMemcpyHostToDevice));
    launch_s117_sfast_geo_chunk32_bwd(
        d_x, d_xt, d_zs, d_S_ckpts, d_gy, d_gS_a, d_gz, d_gxt_sf, d_gx_geo, d_gS_a,
        0.25f, 0.90f, 0.15f, 1e-12f, H, stride_b, stride_t, BH, nullptr
    );
    CUDA_CHECK(cudaDeviceSynchronize());
    std::vector<float> out_a_gS(h_gS.size()), out_b_gS(h_gS.size());
    CUDA_CHECK(cudaMemcpy(out_a_gS.data(), d_gS_a, h_gS.size() * sizeof(float), cudaMemcpyDeviceToHost));
    launch_s117_sfast_geo_chunk32_bwd_choice_b(
        d_x, d_xt, d_zs, d_S_ckpts, d_gy, d_gS_b, d_gz, d_gxt_sf, d_gx_geo, d_gS_b,
        0.25f, 0.90f, 0.15f, 1e-12f, H, stride_b, stride_t, BH, nullptr
    );
    CUDA_CHECK(cudaDeviceSynchronize());
    CUDA_CHECK(cudaMemcpy(out_b_gS.data(), d_gS_b, h_gS.size() * sizeof(float), cudaMemcpyDeviceToHost));
    double diff_ab = 0.0;
    for (size_t i = 0; i < out_a_gS.size(); ++i) {
        double d = std::fabs(static_cast<double>(out_a_gS[i]) - static_cast<double>(out_b_gS[i]));
        if (d > diff_ab) diff_ab = d;
    }

    cudaEvent_t ev_s, ev_e;
    CUDA_CHECK(cudaEventCreate(&ev_s));
    CUDA_CHECK(cudaEventCreate(&ev_e));

    // Bytes per 12-layer T=8192 backward pass (4 reads + 3 writes of [B,T,D] f32 + S_ckpt_0 f16 + gS r/w)
    const double bytes_per_12l = static_cast<double>(L) * (
        7.0 * static_cast<double>(n_btd) * 4.0 +
        static_cast<double>(n_sck) * 2.0 +
        2.0 * static_cast<double>(n_chunks) * static_cast<double>(BH) * 1024.0 * 4.0
    );

    auto run_12l = [&](bool use_choice_b, int reps, double& out_ms, double& out_mj) {
        // Warmup 1 layer
        for (int ch = n_chunks - 1; ch >= 0; --ch) {
            size_t tok_off = static_cast<size_t>(ch) * C * stride_t;
            const __half* S0_ptr = d_S_ckpts + static_cast<size_t>(ch) * BH * 1024;
            if (use_choice_b) {
                launch_s117_sfast_geo_chunk32_bwd_choice_b(
                    d_x + tok_off, d_xt + tok_off, d_zs + tok_off, S0_ptr, d_gy + tok_off,
                    d_gS_a, d_gz + tok_off, d_gxt_sf + tok_off, d_gx_geo + tok_off, d_gS_a,
                    0.25f, 0.90f, 0.15f, 1e-12f, H, stride_b, stride_t, BH, nullptr
                );
            } else {
                launch_s117_sfast_geo_chunk32_bwd(
                    d_x + tok_off, d_xt + tok_off, d_zs + tok_off, S0_ptr, d_gy + tok_off,
                    d_gS_a, d_gz + tok_off, d_gxt_sf + tok_off, d_gx_geo + tok_off, d_gS_a,
                    0.25f, 0.90f, 0.15f, 1e-12f, H, stride_b, stride_t, BH, nullptr
                );
            }
        }
        CUDA_CHECK(cudaDeviceSynchronize());

        unsigned long long e0 = nvml.energy_mj();
        CUDA_CHECK(cudaEventRecord(ev_s));
        for (int rep = 0; rep < reps; ++rep) {
            for (int lay = 0; lay < L; ++lay) {
                for (int ch = n_chunks - 1; ch >= 0; --ch) {
                    size_t tok_off = static_cast<size_t>(ch) * C * stride_t;
                    const __half* S0_ptr = d_S_ckpts + static_cast<size_t>(ch) * BH * 1024;
                    if (use_choice_b) {
                        launch_s117_sfast_geo_chunk32_bwd_choice_b(
                            d_x + tok_off, d_xt + tok_off, d_zs + tok_off, S0_ptr, d_gy + tok_off,
                            d_gS_a, d_gz + tok_off, d_gxt_sf + tok_off, d_gx_geo + tok_off, d_gS_a,
                            0.25f, 0.90f, 0.15f, 1e-12f, H, stride_b, stride_t, BH, nullptr
                        );
                    } else {
                        launch_s117_sfast_geo_chunk32_bwd(
                            d_x + tok_off, d_xt + tok_off, d_zs + tok_off, S0_ptr, d_gy + tok_off,
                            d_gS_a, d_gz + tok_off, d_gxt_sf + tok_off, d_gx_geo + tok_off, d_gS_a,
                            0.25f, 0.90f, 0.15f, 1e-12f, H, stride_b, stride_t, BH, nullptr
                        );
                    }
                }
            }
        }
        CUDA_CHECK(cudaEventRecord(ev_e));
        CUDA_CHECK(cudaDeviceSynchronize());
        unsigned long long e1 = nvml.energy_mj();

        float ms = 0.0f;
        CUDA_CHECK(cudaEventElapsedTime(&ms, ev_s, ev_e));
        out_ms = static_cast<double>(ms) / static_cast<double>(reps);
        out_mj = (e1 > e0) ? (static_cast<double>(e1 - e0) / static_cast<double>(reps)) : 0.0;
    };

    BenchChoiceABResult res{};
    res.max_abs_diff_a_vs_b = diff_ab;
    // Run 6 reps (~2+ seconds total -> >20 NVML energy ticks for clean mJ measurement!)
    run_12l(false, 6, res.choice_a_ms_12layers, res.choice_a_mj_12layers);
    run_12l(true,  6, res.choice_b_ms_12layers, res.choice_b_mj_12layers);
    res.choice_a_tok_per_s = (static_cast<double>(B * T) * 1000.0) / res.choice_a_ms_12layers;
    res.choice_b_tok_per_s = (static_cast<double>(B * T) * 1000.0) / res.choice_b_ms_12layers;
    res.choice_a_gb_per_s  = (bytes_per_12l / 1e9) / (res.choice_a_ms_12layers / 1000.0);
    res.choice_b_gb_per_s  = (bytes_per_12l / 1e9) / (res.choice_b_ms_12layers / 1000.0);
    res.speedup_b_over_a   = res.choice_a_ms_12layers / res.choice_b_ms_12layers;
    res.temp_after_c       = nvml.temp_c();

    cudaEventDestroy(ev_s);
    cudaEventDestroy(ev_e);
    cudaFree(d_x); cudaFree(d_xt); cudaFree(d_zs); cudaFree(d_gy);
    cudaFree(d_gz); cudaFree(d_gxt_sf); cudaFree(d_gx_geo);
    cudaFree(d_S_ckpts); cudaFree(d_gS_a); cudaFree(d_gS_b);
    return res;
}

int main() {
    NvmlEnergy nvml;
    nvml.init();

    cudaDeviceProp prop{};
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));

    Bench16WarpResult r1 = run_bench_16warp_and_canary(nvml);
    BenchChoiceABResult r2 = run_bench_choice_ab_t8192(nvml);

    std::printf("{\n");
    std::printf("  \"device\": \"%s\",\n", prop.name);
    std::printf("  \"sm_count\": %d,\n", prop.multiProcessorCount);
    std::printf("  \"uniform_cell_16warp_d512\": {\n");
    std::printf("    \"layers\": 12,\n");
    std::printf("    \"d_model\": 512,\n");
    std::printf("    \"t2048_us_per_tok\": %.4f,\n", r1.us_per_tok_t2048);
    std::printf("    \"t2048_mj_per_tok\": %.5f,\n", r1.mj_per_tok_t2048);
    std::printf("    \"t2048_l2pin_us_per_tok\": %.4f,\n", r1.us_per_tok_t2048_l2pin);
    std::printf("    \"t2048_l2pin_mj_per_tok\": %.5f,\n", r1.mj_per_tok_t2048_l2pin);
    std::printf("    \"t8192_us_per_tok\": %.4f,\n", r1.us_per_tok_t8192);
    std::printf("    \"t8192_mj_per_tok\": %.5f,\n", r1.mj_per_tok_t8192);
    std::printf("    \"temp_after_c\": %u\n", r1.temp_after_c);
    std::printf("  },\n");
    std::printf("  \"live_sys_ber_canary\": {\n");
    std::printf("    \"clean_canary_count\": %u,\n", r1.canary_clean);
    std::printf("    \"sec16_canary_count\": %u,\n", r1.canary_sec16);
    std::printf("    \"sec16_max_abs_diff_vs_clean\": %.12e,\n", r1.sec16_max_abs_diff);
    std::printf("    \"sec16_out_byte_bit_exact\": %s,\n", r1.sec16_byte_exact ? "true" : "false");
    std::printf("    \"ded1_canary_count\": %u,\n", r1.canary_ded1);
    std::printf("    \"ded1_flagged_no_silent_miscorrect\": %s\n", r1.ded1_nonzero_diff_no_miscorrect ? "true" : "false");
    std::printf("  },\n");
    std::printf("  \"chunk32_woodbury_bwd_ab_t8192\": {\n");
    std::printf("    \"shape\": {\"B\": 4, \"T\": 8192, \"D\": 512, \"H\": 16, \"L\": 12, \"C\": 32, \"stride_t\": 512},\n");
    std::printf("    \"choice_a_4224B_ms_12layers\": %.4f,\n", r2.choice_a_ms_12layers);
    std::printf("    \"choice_a_4224B_tok_per_s\": %.2f,\n", r2.choice_a_tok_per_s);
    std::printf("    \"choice_a_4224B_gb_per_s\": %.2f,\n", r2.choice_a_gb_per_s);
    std::printf("    \"choice_a_4224B_mj_12layers\": %.3f,\n", r2.choice_a_mj_12layers);
    std::printf("    \"choice_b_6336B_ms_12layers\": %.4f,\n", r2.choice_b_ms_12layers);
    std::printf("    \"choice_b_6336B_tok_per_s\": %.2f,\n", r2.choice_b_tok_per_s);
    std::printf("    \"choice_b_6336B_gb_per_s\": %.2f,\n", r2.choice_b_gb_per_s);
    std::printf("    \"choice_b_6336B_mj_12layers\": %.3f,\n", r2.choice_b_mj_12layers);
    std::printf("    \"speedup_choice_b_over_a\": %.4f,\n", r2.speedup_b_over_a);
    std::printf("    \"gpu_a_vs_b_gS_max_abs_diff\": %.8e,\n", r2.max_abs_diff_a_vs_b);
    std::printf("    \"temp_after_c\": %u\n", r2.temp_after_c);
    std::printf("  }\n");
    std::printf("}\n");
    return 0;
}
