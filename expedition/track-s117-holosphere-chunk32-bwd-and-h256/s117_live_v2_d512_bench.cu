// Track S117 V2 Live RTX 3080 (GA104M sm_86) Single-CTA 16-Warp d=512 Megakernel Benchmark
// Measures apples-to-apples:
//   (a) CellOp-only (run_fwht_lm_head=0): 16-warp 1-CTA __dp4a + inline [16,11,4] SECDED + 0 L2 barriers
//   (b) Full End-to-End (run_fwht_lm_head=1): H_256xbent4 inject + 12L __dp4a CellOp + SECDED
//       + 0 B VRAM tied orthonormal FWHT_256 x bent4 LM Head + 23-bit Gumbel-FMNMX
//   (c) Exact GPU FWHT_256 x bent4 logit parity vs host FP64 dense E_byte^T @ hidden (< 1e-5)
//   (d) Live hardware cudaHostAllocMapped .sys BER canary (Clean==0 / SEC-16==16 & 0.0 diff / DED-1==1)
//
// Compiled strictly into a temporary build dir (ELF=0 inside track dir!).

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

static uint64_t g_rng_v2 = 11702026ULL;
static inline uint32_t next_u32() {
    uint64_t z = (g_rng_v2 += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return static_cast<uint32_t>((z ^ (z >> 31)) & 0xFFFFFFFFULL);
}
static inline float next_uniform(float lo, float hi) {
    return lo + (hi - lo) * (static_cast<float>(next_u32() >> 8) * (1.0f / 16777216.0f));
}

static uint32_t host_a16_syndrome(uint32_t w16) {
    uint32_t p0 = static_cast<uint32_t>(__builtin_popcount(w16 & 0xFFFFu)) & 1u;
    uint32_t p1 = static_cast<uint32_t>(__builtin_popcount(w16 & 0xAAAAu)) & 1u;
    uint32_t p2 = static_cast<uint32_t>(__builtin_popcount(w16 & 0xCCCCu)) & 1u;
    uint32_t p3 = static_cast<uint32_t>(__builtin_popcount(w16 & 0xF0F0u)) & 1u;
    uint32_t p4 = static_cast<uint32_t>(__builtin_popcount(w16 & 0xFF00u)) & 1u;
    return p0 | (p1 << 1) | (p2 << 2) | (p3 << 3) | (p4 << 4);
}

static uint32_t encode_a16_codeword(uint32_t msg11) {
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

static uint32_t pack4_i8_host(int8_t a, int8_t b, int8_t c, int8_t d) {
    return static_cast<uint32_t>(static_cast<uint8_t>(a))
         | (static_cast<uint32_t>(static_cast<uint8_t>(b)) << 8)
         | (static_cast<uint32_t>(static_cast<uint8_t>(c)) << 16)
         | (static_cast<uint32_t>(static_cast<uint8_t>(d)) << 24);
}

// Host bit-exact mirror of h256_bent4_byte_inject_s8 for dense E_byte^T @ hidden reference
static int host_h256_bent4_sign(int b, int d) {
    int lane  = d & 31;
    int db    = d ^ ((lane & 7) << 5);
    int bent4 = __builtin_popcount((lane & 3) & ((lane >> 2) & 3)) & 1;
    int par   = (__builtin_popcount(b & db) ^ bent4) & 1;
    return par ? -1 : 1;
}

int main() {
    NvmlEnergy nvml;
    nvml.init();
    cudaDeviceProp prop{};
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));

    const int L = 12;
    const int H = 16;
    const int B = 1;

    // Build clean [L, 16, 8, 32] packed weights where for every (layer, head, row),
    // k=0..15 (w0..w3) and k=16..31 (w4..w7) are exact [16, 11, 4] LSB codewords (syndrome == 0)!
    std::vector<uint32_t> h_W_u32(static_cast<size_t>(L) * H * 8 * 32);
    for (int l = 0; l < L; ++l) {
        for (int h = 0; h < H; ++h) {
            size_t head_base = static_cast<size_t>(l * H + h) * 256;
            for (int r = 0; r < 32; ++r) {
                for (int half = 0; half < 2; ++half) {
                    uint32_t cw = encode_a16_codeword(next_u32() & 0x7FFu);
                    if (host_a16_syndrome(cw) != 0u) std::exit(3);
                    int8_t vals[16];
                    for (int j = 0; j < 16; ++j) {
                        int v = static_cast<int>(next_u32() % 120u) - 60;
                        v = (v & ~1) | static_cast<int>((cw >> j) & 1u);
                        vals[j] = static_cast<int8_t>(v);
                    }
                    for (int q = 0; q < 4; ++q) {
                        int k4 = half * 4 + q;
                        h_W_u32[head_base + static_cast<size_t>(k4) * 32 + r] =
                            pack4_i8_host(vals[4*q+0], vals[4*q+1], vals[4*q+2], vals[4*q+3]);
                    }
                }
            }
        }
    }

    std::vector<uint8_t>  h_byte(B, 0x5Au);
    std::vector<float>    h_W_sc(L * H * 32, 0.015f);
    std::vector<float>    h_w_su2(L * H * 8 * 3);
    for (float& v : h_w_su2) v = next_uniform(-0.35f, 0.35f);
    std::vector<uint32_t> h_kv_k(B * H * 8 * 8);
    for (uint32_t& v : h_kv_k) {
        v = pack4_i8_host(
            static_cast<int8_t>(int(next_u32() % 100u) - 50),
            static_cast<int8_t>(int(next_u32() % 100u) - 50),
            static_cast<int8_t>(int(next_u32() % 100u) - 50),
            static_cast<int8_t>(int(next_u32() % 100u) - 50)
        );
    }
    std::vector<__half>   h_kv_v(B * H * 8 * 32);
    for (__half& v : h_kv_v) v = __float2half(next_uniform(-0.25f, 0.25f));
    std::vector<uint32_t> h_rng(B * 256);
    for (uint32_t& v : h_rng) v = next_u32();
    std::vector<float>    h_U_init(B * H * 8 * 4, 0.0f);
    for (int i = 0; i < B * H * 8; ++i) h_U_init[i * 4 + 0] = 1.0f;

    uint8_t*  d_byte   = nullptr;
    uint32_t* d_W_u32  = nullptr;
    float*    d_W_sc   = nullptr;
    float*    d_w_su2  = nullptr;
    uint32_t* d_kv_k   = nullptr;
    __half*   d_kv_v   = nullptr;
    uint32_t* d_rng    = nullptr;
    float*    d_U      = nullptr;
    float*    d_hidden = nullptr;
    float*    d_logits = nullptr;
    uint8_t*  d_out_b  = nullptr;
    float*    d_out_s  = nullptr;

    CUDA_CHECK(cudaMalloc(&d_byte, B * sizeof(uint8_t)));
    CUDA_CHECK(cudaMalloc(&d_W_u32, h_W_u32.size() * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_W_sc, h_W_sc.size() * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_w_su2, h_w_su2.size() * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_kv_k, h_kv_k.size() * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_kv_v, h_kv_v.size() * sizeof(__half)));
    CUDA_CHECK(cudaMalloc(&d_rng, h_rng.size() * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_U, h_U_init.size() * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_hidden, B * 512 * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_logits, B * 256 * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_out_b, B * sizeof(uint8_t)));
    CUDA_CHECK(cudaMalloc(&d_out_s, B * sizeof(float)));

    CUDA_CHECK(cudaMemcpy(d_byte, h_byte.data(), B, cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_W_u32, h_W_u32.data(), h_W_u32.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_W_sc, h_W_sc.data(), h_W_sc.size() * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_w_su2, h_w_su2.data(), h_w_su2.size() * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_kv_k, h_kv_k.data(), h_kv_k.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_kv_v, h_kv_v.data(), h_kv_v.size() * sizeof(__half), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_rng, h_rng.data(), h_rng.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));

    uint32_t* h_ber_canary = nullptr;
    uint32_t* d_ber_canary = nullptr;
    CUDA_CHECK(cudaHostAlloc(&h_ber_canary, 64, cudaHostAllocMapped));
    CUDA_CHECK(cudaHostGetDevicePointer(&d_ber_canary, h_ber_canary, 0));

    // --- 1. Clean pass + Exact Tied FWHT_256 x bent4 vs Host FP64 Dense E_byte^T @ hidden ---
    *h_ber_canary = 0u;
    CUDA_CHECK(cudaMemcpy(d_U, h_U_init.data(), h_U_init.size() * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(static_cast<cudaError_t>(launch_s117_uniform_cell_16warp_d512_v2(
        d_byte, d_W_u32, d_W_sc, d_w_su2, d_kv_k, d_kv_v, d_rng,
        d_U, d_hidden, d_logits, d_out_b, d_out_s, d_ber_canary,
        0.25f, 0.0f, L, 1, B, nullptr
    )));
    CUDA_CHECK(cudaDeviceSynchronize());
    uint32_t canary_clean = *h_ber_canary;

    std::vector<float> h_hidden_clean(512), h_logits_clean(256);
    uint8_t byte_clean = 0;
    CUDA_CHECK(cudaMemcpy(h_hidden_clean.data(), d_hidden, 512 * sizeof(float), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_logits_clean.data(), d_logits, 256 * sizeof(float), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(&byte_clean, d_out_b, 1, cudaMemcpyDeviceToHost));

    const double inv_sqrt32 = 1.0 / std::sqrt(32.0);
    double fwht_max_err = 0.0;
    int    ref_best_byte = 0;
    double ref_best_val  = -1e38;
    for (int b = 0; b < 256; ++b) {
        double acc = 0.0;
        for (int d = 0; d < 256; ++d) {
            int s = host_h256_bent4_sign(b, d);
            acc += static_cast<double>(s) * (static_cast<double>(h_hidden_clean[d]) - static_cast<double>(h_hidden_clean[256 + d]));
        }
        double ref_l = acc * inv_sqrt32;
        double err   = std::fabs(static_cast<double>(h_logits_clean[b]) - ref_l);
        if (err > fwht_max_err) fwht_max_err = err;
        if (ref_l > ref_best_val) {
            ref_best_val  = ref_l;
            ref_best_byte = b;
        }
    }
    bool fwht_argmax_exact = (ref_best_byte == static_cast<int>(byte_clean));

    // --- 2. Live 16x Synthetic 1-Bit LSB Flips (all 16 bit positions j=0..15 across all 16 warps!) ---
    std::vector<uint32_t> h_W_sec = h_W_u32;
    for (int w = 0; w < 16; ++w) {
        // Flip bit position j = w in layer 0, head = w, row = w (alternating lo/hi half!)
        int half = w & 1;
        int j    = w;
        int k4   = half * 4 + (j >> 2);
        uint32_t mask = 1u << ((j & 3) << 3);
        size_t idx = static_cast<size_t>(w) * 256 + static_cast<size_t>(k4) * 32 + static_cast<size_t>(w);
        h_W_sec[idx] ^= mask;
    }
    CUDA_CHECK(cudaMemcpy(d_W_u32, h_W_sec.data(), h_W_sec.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_U, h_U_init.data(), h_U_init.size() * sizeof(float), cudaMemcpyHostToDevice));
    *h_ber_canary = 0u;
    CUDA_CHECK(static_cast<cudaError_t>(launch_s117_uniform_cell_16warp_d512_v2(
        d_byte, d_W_u32, d_W_sc, d_w_su2, d_kv_k, d_kv_v, d_rng,
        d_U, d_hidden, d_logits, d_out_b, d_out_s, d_ber_canary,
        0.25f, 0.0f, L, 1, B, nullptr
    )));
    CUDA_CHECK(cudaDeviceSynchronize());
    uint32_t canary_sec16 = *h_ber_canary;

    std::vector<float> h_hidden_sec(512), h_logits_sec(256);
    uint8_t byte_sec = 0;
    CUDA_CHECK(cudaMemcpy(h_hidden_sec.data(), d_hidden, 512 * sizeof(float), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_logits_sec.data(), d_logits, 256 * sizeof(float), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(&byte_sec, d_out_b, 1, cudaMemcpyDeviceToHost));
    double sec_hidden_diff = 0.0, sec_logits_diff = 0.0;
    for (int i = 0; i < 512; ++i) sec_hidden_diff = std::fmax(sec_hidden_diff, std::fabs(double(h_hidden_sec[i]) - double(h_hidden_clean[i])));
    for (int i = 0; i < 256; ++i) sec_logits_diff = std::fmax(sec_logits_diff, std::fabs(double(h_logits_sec[i]) - double(h_logits_clean[i])));

    // --- 3. Live 1x Synthetic 2-Bit DED Flip Pair (j=3, k=11 in layer 0, head 0, row 0) ---
    std::vector<uint32_t> h_W_ded = h_W_u32;
    h_W_ded[0 * 32 + 0] ^= (1u << (3 * 8)); // j=3 -> word 0, byte 3
    h_W_ded[2 * 32 + 0] ^= (1u << (3 * 8)); // k=11 -> word 2, byte 3
    CUDA_CHECK(cudaMemcpy(d_W_u32, h_W_ded.data(), h_W_ded.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_U, h_U_init.data(), h_U_init.size() * sizeof(float), cudaMemcpyHostToDevice));
    *h_ber_canary = 0u;
    CUDA_CHECK(static_cast<cudaError_t>(launch_s117_uniform_cell_16warp_d512_v2(
        d_byte, d_W_u32, d_W_sc, d_w_su2, d_kv_k, d_kv_v, d_rng,
        d_U, d_hidden, d_logits, d_out_b, d_out_s, d_ber_canary,
        0.25f, 0.0f, L, 1, B, nullptr
    )));
    CUDA_CHECK(cudaDeviceSynchronize());
    uint32_t canary_ded1 = *h_ber_canary;
    std::vector<float> h_hidden_ded(512);
    CUDA_CHECK(cudaMemcpy(h_hidden_ded.data(), d_hidden, 512 * sizeof(float), cudaMemcpyDeviceToHost));
    double ded_diff = 0.0;
    for (int i = 0; i < 512; ++i) ded_diff = std::fmax(ded_diff, std::fabs(double(h_hidden_ded[i]) - double(h_hidden_clean[i])));
    bool ded1_ok = (canary_ded1 == 1u && ded_diff > 0.0);

    // Restore clean codewords for timing & energy runs
    CUDA_CHECK(cudaMemcpy(d_W_u32, h_W_u32.data(), h_W_u32.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
    *h_ber_canary = 0u;

    cudaStream_t stream = nullptr;
    CUDA_CHECK(cudaStreamCreate(&stream));
    cudaEvent_t ev_s, ev_e;
    CUDA_CHECK(cudaEventCreate(&ev_s));
    CUDA_CHECK(cudaEventCreate(&ev_e));

    auto run_window = [&](int tokens, int reps, int run_lm_head, bool pin_l2, double& out_us, double& out_mj) {
        if (pin_l2) {
            cudaDeviceSetLimit(cudaLimitPersistingL2CacheSize, 2 * 1024 * 1024);
            cudaStreamAttrValue attr{};
            attr.accessPolicyWindow.base_ptr  = d_W_u32;
            attr.accessPolicyWindow.num_bytes = h_W_u32.size() * sizeof(uint32_t); // 192 KiB
            attr.accessPolicyWindow.hitRatio  = 1.0f;
            attr.accessPolicyWindow.hitProp   = cudaAccessPropertyPersisting;
            attr.accessPolicyWindow.missProp  = cudaAccessPropertyStreaming;
            cudaStreamSetAttribute(stream, cudaStreamAttributeAccessPolicyWindow, &attr);
        } else {
            cudaStreamAttrValue attr{};
            attr.accessPolicyWindow.num_bytes = 0;
            cudaStreamSetAttribute(stream, cudaStreamAttributeAccessPolicyWindow, &attr);
        }
        // Warmup 512 steps
        for (int i = 0; i < 512; ++i) {
            launch_s117_uniform_cell_16warp_d512_v2(
                d_byte, d_W_u32, d_W_sc, d_w_su2, d_kv_k, d_kv_v, d_rng,
                d_U, d_hidden, nullptr, d_out_b, d_out_s, d_ber_canary,
                0.25f, 0.5f, L, run_lm_head, B, stream
            );
        }
        CUDA_CHECK(cudaStreamSynchronize(stream));

        unsigned long long e0 = nvml.energy_mj();
        CUDA_CHECK(cudaEventRecord(ev_s, stream));
        int total_toks = tokens * reps;
        for (int i = 0; i < total_toks; ++i) {
            launch_s117_uniform_cell_16warp_d512_v2(
                d_byte, d_W_u32, d_W_sc, d_w_su2, d_kv_k, d_kv_v, d_rng,
                d_U, d_hidden, nullptr, d_out_b, d_out_s, d_ber_canary,
                0.25f, 0.5f, L, run_lm_head, B, stream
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

    // Sustained >= 1.5s windows (>15 NVML energy ticks) for both CellOp-only and Full E2E!
    double cell_t2048_us = 0, cell_t2048_mj = 0;
    double cell_t8192_us = 0, cell_t8192_mj = 0;
    double e2e_t2048_us  = 0, e2e_t2048_mj  = 0;
    double e2e_t8192_us  = 0, e2e_t8192_mj  = 0;
    double e2e_l2pin_us  = 0, e2e_l2pin_mj  = 0;

    run_window(2048, 24, 0, false, cell_t2048_us, cell_t2048_mj);
    run_window(8192,  6, 0, false, cell_t8192_us, cell_t8192_mj);
    run_window(2048, 24, 1, false, e2e_t2048_us,  e2e_t2048_mj);
    run_window(8192,  6, 1, false, e2e_t8192_us,  e2e_t8192_mj);
    run_window(2048, 24, 1, true,  e2e_l2pin_us,  e2e_l2pin_mj);
    unsigned int temp_end = nvml.temp_c();

    cudaStreamAttrValue rst{};
    rst.accessPolicyWindow.num_bytes = 0;
    cudaStreamSetAttribute(stream, cudaStreamAttributeAccessPolicyWindow, &rst);
    cudaDeviceSetLimit(cudaLimitPersistingL2CacheSize, 0);

    std::printf("{\n");
    std::printf("  \"schema\": \"holosphere.track_s117.live_v2_16warp_d512.v1\",\n");
    std::printf("  \"device\": \"%s\",\n", prop.name);
    std::printf("  \"sm_count\": %d,\n", prop.multiProcessorCount);
    std::printf("  \"config\": {\"B\": 1, \"L\": 12, \"d_model\": 512, \"warps_per_cta\": 16, \"ctas\": 1, \"lm_head_vram_bytes\": 0},\n");
    std::printf("  \"cellop_only_12L_d512\": {\n");
    std::printf("    \"t2048_us_per_tok\": %.4f,\n", cell_t2048_us);
    std::printf("    \"t2048_mj_per_tok\": %.5f,\n", cell_t2048_mj);
    std::printf("    \"t8192_us_per_tok\": %.4f,\n", cell_t8192_us);
    std::printf("    \"t8192_mj_per_tok\": %.5f,\n", cell_t8192_mj);
    std::printf("    \"speedup_vs_s116_2cta_68_22us\": %.4f\n", 68.22 / cell_t8192_us);
    std::printf("  },\n");
    std::printf("  \"full_e2e_fwht256_12L_d512\": {\n");
    std::printf("    \"t2048_us_per_tok\": %.4f,\n", e2e_t2048_us);
    std::printf("    \"t2048_mj_per_tok\": %.5f,\n", e2e_t2048_mj);
    std::printf("    \"t8192_us_per_tok\": %.4f,\n", e2e_t8192_us);
    std::printf("    \"t8192_mj_per_tok\": %.5f,\n", e2e_t8192_mj);
    std::printf("    \"t2048_l2pin_us_per_tok\": %.4f,\n", e2e_l2pin_us);
    std::printf("    \"t2048_l2pin_mj_per_tok\": %.5f,\n", e2e_l2pin_mj);
    std::printf("    \"fwht_lm_head_overhead_us\": %.4f,\n", e2e_t8192_us - cell_t8192_us);
    std::printf("    \"speedup_vs_v1_249_32us\": %.4f,\n", 249.3212 / e2e_t8192_us);
    std::printf("    \"speedup_vs_s116_2cta_68_22us\": %.4f\n", 68.22 / e2e_t8192_us);
    std::printf("  },\n");
    std::printf("  \"fwht256_bent4_lm_head_parity\": {\n");
    std::printf("    \"max_abs_err_vs_fp64_dense\": %.8e,\n", fwht_max_err);
    std::printf("    \"argmax_byte_exact\": %s\n", fwht_argmax_exact ? "true" : "false");
    std::printf("  },\n");
    std::printf("  \"live_sys_ber_canary_v2\": {\n");
    std::printf("    \"clean_canary_count\": %u,\n", canary_clean);
    std::printf("    \"sec16_canary_count\": %u,\n", canary_sec16);
    std::printf("    \"sec16_hidden_max_abs_diff\": %.12e,\n", sec_hidden_diff);
    std::printf("    \"sec16_logits_max_abs_diff\": %.12e,\n", sec_logits_diff);
    std::printf("    \"sec16_out_byte_bit_exact\": %s,\n", (byte_sec == byte_clean) ? "true" : "false");
    std::printf("    \"ded1_canary_count\": %u,\n", canary_ded1);
    std::printf("    \"ded1_flagged_no_silent_miscorrect\": %s\n", ded1_ok ? "true" : "false");
    std::printf("  },\n");
    std::printf("  \"temp_after_c\": %u\n", temp_end);
    std::printf("}\n");

    cudaEventDestroy(ev_s);
    cudaEventDestroy(ev_e);
    cudaStreamDestroy(stream);
    cudaFreeHost(h_ber_canary);
    cudaFree(d_byte); cudaFree(d_W_u32); cudaFree(d_W_sc); cudaFree(d_w_su2);
    cudaFree(d_kv_k); cudaFree(d_kv_v); cudaFree(d_rng);
    cudaFree(d_U); cudaFree(d_hidden); cudaFree(d_logits); cudaFree(d_out_b); cudaFree(d_out_s);

    bool all_ok = (canary_clean == 0u)
               && (canary_sec16 == 16u)
               && (sec_hidden_diff == 0.0)
               && (sec_logits_diff == 0.0)
               && (byte_sec == byte_clean)
               && ded1_ok
               && (fwht_max_err < 1e-5)
               && fwht_argmax_exact;
    return all_ok ? 0 : 4;
}
