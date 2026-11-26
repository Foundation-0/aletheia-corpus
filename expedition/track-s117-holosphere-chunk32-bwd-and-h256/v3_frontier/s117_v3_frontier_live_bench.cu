// ============================================================================
// Track S117 V3 Frontier Live RTX 3080 (GA104M sm_86) Benchmark & Parity Harness
//   Tests BOTH V3 Frontier kernels directly on bare-metal CUDA (zero PyTorch overhead):
//   1. s117_uniform_cell_16warp_d512_v3_sm86:
//      - Bit-exact 16/16 SEC + 1/1 DED live .sys BER canary parity (0.0 diff hidden & logits,
//        ZERO cudaMemcpy for host_ber_canary!)
//      - Dense FP64 FWHT_256 x bent4 LM head parity (< 1e-5)
//      - CellOp-only & Full E2E latency at B=1, L=12, d_model=512 (T=2048 & T=8192 streams)
//   2. s117_chunk32_bwd_wmma_sm86 (W10-OBS-61 Double-Woodbury Symmetric Gram HMMA):
//      - Multi-chunk (B=2, H=2, n_chunks=3, T=96) exact FP64 reference parity check
//      - Live B=4, T=8192 (256 chunks), D=512 (H=16), L=12, stride_t=512 throughput bench
//        targeting > 100,000 tok/s (<= 327.68 ms / 12L) vs Choice B's 532.06 ms / 61,588 tok/s!
// ============================================================================

#include "holosphere_v3_frontier_sm86.cu"

#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <dlfcn.h>
#include <vector>

#define CUDA_CHECK(call)                                                                 \
    do {                                                                                 \
        cudaError_t err__ = (call);                                                      \
        if (err__ != cudaSuccess) {                                                      \
            std::fprintf(stderr, "CUDA_ERR %s:%d %s\n", __FILE__, __LINE__,              \
                         cudaGetErrorString(err__));                                     \
            std::exit(2);                                                                \
        }                                                                                \
    } while (0)

namespace {

struct NvmlEnergyReader {
    void* handle = nullptr;
    void* dev = nullptr;
    using fn_init_t = int (*)();
    using fn_shut_t = int (*)();
    using fn_get_dev_t = int (*)(unsigned int, void**);
    using fn_get_energy_t = int (*)(void*, unsigned long long*);
    fn_shut_t fn_shut = nullptr;
    fn_get_energy_t fn_energy = nullptr;

    NvmlEnergyReader() {
        handle = dlopen("libnvidia-ml.so.1", RTLD_LAZY);
        if (!handle) return;
        auto fn_init = reinterpret_cast<fn_init_t>(dlsym(handle, "nvmlInit_v2"));
        fn_shut = reinterpret_cast<fn_shut_t>(dlsym(handle, "nvmlShutdown"));
        auto fn_dev = reinterpret_cast<fn_get_dev_t>(dlsym(handle, "nvmlDeviceGetHandleByIndex_v2"));
        fn_energy = reinterpret_cast<fn_get_energy_t>(dlsym(handle, "nvmlDeviceGetTotalEnergyConsumption"));
        if (!fn_init || !fn_dev || !fn_energy || fn_init() != 0 || fn_dev(0u, &dev) != 0) {
            dev = nullptr;
        }
    }
    ~NvmlEnergyReader() {
        if (dev && fn_shut) fn_shut();
        if (handle) dlclose(handle);
    }
    unsigned long long read_mj() const {
        if (!dev || !fn_energy) return 0ULL;
        unsigned long long mj = 0ULL;
        return (fn_energy(dev, &mj) == 0) ? mj : 0ULL;
    }
};

static uint64_t splitmix64(uint64_t& state) {
    uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static float rand_uniform(uint64_t& rng, float lo, float hi) {
    double u = double(splitmix64(rng) >> 11) * (1.0 / 9007199254740992.0);
    return float(lo + (hi - lo) * u);
}

static uint32_t host_a16_encode(uint32_t data11) {
    // Encode 11 data bits into exact 16-bit [16,11,4] SECDED codeword (syndrome == 0)
    // Parity bit positions: 0 (overall), 1, 2, 4, 8; Data positions: 3,5,6,7,9,10,11,12,13,14,15
    static const int dpos[11] = {3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15};
    uint32_t w = 0u;
    for (int i = 0; i < 11; ++i) {
        if ((data11 >> i) & 1u) w |= (1u << dpos[i]);
    }
    uint32_t p1 = __builtin_popcount(w & 0xAAAAu) & 1u;
    uint32_t p2 = __builtin_popcount(w & 0xCCCCu) & 1u;
    uint32_t p3 = __builtin_popcount(w & 0xF0F0u) & 1u;
    uint32_t p4 = __builtin_popcount(w & 0xFF00u) & 1u;
    w |= (p1 << 1) | (p2 << 2) | (p3 << 4) | (p4 << 8);
    uint32_t p0 = __builtin_popcount(w) & 1u;
    w |= p0;
    return w;
}

static uint4 pack_16_s8_with_secded(const int8_t vals[16], uint32_t cw16) {
    uint8_t b[16];
    for (int i = 0; i < 16; ++i) {
        int8_t v = vals[i];
        uint8_t u = uint8_t(v);
        u = uint8_t((u & 0xFEu) | ((cw16 >> i) & 1u));
        b[i] = u;
    }
    uint4 out;
    std::memcpy(&out, b, 16);
    return out;
}

static void flip_lsb_in_uint4(uint4& v, int idx16) {
    uint8_t b[16];
    std::memcpy(b, &v, 16);
    b[idx16] ^= 1u;
    std::memcpy(&v, b, 16);
}

static double dense_fwht256_bent4_max_err(const std::vector<float>& h512,
                                          const std::vector<float>& gpu_logits256) {
    const double inv_sqrt32 = 1.0 / std::sqrt(32.0);
    double max_err = 0.0;
    for (int tok = 0; tok < 256; ++tok) {
        double acc = 0.0;
        for (int w = 0; w < 16; ++w) {
            double sgn_half = (w >= 8) ? -1.0 : 1.0;
            for (int lane = 0; lane < 32; ++lane) {
                int d = ((w & 7) << 5) | lane;
                int db = d ^ ((lane & 7) << 5);
                int b4 = __builtin_popcount((lane & 3) & ((lane >> 2) & 3)) & 1;
                int par = (__builtin_popcount(tok & db) ^ b4) & 1;
                double e = sgn_half * (par ? -1.0 : 1.0) * inv_sqrt32;
                acc += e * double(h512[w * 32 + lane]);
            }
        }
        double err = std::fabs(acc - double(gpu_logits256[tok]));
        if (err > max_err) max_err = err;
    }
    return max_err;
}

struct V3D512Result {
    double fwht_max_err;
    double sec16_hidden_max_err;
    double sec16_logits_max_err;
    uint32_t clean_canary;
    uint32_t sec16_canary;
    uint32_t ded_canary;
    double cellop_us_2048;
    double e2e_us_2048;
    double cellop_us_8192;
    double e2e_us_8192;
    double cellop_graph_us_8192;
    double e2e_graph_us_8192;
    double e2e_graph_mj_per_tok;
};

static V3D512Result bench_v3_d512(const NvmlEnergyReader& nvml) {
    uint64_t rng = 0x51170003A1E7ULL;
    const int L = 12;
    const int B = 1;
    const float cayley_t = 0.25f;
    const float temperature = 0.8f;

    std::vector<uint8_t> h_byte(B, 73);
    std::vector<uint4> h_W(L * 16 * 2 * 32);
    std::vector<float> h_Wsc(L * 16 * 32);
    std::vector<float3> h_wsu2(L * 16 * 8);
    std::vector<uint4> h_kvk(B * 16 * 16);
    std::vector<uint4> h_kvv(B * 16 * 32);
    std::vector<uint32_t> h_rng(B * 256);
    std::vector<float4> h_U(B * 16 * 8);

    for (int l = 0; l < L; ++l) {
        for (int w = 0; w < 16; ++w) {
            for (int lane = 0; lane < 32; ++lane) {
                int8_t lo_v[16], hi_v[16];
                for (int k = 0; k < 16; ++k) {
                    lo_v[k] = int8_t((int(splitmix64(rng) % 121) - 60) * 2);
                    hi_v[k] = int8_t((int(splitmix64(rng) % 121) - 60) * 2);
                }
                uint32_t cw_lo = host_a16_encode(uint32_t(splitmix64(rng) & 0x7FFu));
                uint32_t cw_hi = host_a16_encode(uint32_t(splitmix64(rng) & 0x7FFu));
                h_W[(l * 16 + w) * 64 + 0 * 32 + lane] = pack_16_s8_with_secded(lo_v, cw_lo);
                h_W[(l * 16 + w) * 64 + 1 * 32 + lane] = pack_16_s8_with_secded(hi_v, cw_hi);
                h_Wsc[(l * 16 + w) * 32 + lane] = 0.008f + 0.002f * rand_uniform(rng, 0.0f, 1.0f);
            }
            for (int sp = 0; sp < 8; ++sp) {
                h_wsu2[(l * 16 + w) * 8 + sp] = make_float3(
                    rand_uniform(rng, -0.35f, 0.35f),
                    rand_uniform(rng, -0.35f, 0.35f),
                    rand_uniform(rng, -0.35f, 0.35f));
            }
        }
    }
    for (auto& kv : h_kvk) {
        uint8_t b[16];
        for (int i = 0; i < 16; ++i) b[i] = uint8_t(int8_t(int(splitmix64(rng) % 121) - 60));
        std::memcpy(&kv, b, 16);
    }
    for (auto& vv : h_kvv) {
        __half hs[8];
        for (int i = 0; i < 8; ++i) hs[i] = __float2half(rand_uniform(rng, -0.25f, 0.25f));
        std::memcpy(&vv, hs, 16);
    }
    for (auto& u : h_rng) u = uint32_t(splitmix64(rng));
    for (auto& q : h_U) {
        float a = rand_uniform(rng, -1.0f, 1.0f), b = rand_uniform(rng, -1.0f, 1.0f);
        float c = rand_uniform(rng, -1.0f, 1.0f), d = rand_uniform(rng, -1.0f, 1.0f);
        float inv = 1.0f / std::sqrt(a * a + b * b + c * c + d * d + 1e-12f);
        q = make_float4(a * inv, b * inv, c * inv, d * inv);
    }

    uint8_t* d_byte = nullptr;
    uint4 *d_W = nullptr, *d_kvk = nullptr, *d_kvv = nullptr;
    float *d_Wsc = nullptr, *d_hid = nullptr, *d_log = nullptr, *d_score = nullptr;
    float3* d_wsu2 = nullptr;
    float4* d_U = nullptr;
    uint32_t* d_rng = nullptr;
    uint8_t* d_outb = nullptr;
    uint32_t* h_canary = nullptr;
    uint32_t* d_canary = nullptr;

    CUDA_CHECK(cudaMalloc(&d_byte, B));
    CUDA_CHECK(cudaMalloc(&d_W, h_W.size() * sizeof(uint4)));
    CUDA_CHECK(cudaMalloc(&d_Wsc, h_Wsc.size() * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_wsu2, h_wsu2.size() * sizeof(float3)));
    CUDA_CHECK(cudaMalloc(&d_kvk, h_kvk.size() * sizeof(uint4)));
    CUDA_CHECK(cudaMalloc(&d_kvv, h_kvv.size() * sizeof(uint4)));
    CUDA_CHECK(cudaMalloc(&d_rng, h_rng.size() * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_U, h_U.size() * sizeof(float4)));
    CUDA_CHECK(cudaMalloc(&d_hid, B * 512 * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_log, B * 256 * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_outb, B));
    CUDA_CHECK(cudaMalloc(&d_score, B * sizeof(float)));
    CUDA_CHECK(cudaHostAlloc(&h_canary, sizeof(uint32_t), cudaHostAllocMapped));
    CUDA_CHECK(cudaHostGetDevicePointer(&d_canary, h_canary, 0));

    CUDA_CHECK(cudaMemcpy(d_byte, h_byte.data(), B, cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_W, h_W.data(), h_W.size() * sizeof(uint4), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_Wsc, h_Wsc.data(), h_Wsc.size() * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_wsu2, h_wsu2.data(), h_wsu2.size() * sizeof(float3), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_kvk, h_kvk.data(), h_kvk.size() * sizeof(uint4), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_kvv, h_kvv.data(), h_kvv.size() * sizeof(uint4), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_rng, h_rng.data(), h_rng.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_U, h_U.data(), h_U.size() * sizeof(float4), cudaMemcpyHostToDevice));

    V3D512Result res{};

    // 1. Clean run + dense FP64 FWHT_256 parity
    *h_canary = 0u;
    CUDA_CHECK(cudaError_t(launch_s117_uniform_cell_16warp_d512_v3(
        d_byte, d_W, d_Wsc, reinterpret_cast<const float*>(d_wsu2), d_kvk, d_kvv, d_rng,
        reinterpret_cast<float*>(d_U), d_hid, d_log, d_outb, d_score, d_canary,
        cayley_t, temperature, L, 1, B, 0)));
    CUDA_CHECK(cudaDeviceSynchronize());
    res.clean_canary = *h_canary; // ZERO cudaMemcpy!

    std::vector<float> clean_hid(512), clean_log(256);
    CUDA_CHECK(cudaMemcpy(clean_hid.data(), d_hid, 512 * sizeof(float), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(clean_log.data(), d_log, 256 * sizeof(float), cudaMemcpyDeviceToHost));
    res.fwht_max_err = dense_fwht256_bent4_max_err(clean_hid, clean_log);

    // 2. 16/16 single-bit SEC flip across all 16 warps (must repair 0.0 bit-exact + fire .sys canary == 16!)
    std::vector<uint4> h_W_sec = h_W;
    for (int w = 0; w < 16; ++w) {
        int l = w % L;
        int half_idx = w & 1;
        int lane = (w * 7 + 3) & 31;
        int bit16 = (w * 5 + 1) & 15;
        flip_lsb_in_uint4(h_W_sec[(l * 16 + w) * 64 + half_idx * 32 + lane], bit16);
    }
    CUDA_CHECK(cudaMemcpy(d_W, h_W_sec.data(), h_W_sec.size() * sizeof(uint4), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_U, h_U.data(), h_U.size() * sizeof(float4), cudaMemcpyHostToDevice));
    *h_canary = 0u;
    CUDA_CHECK(cudaError_t(launch_s117_uniform_cell_16warp_d512_v3(
        d_byte, d_W, d_Wsc, reinterpret_cast<const float*>(d_wsu2), d_kvk, d_kvv, d_rng,
        reinterpret_cast<float*>(d_U), d_hid, d_log, d_outb, d_score, d_canary,
        cayley_t, temperature, L, 1, B, 0)));
    CUDA_CHECK(cudaDeviceSynchronize());
    res.sec16_canary = *h_canary; // ZERO cudaMemcpy!

    std::vector<float> sec_hid(512), sec_log(256);
    CUDA_CHECK(cudaMemcpy(sec_hid.data(), d_hid, 512 * sizeof(float), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(sec_log.data(), d_log, 256 * sizeof(float), cudaMemcpyDeviceToHost));
    for (int i = 0; i < 512; ++i) {
        double d = std::fabs(double(sec_hid[i]) - double(clean_hid[i]));
        if (d > res.sec16_hidden_max_err) res.sec16_hidden_max_err = d;
    }
    for (int i = 0; i < 256; ++i) {
        double d = std::fabs(double(sec_log[i]) - double(clean_log[i]));
        if (d > res.sec16_logits_max_err) res.sec16_logits_max_err = d;
    }

    // 3. 1/1 double-bit DED flip (must be caught by 0-POPC dual-SWAR + increment .sys canary == 1!)
    std::vector<uint4> h_W_ded = h_W;
    flip_lsb_in_uint4(h_W_ded[(3 * 16 + 5) * 64 + 1 * 32 + 11], 2);
    flip_lsb_in_uint4(h_W_ded[(3 * 16 + 5) * 64 + 1 * 32 + 11], 9);
    CUDA_CHECK(cudaMemcpy(d_W, h_W_ded.data(), h_W_ded.size() * sizeof(uint4), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_U, h_U.data(), h_U.size() * sizeof(float4), cudaMemcpyHostToDevice));
    *h_canary = 0u;
    CUDA_CHECK(cudaError_t(launch_s117_uniform_cell_16warp_d512_v3(
        d_byte, d_W, d_Wsc, reinterpret_cast<const float*>(d_wsu2), d_kvk, d_kvv, d_rng,
        reinterpret_cast<float*>(d_U), d_hid, d_log, d_outb, d_score, d_canary,
        cayley_t, temperature, L, 1, B, 0)));
    CUDA_CHECK(cudaDeviceSynchronize());
    res.ded_canary = *h_canary; // ZERO cudaMemcpy!

    // Restore clean weights + lock GPU at P0 before timing
    CUDA_CHECK(cudaMemcpy(d_W, h_W.data(), h_W.size() * sizeof(uint4), cudaMemcpyHostToDevice));
    for (int i = 0; i < 4096; ++i) {
        launch_s117_uniform_cell_16warp_d512_v3(
            d_byte, d_W, d_Wsc, reinterpret_cast<const float*>(d_wsu2), d_kvk, d_kvv, d_rng,
            reinterpret_cast<float*>(d_U), d_hid, nullptr, d_outb, d_score, d_canary,
            cayley_t, temperature, L, 1, B, 0);
    }
    CUDA_CHECK(cudaDeviceSynchronize());

    auto time_stream = [&](int run_lm, int n_toks) -> double {
        for (int i = 0; i < 512; ++i) {
            launch_s117_uniform_cell_16warp_d512_v3(
                d_byte, d_W, d_Wsc, reinterpret_cast<const float*>(d_wsu2), d_kvk, d_kvv, d_rng,
                reinterpret_cast<float*>(d_U), d_hid, nullptr, d_outb, d_score, d_canary,
                cayley_t, temperature, L, run_lm, B, 0);
        }
        CUDA_CHECK(cudaDeviceSynchronize());
        cudaEvent_t t0, t1;
        CUDA_CHECK(cudaEventCreate(&t0));
        CUDA_CHECK(cudaEventCreate(&t1));
        CUDA_CHECK(cudaEventRecord(t0));
        for (int i = 0; i < n_toks; ++i) {
            launch_s117_uniform_cell_16warp_d512_v3(
                d_byte, d_W, d_Wsc, reinterpret_cast<const float*>(d_wsu2), d_kvk, d_kvv, d_rng,
                reinterpret_cast<float*>(d_U), d_hid, nullptr, d_outb, d_score, d_canary,
                cayley_t, temperature, L, run_lm, B, 0);
        }
        CUDA_CHECK(cudaEventRecord(t1));
        CUDA_CHECK(cudaEventSynchronize(t1));
        float ms = 0.0f;
        CUDA_CHECK(cudaEventElapsedTime(&ms, t0, t1));
        CUDA_CHECK(cudaEventDestroy(t0));
        CUDA_CHECK(cudaEventDestroy(t1));
        return (double(ms) * 1000.0) / double(n_toks);
    };

    auto time_graph = [&](int run_lm, int n_toks, double* out_mj_per_tok) -> double {
        cudaStream_t cap_s = nullptr;
        CUDA_CHECK(cudaStreamCreate(&cap_s));
        const int batch_g = 64;
        const int reps = n_toks / batch_g;
        cudaGraph_t graph = nullptr;
        cudaGraphExec_t exec = nullptr;
        CUDA_CHECK(cudaStreamBeginCapture(cap_s, cudaStreamCaptureModeGlobal));
        for (int i = 0; i < batch_g; ++i) {
            launch_s117_uniform_cell_16warp_d512_v3(
                d_byte, d_W, d_Wsc, reinterpret_cast<const float*>(d_wsu2), d_kvk, d_kvv, d_rng,
                reinterpret_cast<float*>(d_U), d_hid, nullptr, d_outb, d_score, d_canary,
                cayley_t, temperature, L, run_lm, B, cap_s);
        }
        CUDA_CHECK(cudaStreamEndCapture(cap_s, &graph));
        CUDA_CHECK(cudaGraphInstantiate(&exec, graph, nullptr, nullptr, 0));

        for (int r = 0; r < 16; ++r) CUDA_CHECK(cudaGraphLaunch(exec, cap_s));
        CUDA_CHECK(cudaStreamSynchronize(cap_s));

        cudaEvent_t t0, t1;
        CUDA_CHECK(cudaEventCreate(&t0));
        CUDA_CHECK(cudaEventCreate(&t1));
        unsigned long long e0 = nvml.read_mj();
        CUDA_CHECK(cudaEventRecord(t0, cap_s));
        for (int r = 0; r < reps; ++r) CUDA_CHECK(cudaGraphLaunch(exec, cap_s));
        CUDA_CHECK(cudaEventRecord(t1, cap_s));
        CUDA_CHECK(cudaEventSynchronize(t1));
        unsigned long long e1 = nvml.read_mj();
        float ms = 0.0f;
        CUDA_CHECK(cudaEventElapsedTime(&ms, t0, t1));
        if (out_mj_per_tok) {
            *out_mj_per_tok = (e1 >= e0 && e0 > 0ULL) ? (double(e1 - e0) / double(n_toks)) : 0.0;
        }
        CUDA_CHECK(cudaEventDestroy(t0));
        CUDA_CHECK(cudaEventDestroy(t1));
        CUDA_CHECK(cudaGraphExecDestroy(exec));
        CUDA_CHECK(cudaGraphDestroy(graph));
        CUDA_CHECK(cudaStreamDestroy(cap_s));
        return (double(ms) * 1000.0) / double(n_toks);
    };

    res.cellop_us_2048       = time_stream(0, 2048);
    res.e2e_us_2048          = time_stream(1, 2048);
    res.cellop_us_8192       = time_stream(0, 8192);
    res.e2e_us_8192          = time_stream(1, 8192);
    res.cellop_graph_us_8192 = time_graph(0, 8192, nullptr);
    res.e2e_graph_us_8192    = time_graph(1, 16384, &res.e2e_graph_mj_per_tok);

    CUDA_CHECK(cudaFreeHost(h_canary));
    CUDA_CHECK(cudaFree(d_byte));
    CUDA_CHECK(cudaFree(d_W));
    CUDA_CHECK(cudaFree(d_Wsc));
    CUDA_CHECK(cudaFree(d_wsu2));
    CUDA_CHECK(cudaFree(d_kvk));
    CUDA_CHECK(cudaFree(d_kvv));
    CUDA_CHECK(cudaFree(d_rng));
    CUDA_CHECK(cudaFree(d_U));
    CUDA_CHECK(cudaFree(d_hid));
    CUDA_CHECK(cudaFree(d_log));
    CUDA_CHECK(cudaFree(d_outb));
    CUDA_CHECK(cudaFree(d_score));
    return res;
}

struct WmmaBwdResult {
    double parity_gz_max_err;
    double parity_gx_geo_max_err;
    double parity_gxt_sfast_max_err;
    double parity_gS_out_max_err;
    double ms_12layers;
    double tok_per_sec;
    double mj_per_12layers;
    double speedup_vs_choice_b;
};

static WmmaBwdResult bench_chunk32_bwd_wmma(const NvmlEnergyReader& nvml) {
    WmmaBwdResult res{};
    uint64_t rng = 0x51170061BEEFULL;
    const float cayley_t = 0.25f, gamma = 0.90f, eta = 0.15f, eps = 1e-12f;
    const double t2 = double(cayley_t) * double(cayley_t);
    const double c_st = (1.0 - t2) / (1.0 + t2);
    const double s_st = (2.0 * double(cayley_t)) / (1.0 + t2);

    // 1. Multi-chunk exact FP64 reference parity (B=2, H=2 -> BH=4, n_chunks=3 -> T=96, D=64)
    {
        const int B = 2, H = 2, BH = B * H, NC = 3, T = NC * 32, D = H * 32;
        std::vector<float> h_x(B * T * D), h_xt(B * T * D), h_zs(B * T * D), h_gy(B * T * D);
        std::vector<float> h_Sck(NC * BH * 1024), h_gSin(BH * 1024);
        for (int b = 0; b < B; ++b) {
            for (int t = 0; t < T; ++t) {
                for (int h = 0; h < H; ++h) {
                    double n2 = 0.0;
                    for (int i = 0; i < 32; ++i) {
                        float v = rand_uniform(rng, -1.0f, 1.0f);
                        h_x[(b * T + t) * D + h * 32 + i] = v;
                        n2 += double(v) * double(v);
                    }
                    double inv = 1.0 / std::sqrt(n2 + 1e-12);
                    for (int i = 0; i < 32; ++i) {
                        int idx = (b * T + t) * D + h * 32 + i;
                        h_x[idx]  = float(double(h_x[idx]) * inv);
                        h_xt[idx] = rand_uniform(rng, -0.5f, 0.5f);
                        h_zs[idx] = rand_uniform(rng, -0.4f, 0.4f);
                        h_gy[idx] = rand_uniform(rng, -0.4f, 0.4f);
                    }
                }
            }
        }
        for (auto& v : h_gSin) v = rand_uniform(rng, -0.2f, 0.2f);
        // Generate consistent S checkpoints by forward recurrence in FP64
        std::vector<double> S_ref(BH * 1024);
        for (auto& v : S_ref) v = double(rand_uniform(rng, -0.12f, 0.12f));

        std::vector<double> ref_gz(B * T * D), ref_gxg(B * T * D), ref_gxt(B * T * D);
        std::vector<double> ref_gS(BH * 1024);
        for (int i = 0; i < BH * 1024; ++i) ref_gS[i] = double(h_gSin[i]);

        // Store per-step S_t for exact unchunked FP64 backward
        std::vector<double> S_all(BH * T * 1024);
        std::vector<double> sp_all(B * T * D);
        for (int bh = 0; bh < BH; ++bh) {
            int b = bh / H, h = bh % H;
            std::vector<double> S(S_ref.begin() + bh * 1024, S_ref.begin() + (bh + 1) * 1024);
            for (int t = 0; t < T; ++t) {
                if ((t & 31) == 0) {
                    int ch = t >> 5;
                    for (int k = 0; k < 1024; ++k) h_Sck[(ch * BH + bh) * 1024 + k] = float(S[k]);
                }
                std::memcpy(&S_all[(bh * T + t) * 1024], S.data(), 1024 * sizeof(double));
                int off = (b * T + t) * D + h * 32;
                double sp[32], z[32], v[32], err[32];
                double zx = 0.0, vv = 0.0;
                for (int r = 0; r < 32; ++r) {
                    double s = 0.0;
                    for (int c = 0; c < 32; ++c) s += S[r * 32 + c] * double(h_xt[off + c]);
                    sp[r] = s;
                    sp_all[off + r] = s;
                    z[r] = double(h_zs[off + r]) + s;
                    zx += z[r] * double(h_x[off + r]);
                }
                for (int r = 0; r < 32; ++r) {
                    v[r] = z[r] - zx * double(h_x[off + r]);
                    vv += v[r] * v[r];
                }
                double v_inv = 1.0 / std::sqrt(vv + double(eps));
                for (int r = 0; r < 32; ++r) {
                    err[r] = (c_st * double(h_x[off + r]) + s_st * (v[r] * v_inv)) - sp[r];
                }
                for (int r = 0; r < 32; ++r) {
                    double er = double(eta) * err[r];
                    for (int c = 0; c < 32; ++c) {
                        S[r * 32 + c] = double(gamma) * S[r * 32 + c] + er * double(h_xt[off + c]);
                    }
                }
            }
            // Exact unchunked FP64 backward t = T-1 -> 0
            std::vector<double> gS(ref_gS.begin() + bh * 1024, ref_gS.begin() + (bh + 1) * 1024);
            for (int t = T - 1; t >= 0; --t) {
                int off = (b * T + t) * D + h * 32;
                const double* S_t = &S_all[(bh * T + t) * 1024];
                double ge[32], z[32], v[32], gu[32], gv[32], gz[32], err[32];
                double zx = 0.0, vv = 0.0;
                for (int r = 0; r < 32; ++r) {
                    double s = 0.0;
                    for (int c = 0; c < 32; ++c) s += gS[r * 32 + c] * double(h_xt[off + c]);
                    ge[r] = double(eta) * s;
                    z[r] = double(h_zs[off + r]) + sp_all[off + r];
                    zx += z[r] * double(h_x[off + r]);
                }
                for (int r = 0; r < 32; ++r) {
                    v[r] = z[r] - zx * double(h_x[off + r]);
                    vv += v[r] * v[r];
                }
                double v_inv = 1.0 / std::sqrt(vv + double(eps));
                double v_inv3 = v_inv * v_inv * v_inv;
                double guv = 0.0, gvx = 0.0;
                for (int r = 0; r < 32; ++r) {
                    err[r] = (c_st * double(h_x[off + r]) + s_st * (v[r] * v_inv)) - sp_all[off + r];
                    gu[r] = s_st * (double(h_gy[off + r]) + ge[r]);
                    guv += gu[r] * v[r];
                }
                for (int r = 0; r < 32; ++r) {
                    gv[r] = v_inv * gu[r] - (v_inv3 * guv) * v[r];
                    gvx += gv[r] * double(h_x[off + r]);
                }
                double vt[32];
                for (int r = 0; r < 32; ++r) {
                    gz[r] = gv[r] - gvx * double(h_x[off + r]);
                    ref_gz[off + r] = gz[r];
                    ref_gxg[off + r] = c_st * (double(h_gy[off + r]) + ge[r]) - zx * gv[r] - gvx * z[r];
                    vt[r] = gz[r] - ge[r];
                }
                for (int c = 0; c < 32; ++c) {
                    double s1 = 0.0, s2 = 0.0;
                    for (int r = 0; r < 32; ++r) {
                        s1 += S_t[r * 32 + c] * vt[r];
                        s2 += gS[r * 32 + c] * err[r];
                    }
                    ref_gxt[off + c] = s1 + double(eta) * s2;
                }
                for (int r = 0; r < 32; ++r) {
                    for (int c = 0; c < 32; ++c) {
                        gS[r * 32 + c] = double(gamma) * gS[r * 32 + c] + vt[r] * double(h_xt[off + c]);
                    }
                }
            }
            std::memcpy(&ref_gS[bh * 1024], gS.data(), 1024 * sizeof(double));
        }

        float *d_x, *d_xt, *d_zs, *d_Sck, *d_gy, *d_gSin, *d_gz, *d_gxt, *d_gxg, *d_gSout;
        size_t seq_bytes = size_t(B) * T * D * sizeof(float);
        CUDA_CHECK(cudaMalloc(&d_x, seq_bytes));
        CUDA_CHECK(cudaMalloc(&d_xt, seq_bytes));
        CUDA_CHECK(cudaMalloc(&d_zs, seq_bytes));
        CUDA_CHECK(cudaMalloc(&d_Sck, h_Sck.size() * sizeof(float)));
        CUDA_CHECK(cudaMalloc(&d_gy, seq_bytes));
        CUDA_CHECK(cudaMalloc(&d_gSin, h_gSin.size() * sizeof(float)));
        CUDA_CHECK(cudaMalloc(&d_gz, seq_bytes));
        CUDA_CHECK(cudaMalloc(&d_gxt, seq_bytes));
        CUDA_CHECK(cudaMalloc(&d_gxg, seq_bytes));
        CUDA_CHECK(cudaMalloc(&d_gSout, h_gSin.size() * sizeof(float)));

        CUDA_CHECK(cudaMemcpy(d_x, h_x.data(), seq_bytes, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_xt, h_xt.data(), seq_bytes, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_zs, h_zs.data(), seq_bytes, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_Sck, h_Sck.data(), h_Sck.size() * sizeof(float), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_gy, h_gy.data(), seq_bytes, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_gSin, h_gSin.data(), h_gSin.size() * sizeof(float), cudaMemcpyHostToDevice));

        CUDA_CHECK(cudaError_t(launch_s117_chunk32_bwd_wmma(
            d_x, d_xt, d_zs, d_Sck, d_gy, d_gSin, d_gz, d_gxt, d_gxg, d_gSout,
            cayley_t, gamma, eta, eps, H, T * D, D, NC, BH, 0)));
        CUDA_CHECK(cudaDeviceSynchronize());

        std::vector<float> got_gz(B * T * D), got_gxt(B * T * D), got_gxg(B * T * D), got_gS(BH * 1024);
        CUDA_CHECK(cudaMemcpy(got_gz.data(), d_gz, seq_bytes, cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(got_gxt.data(), d_gxt, seq_bytes, cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(got_gxg.data(), d_gxg, seq_bytes, cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(got_gS.data(), d_gSout, h_gSin.size() * sizeof(float), cudaMemcpyDeviceToHost));

        for (size_t i = 0; i < ref_gz.size(); ++i) {
            res.parity_gz_max_err        = std::fmax(res.parity_gz_max_err, std::fabs(double(got_gz[i]) - ref_gz[i]));
            res.parity_gx_geo_max_err    = std::fmax(res.parity_gx_geo_max_err, std::fabs(double(got_gxg[i]) - ref_gxg[i]));
            res.parity_gxt_sfast_max_err = std::fmax(res.parity_gxt_sfast_max_err, std::fabs(double(got_gxt[i]) - ref_gxt[i]));
        }
        for (size_t i = 0; i < ref_gS.size(); ++i) {
            res.parity_gS_out_max_err = std::fmax(res.parity_gS_out_max_err, std::fabs(double(got_gS[i]) - ref_gS[i]));
        }

        CUDA_CHECK(cudaFree(d_x));
        CUDA_CHECK(cudaFree(d_xt));
        CUDA_CHECK(cudaFree(d_zs));
        CUDA_CHECK(cudaFree(d_Sck));
        CUDA_CHECK(cudaFree(d_gy));
        CUDA_CHECK(cudaFree(d_gSin));
        CUDA_CHECK(cudaFree(d_gz));
        CUDA_CHECK(cudaFree(d_gxt));
        CUDA_CHECK(cudaFree(d_gxg));
        CUDA_CHECK(cudaFree(d_gSout));
    }

    // 2. Live RTX 3080 Throughput Bench: B=4, T=8192 (n_chunks=256), D=512 (H=16), L=12, stride_t=512!
    {
        const int B = 4, T = 8192, D = 512, H = 16, BH = B * H, NC = T / 32, L = 12;
        size_t seq_n = size_t(B) * T * D;
        size_t seq_bytes = seq_n * sizeof(float);
        size_t ckpt_bytes = size_t(NC) * BH * 1024 * sizeof(float);
        size_t gS_bytes = size_t(BH) * 1024 * sizeof(float);

        float *d_x, *d_xt, *d_zs, *d_Sck, *d_gy, *d_gSin, *d_gz, *d_gxt, *d_gxg, *d_gSout;
        CUDA_CHECK(cudaMalloc(&d_x, seq_bytes));
        CUDA_CHECK(cudaMalloc(&d_xt, seq_bytes));
        CUDA_CHECK(cudaMalloc(&d_zs, seq_bytes));
        CUDA_CHECK(cudaMalloc(&d_Sck, ckpt_bytes));
        CUDA_CHECK(cudaMalloc(&d_gy, seq_bytes));
        CUDA_CHECK(cudaMalloc(&d_gSin, gS_bytes));
        CUDA_CHECK(cudaMalloc(&d_gz, seq_bytes));
        CUDA_CHECK(cudaMalloc(&d_gxt, seq_bytes));
        CUDA_CHECK(cudaMalloc(&d_gxg, seq_bytes));
        CUDA_CHECK(cudaMalloc(&d_gSout, gS_bytes));

        // Fill with finite deterministic non-zero values via cudaMemset (pattern 0x3d = ~0.03 in fp32)
        CUDA_CHECK(cudaMemset(d_x, 0x3d, seq_bytes));
        CUDA_CHECK(cudaMemset(d_xt, 0x3c, seq_bytes));
        CUDA_CHECK(cudaMemset(d_zs, 0x3c, seq_bytes));
        CUDA_CHECK(cudaMemset(d_Sck, 0x3b, ckpt_bytes));
        CUDA_CHECK(cudaMemset(d_gy, 0x3c, seq_bytes));
        CUDA_CHECK(cudaMemset(d_gSin, 0x3b, gS_bytes));

        for (int w = 0; w < 3; ++w) {
            for (int l = 0; l < L; ++l) {
                launch_s117_chunk32_bwd_wmma(
                    d_x, d_xt, d_zs, d_Sck, d_gy, d_gSin, d_gz, d_gxt, d_gxg, d_gSout,
                    cayley_t, gamma, eta, eps, H, T * D, D, NC, BH, 0);
            }
        }
        CUDA_CHECK(cudaDeviceSynchronize());

        const int iters = 20;
        cudaEvent_t t0, t1;
        CUDA_CHECK(cudaEventCreate(&t0));
        CUDA_CHECK(cudaEventCreate(&t1));
        unsigned long long e0 = nvml.read_mj();
        CUDA_CHECK(cudaEventRecord(t0));
        for (int it = 0; it < iters; ++it) {
            for (int l = 0; l < L; ++l) {
                launch_s117_chunk32_bwd_wmma(
                    d_x, d_xt, d_zs, d_Sck, d_gy, d_gSin, d_gz, d_gxt, d_gxg, d_gSout,
                    cayley_t, gamma, eta, eps, H, T * D, D, NC, BH, 0);
            }
        }
        CUDA_CHECK(cudaEventRecord(t1));
        CUDA_CHECK(cudaEventSynchronize(t1));
        unsigned long long e1 = nvml.read_mj();
        float total_ms = 0.0f;
        CUDA_CHECK(cudaEventElapsedTime(&total_ms, t0, t1));
        CUDA_CHECK(cudaEventDestroy(t0));
        CUDA_CHECK(cudaEventDestroy(t1));

        res.ms_12layers = double(total_ms) / double(iters);
        res.tok_per_sec = double(B * T) / (res.ms_12layers * 1e-3);
        res.mj_per_12layers = (e1 >= e0 && e0 > 0ULL) ? (double(e1 - e0) / double(iters)) : 0.0;
        res.speedup_vs_choice_b = 532.06 / res.ms_12layers;

        CUDA_CHECK(cudaFree(d_x));
        CUDA_CHECK(cudaFree(d_xt));
        CUDA_CHECK(cudaFree(d_zs));
        CUDA_CHECK(cudaFree(d_Sck));
        CUDA_CHECK(cudaFree(d_gy));
        CUDA_CHECK(cudaFree(d_gSin));
        CUDA_CHECK(cudaFree(d_gz));
        CUDA_CHECK(cudaFree(d_gxt));
        CUDA_CHECK(cudaFree(d_gxg));
        CUDA_CHECK(cudaFree(d_gSout));
    }
    return res;
}

} // namespace

int main() {
    cudaDeviceProp prop{};
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));
    NvmlEnergyReader nvml;

    V3D512Result d512 = bench_v3_d512(nvml);
    WmmaBwdResult wmma = bench_chunk32_bwd_wmma(nvml);

    const bool d512_ok = (d512.fwht_max_err < 1e-5) &&
                         (d512.sec16_hidden_max_err == 0.0) &&
                         (d512.sec16_logits_max_err == 0.0) &&
                         (d512.clean_canary == 0u) &&
                         (d512.sec16_canary == 16u) &&
                         (d512.ded_canary == 1u);
    const bool wmma_ok = (wmma.parity_gz_max_err < 2e-3) &&
                         (wmma.parity_gx_geo_max_err < 2e-3) &&
                         (wmma.parity_gxt_sfast_max_err < 2e-3) &&
                         (wmma.parity_gS_out_max_err < 5e-3);

    std::printf(
        "{\n"
        "  \"schema\": \"holosphere.track_s117.v3_frontier_live_bench.v1\",\n"
        "  \"device\": \"%s\",\n"
        "  \"sm\": \"%d.%d\",\n"
        "  \"v3_d512\": {\n"
        "    \"fwht256_max_abs_err\": %.6e,\n"
        "    \"sec16_hidden_max_abs_err\": %.6e,\n"
        "    \"sec16_logits_max_abs_err\": %.6e,\n"
        "    \"clean_canary\": %u,\n"
        "    \"sec16_canary\": %u,\n"
        "    \"ded_canary\": %u,\n"
        "    \"cellop_us_per_tok_2048\": %.4f,\n"
        "    \"e2e_us_per_tok_2048\": %.4f,\n"
        "    \"cellop_us_per_tok_8192\": %.4f,\n"
        "    \"e2e_us_per_tok_8192\": %.4f,\n"
        "    \"e2e_tok_per_sec_8192\": %.2f,\n"
        "    \"cellop_graph_us_per_tok_8192\": %.4f,\n"
        "    \"e2e_graph_us_per_tok_16384\": %.4f,\n"
        "    \"e2e_graph_tok_per_sec_16384\": %.2f,\n"
        "    \"e2e_graph_mj_per_tok\": %.4f,\n"
        "    \"parity_pass\": %s\n"
        "  },\n"
        "  \"chunk32_bwd_wmma\": {\n"
        "    \"parity_T96_3chunks_gz_max_err\": %.6e,\n"
        "    \"parity_T96_3chunks_gx_geo_max_err\": %.6e,\n"
        "    \"parity_T96_3chunks_gxt_sfast_max_err\": %.6e,\n"
        "    \"parity_T96_3chunks_gS_out_max_err\": %.6e,\n"
        "    \"B4_T8192_D512_L12_ms\": %.4f,\n"
        "    \"B4_T8192_D512_L12_tok_per_sec\": %.2f,\n"
        "    \"B4_T8192_D512_L12_mj\": %.2f,\n"
        "    \"speedup_vs_choice_b_532ms\": %.4f,\n"
        "    \"parity_pass\": %s\n"
        "  },\n"
        "  \"all_parity_pass\": %s\n"
        "}\n",
        prop.name, prop.major, prop.minor,
        d512.fwht_max_err, d512.sec16_hidden_max_err, d512.sec16_logits_max_err,
        d512.clean_canary, d512.sec16_canary, d512.ded_canary,
        d512.cellop_us_2048, d512.e2e_us_2048, d512.cellop_us_8192, d512.e2e_us_8192,
        1e6 / d512.e2e_us_8192,
        d512.cellop_graph_us_8192, d512.e2e_graph_us_8192,
        1e6 / d512.e2e_graph_us_8192, d512.e2e_graph_mj_per_tok,
        d512_ok ? "true" : "false",
        wmma.parity_gz_max_err, wmma.parity_gx_geo_max_err,
        wmma.parity_gxt_sfast_max_err, wmma.parity_gS_out_max_err,
        wmma.ms_12layers, wmma.tok_per_sec, wmma.mj_per_12layers, wmma.speedup_vs_choice_b,
        wmma_ok ? "true" : "false",
        (d512_ok && wmma_ok) ? "true" : "false"
    );
    return (d512_ok && wmma_ok) ? 0 : 1;
}
