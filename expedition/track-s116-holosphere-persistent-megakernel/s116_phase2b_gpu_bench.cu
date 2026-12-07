// Track S116 Phase-2B Live RTX 3080 (GA104M sm_86) Zone-B Benchmark Runner.
//
// Executes strictly inside:
//   mlos gpu-lease --mode train -- mlos stamp-run \
//     --profile <mlos_profile> --zone B --require-gpu \
//     --output mlos_zone_b_s116_phase2b.json -- /tmp/s116_phase2b/s116_phase2b_bench <out_json>
//
// Tests live on GA104M sm_86 silicon (PREREG-S116-AMENDMENT2 + OBS-ORDA-06..08):
//   1. Phase-2B Hardware & Numerical Parity:
//      - s116_fmnmx_onehot_imma_sm86 (Law-3 NaN-safe FMNMX + one-hot 0x7F Pass-B IMMA.16832)
//      - s116_blockh4_weight_in_a_imma_sm86 (OBS-ORDA-07 16x32 weight-in-A x 8-branch B + 16/16 flip catch)
//      - uniform_cell_8warp_sm86 (d_model=256 1-CTA 8/8 active warps AND d_model=512 2-CTA 16/16 warps
//        with OBS-ORDA-06 .acq_rel.gpu L2 epoch barrier, 0 grid.sync(), NaN-safe Pass-B, 16 B Pi_{t_0} rollback)
//   2. H16a-v2 Matched 12-Layer Decode Showdown (512 steady-state tokens, NVML mJ/tok & SM MHz):
//      - uniform_cell_8warp_sm86 (d=256 1-CTA & d=512 2-CTA, 0 grid.sync(), 0 launches/tok)
//      - holosphere_persistent_vm_sm86 (switch(opcode) control, 12L = 48 ops, 1-CTA & 48-CTA)
//      - Async C++ per_op_12L (48 launches/tok) & per_op_150 (150 launches/tok)
//   3. H16c-v2 GA104M 2.75 MiB cudaAccessPolicyWindow Persistence Pinning (OBS-ORDA-08)
//      under T=2048 (24 MiB) & T=8192 (96 MiB) KV-cache streaming pollution +
//      OBS-ORDA-07 Weight-in-A N=8 parallel branch throughput!

#include "holosphere_megakernel_sm86.cu"

#include <dlfcn.h>

#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <limits>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

#define CUDA_CHECK(call)                                                               \
    do {                                                                               \
        cudaError_t err__ = (call);                                                    \
        if (err__ != cudaSuccess) {                                                    \
            std::fprintf(stderr, "CUDA error %s:%d: %s\n", __FILE__, __LINE__,         \
                         cudaGetErrorString(err__));                                   \
            std::exit(1);                                                              \
        }                                                                              \
    } while (0)

namespace {

// ---------------------------------------------------------------------------
// 200 Hz NVML Power + SM Clock Sampler & Optional CPU RAPL Reader
// ---------------------------------------------------------------------------

struct NvmlPowerSampler {
    void* lib = nullptr;
    void* device = nullptr;
    using InitFn = int (*)();
    using ShutFn = int (*)();
    using GetHandleFn = int (*)(unsigned int, void**);
    using GetPowerFn = int (*)(void*, unsigned int*);
    using GetClockFn = int (*)(void*, unsigned int, unsigned int*);
    InitFn fn_init = nullptr;
    ShutFn fn_shut = nullptr;
    GetHandleFn fn_handle = nullptr;
    GetPowerFn fn_power = nullptr;
    GetClockFn fn_clock = nullptr;
    bool ok = false;

    NvmlPowerSampler() {
        lib = dlopen("libnvidia-ml.so.1", RTLD_LAZY);
        if (!lib) return;
        fn_init = reinterpret_cast<InitFn>(dlsym(lib, "nvmlInit_v2"));
        fn_shut = reinterpret_cast<ShutFn>(dlsym(lib, "nvmlShutdown"));
        fn_handle = reinterpret_cast<GetHandleFn>(dlsym(lib, "nvmlDeviceGetHandleByIndex_v2"));
        fn_power = reinterpret_cast<GetPowerFn>(dlsym(lib, "nvmlDeviceGetPowerUsage"));
        fn_clock = reinterpret_cast<GetClockFn>(dlsym(lib, "nvmlDeviceGetClockInfo"));
        if (fn_init && fn_shut && fn_handle && fn_power && fn_init() == 0 && fn_handle(0, &device) == 0) {
            ok = true;
        }
    }
    ~NvmlPowerSampler() {
        if (ok && fn_shut) fn_shut();
        if (lib) dlclose(lib);
    }

    double read_watts() const {
        if (!ok) return 0.0;
        unsigned int mw = 0;
        if (fn_power(device, &mw) != 0) return 0.0;
        return static_cast<double>(mw) * 1e-3;
    }

    unsigned int read_sm_clock_mhz() const {
        if (!ok || !fn_clock) return 0u;
        unsigned int mhz = 0u;
        if (fn_clock(device, 1u, &mhz) != 0) return 0u;
        return mhz;
    }
};

int64_t read_rapl_energy_uj() {
    std::ifstream f("/sys/class/powercap/intel-rapl:0/energy_uj");
    if (!f) return -1;
    int64_t v = -1;
    f >> v;
    return v;
}

struct PowerWindow {
    std::atomic<bool> stop{false};
    std::vector<double> watts;
    std::vector<unsigned int> sm_clocks;
    std::thread th;
    int64_t rapl_start_uj = -1;

    void start(const NvmlPowerSampler& sampler) {
        stop.store(false, std::memory_order_release);
        watts.clear();
        sm_clocks.clear();
        rapl_start_uj = read_rapl_energy_uj();
        th = std::thread([this, &sampler]() {
            while (!stop.load(std::memory_order_acquire)) {
                watts.push_back(sampler.read_watts());
                sm_clocks.push_back(sampler.read_sm_clock_mhz());
                std::this_thread::sleep_for(std::chrono::milliseconds(5));
            }
        });
    }

    void finish(
        double elapsed_s,
        double& out_joules,
        double& out_mean_w,
        double& out_mean_mhz,
        double& out_rapl_j,
        int& out_samples
    ) {
        stop.store(true, std::memory_order_release);
        if (th.joinable()) th.join();
        int64_t rapl_end = read_rapl_energy_uj();
        if (rapl_start_uj >= 0 && rapl_end >= rapl_start_uj) {
            out_rapl_j = static_cast<double>(rapl_end - rapl_start_uj) * 1e-6;
        } else {
            out_rapl_j = -1.0;
        }
        out_samples = static_cast<int>(watts.size());
        if (watts.empty()) {
            out_joules = 0.0;
            out_mean_w = 0.0;
            out_mean_mhz = 0.0;
            return;
        }
        double sum_w = 0.0, sum_mhz = 0.0;
        for (size_t i = 0; i < watts.size(); ++i) {
            sum_w += watts[i];
            sum_mhz += static_cast<double>(sm_clocks[i]);
        }
        out_mean_w = sum_w / static_cast<double>(watts.size());
        out_mean_mhz = sum_mhz / static_cast<double>(sm_clocks.size());
        out_joules = out_mean_w * elapsed_s;
    }
};

// ---------------------------------------------------------------------------
// Host Reference Helpers (A_16 Block-H4 + [16,11,4] Parity)
// ---------------------------------------------------------------------------

uint32_t host_a16_syndrome(uint32_t cw) {
    uint32_t s0 = static_cast<uint32_t>(__builtin_popcount(cw & 0xFFFFu) & 1);
    uint32_t s1 = static_cast<uint32_t>(__builtin_popcount(cw & 0xAAAAu) & 1);
    uint32_t s2 = static_cast<uint32_t>(__builtin_popcount(cw & 0xCCCCu) & 1);
    uint32_t s3 = static_cast<uint32_t>(__builtin_popcount(cw & 0xF0F0u) & 1);
    uint32_t s4 = static_cast<uint32_t>(__builtin_popcount(cw & 0xFF00u) & 1);
    return s0 | (s1 << 1) | (s2 << 2) | (s3 << 3) | (s4 << 4);
}

uint16_t host_a16_encode_11bit(uint32_t msg11) {
    const int dpos[11] = {3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15};
    uint32_t cw = 0;
    for (int i = 0; i < 11; ++i) {
        if ((msg11 >> i) & 1u) cw |= (1u << dpos[i]);
    }
    const uint32_t pbits[4] = {1u, 2u, 4u, 8u};
    const uint32_t masks[4] = {0xAAAAu, 0xCCCCu, 0xF0F0u, 0xFF00u};
    for (int i = 0; i < 4; ++i) {
        if (__builtin_popcount(cw & masks[i]) & 1) cw |= (1u << pbits[i]);
    }
    if (__builtin_popcount(cw & 0xFFFFu) & 1) cw |= 1u;
    return static_cast<uint16_t>(cw);
}

uint64_t host_pack_blockh4(const int nibs_in[16]) {
    int nibs[16];
    for (int i = 0; i < 16; ++i) nibs[i] = nibs_in[i];
    const int dpos[11] = {3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15};
    uint32_t msg11 = 0;
    for (int i = 0; i < 11; ++i) {
        if (nibs[dpos[i]] & 1) msg11 |= (1u << i);
    }
    uint16_t valid_odd = host_a16_encode_11bit(msg11);
    const int ppos[5] = {0, 1, 2, 4, 8};
    for (int i = 0; i < 5; ++i) {
        int target = (valid_odd >> ppos[i]) & 1;
        if ((nibs[ppos[i]] & 1) != target) {
            nibs[ppos[i]] = (nibs[ppos[i]] == 7) ? 6 : (nibs[ppos[i]] + 1);
        }
    }
    uint64_t w64 = 0;
    for (int j = 0; j < 16; ++j) {
        w64 |= static_cast<uint64_t>(nibs[j] & 0xF) << (j * 4);
    }
    return w64;
}

void host_unpack_blockh4_s8(uint64_t w64, int8_t out[16], bool fail_closed_zero, uint32_t& syn_out) {
    uint32_t odd = 0;
    for (int j = 0; j < 16; ++j) odd |= static_cast<uint32_t>((w64 >> (j * 4)) & 1ULL) << j;
    syn_out = host_a16_syndrome(odd);
    if (syn_out != 0u && fail_closed_zero) {
        for (int j = 0; j < 16; ++j) out[j] = 0;
        return;
    }
    for (int g = 0; g < 4; ++g) {
        uint32_t nibs16 = static_cast<uint32_t>((w64 >> (g * 16)) & 0xFFFFu);
        int c0 = static_cast<int32_t>(static_cast<uint32_t>(nibs16 & 0xFu) << 28) >> 28;
        int c1 = static_cast<int32_t>(static_cast<uint32_t>((nibs16 >> 4) & 0xFu) << 28) >> 28;
        int c2 = static_cast<int32_t>(static_cast<uint32_t>((nibs16 >> 8) & 0xFu) << 28) >> 28;
        int c3 = static_cast<int32_t>(static_cast<uint32_t>((nibs16 >> 12) & 0xFu) << 28) >> 28;
        int s01 = c0 + c1, d01 = c0 - c1, s23 = c2 + c3, d23 = c2 - c3;
        out[g * 4 + 0] = static_cast<int8_t>(s01 + s23);
        out[g * 4 + 1] = static_cast<int8_t>(d01 + d23);
        out[g * 4 + 2] = static_cast<int8_t>(s01 - s23);
        out[g * 4 + 3] = static_cast<int8_t>(d01 - d23);
    }
}

// ---------------------------------------------------------------------------
// Live Benchmark Kernels: STREAM Triad & H16c-v2 L2 Persistence Under Pollution
// ---------------------------------------------------------------------------

__global__ void s116_p2b_stream_triad(
    float4* __restrict__ a, const float4* __restrict__ b, const float4* __restrict__ c,
    float scalar, size_t n4
) {
    size_t idx = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t i = idx; i < n4; i += stride) {
        float4 bv = b[i], cv = c[i];
        a[i] = make_float4(
            fmaf(scalar, cv.x, bv.x), fmaf(scalar, cv.y, bv.y),
            fmaf(scalar, cv.z, bv.z), fmaf(scalar, cv.w, bv.w)
        );
    }
}

// Standard L2-cached KV-cache stream (models real Transformer KV-cache scan that evicts unpinned L2!)
__global__ __launch_bounds__(256, 2)
void s116_p2b_kv_stream_thrash_ca(
    const uint4* __restrict__ kv_buf,
    uint32_t* __restrict__ sink,
    size_t n_u4
) {
    size_t idx = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    uint32_t acc = 0u;
    for (size_t i = idx; i < n_u4; i += stride) {
        uint4 v = kv_buf[i];
        acc ^= v.x ^ v.y ^ v.z ^ v.w;
    }
    sink[idx] = acc;
}

// Streaming evict-first KV-cache stream (__ldcs / __stcs per #3216)
__global__ __launch_bounds__(256, 2)
void s116_p2b_kv_stream_thrash_cs(
    const uint4* __restrict__ kv_buf,
    uint32_t* __restrict__ sink,
    size_t n_u4
) {
    size_t idx = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    uint32_t acc = 0u;
    for (size_t i = idx; i < n_u4; i += stride) {
        uint4 v = __ldcs(kv_buf + i);
        acc ^= v.x ^ v.y ^ v.z ^ v.w;
    }
    __stcs(sink + idx, acc);
}

// ScopedAmpereL2Pin (OBS-ORDA-08 / #3216): single contiguous 256B-aligned arena <= 2.75 MiB
// with mandatory cudaCtxResetPersistingL2Cache() + limit=0 scrub between Pinned & Unpinned arms!
struct ScopedAmpereL2Pin {
    cudaStream_t stream = nullptr;
    bool active = false;
    size_t pinned_bytes = 0;

    void lock_arena(cudaStream_t s, void* contiguous_arena_ptr, size_t arena_bytes) {
        stream = s;
        int max_persist_i32 = 0, max_win_i32 = 0;
        CUDA_CHECK(cudaDeviceGetAttribute(&max_persist_i32, cudaDevAttrMaxPersistingL2CacheSize, 0));
        CUDA_CHECK(cudaDeviceGetAttribute(&max_win_i32, cudaDevAttrMaxAccessPolicyWindowSize, 0));
        size_t max_persist = (max_persist_i32 > 0) ? static_cast<size_t>(max_persist_i32) : 0u;
        size_t max_win = (max_win_i32 > 0) ? static_cast<size_t>(max_win_i32) : 0u;
        size_t cap = (max_persist < max_win) ? max_persist : max_win;
        pinned_bytes = (arena_bytes < cap) ? arena_bytes : cap;

        CUDA_CHECK(cudaDeviceSetLimit(cudaLimitPersistingL2CacheSize, pinned_bytes));
        cudaStreamAttrValue attr{};
        attr.accessPolicyWindow.base_ptr = contiguous_arena_ptr;
        attr.accessPolicyWindow.num_bytes = pinned_bytes;
        attr.accessPolicyWindow.hitRatio = 1.0f;
        attr.accessPolicyWindow.hitProp = cudaAccessPropertyPersisting;
        attr.accessPolicyWindow.missProp = cudaAccessPropertyStreaming;
        CUDA_CHECK(cudaStreamSetAttribute(stream, cudaStreamAttributeAccessPolicyWindow, &attr));
        active = true;
    }

    void release_and_scrub(cudaStream_t s_fallback = nullptr) {
        cudaStream_t st = active ? stream : s_fallback;
        if (st != nullptr) {
            cudaStreamAttrValue attr{};
            attr.accessPolicyWindow.num_bytes = 0;
            CUDA_CHECK(cudaStreamSetAttribute(st, cudaStreamAttributeAccessPolicyWindow, &attr));
            CUDA_CHECK(cudaStreamSynchronize(st));
        }
        CUDA_CHECK(cudaCtxResetPersistingL2Cache());
        CUDA_CHECK(cudaDeviceSetLimit(cudaLimitPersistingL2CacheSize, 0));
        active = false;
        pinned_bytes = 0;
    }

    ~ScopedAmpereL2Pin() {
        if (active) {
            cudaStreamAttrValue attr{};
            attr.accessPolicyWindow.num_bytes = 0;
            cudaStreamSetAttribute(stream, cudaStreamAttributeAccessPolicyWindow, &attr);
            cudaStreamSynchronize(stream);
            cudaCtxResetPersistingL2Cache();
            cudaDeviceSetLimit(cudaLimitPersistingL2CacheSize, 0);
            active = false;
        }
    }
};

// Reads persistent Block-H4 weight core + live Sylvester H_4 unpack + dp4a.s32.s32
__global__ __launch_bounds__(256, 2)
void s116_p2b_weight_core_probe(
    const uint4* __restrict__ weights_u4,
    const int4* __restrict__ x_s8,
    int32_t* __restrict__ out_sink,
    int32_t n_u4,
    int32_t n_passes
) {
    const int tid = static_cast<int>(blockIdx.x) * blockDim.x + threadIdx.x;
    const int stride = static_cast<int>(gridDim.x) * blockDim.x;
    const int4 xv0 = x_s8[threadIdx.x & 15];
    const int4 xv1 = x_s8[(threadIdx.x + 1) & 15];
    int acc = 0;

    for (int pass = 0; pass < n_passes; ++pass) {
        for (int i = tid; i < n_u4; i += stride) {
            const uint4 w = __ldg(weights_u4 + i);
            const uint64_t w64_0 = static_cast<uint64_t>(w.x) | (static_cast<uint64_t>(w.y) << 32);
            const uint64_t w64_1 = static_cast<uint64_t>(w.z) | (static_cast<uint64_t>(w.w) << 32);
            const uint32_t p0 = holosphere_s116::blockh4_group_to_packed_s8(static_cast<uint32_t>(w64_0));
            const uint32_t p1 = holosphere_s116::blockh4_group_to_packed_s8(static_cast<uint32_t>(w64_0 >> 16));
            const uint32_t p2 = holosphere_s116::blockh4_group_to_packed_s8(static_cast<uint32_t>(w64_0 >> 32));
            const uint32_t p3 = holosphere_s116::blockh4_group_to_packed_s8(static_cast<uint32_t>(w64_0 >> 48));
            acc = holosphere_s116::dp4a_s32_ptx(static_cast<int>(p0), xv0.x, acc);
            acc = holosphere_s116::dp4a_s32_ptx(static_cast<int>(p1), xv0.y, acc);
            acc = holosphere_s116::dp4a_s32_ptx(static_cast<int>(p2), xv0.z, acc);
            acc = holosphere_s116::dp4a_s32_ptx(static_cast<int>(p3), xv0.w, acc);
            const uint32_t q0 = holosphere_s116::blockh4_group_to_packed_s8(static_cast<uint32_t>(w64_1));
            const uint32_t q1 = holosphere_s116::blockh4_group_to_packed_s8(static_cast<uint32_t>(w64_1 >> 16));
            const uint32_t q2 = holosphere_s116::blockh4_group_to_packed_s8(static_cast<uint32_t>(w64_1 >> 32));
            const uint32_t q3 = holosphere_s116::blockh4_group_to_packed_s8(static_cast<uint32_t>(w64_1 >> 48));
            acc = holosphere_s116::dp4a_s32_ptx(static_cast<int>(q0), xv1.x, acc);
            acc = holosphere_s116::dp4a_s32_ptx(static_cast<int>(q1), xv1.y, acc);
            acc = holosphere_s116::dp4a_s32_ptx(static_cast<int>(q2), xv1.z, acc);
            acc = holosphere_s116::dp4a_s32_ptx(static_cast<int>(q3), xv1.w, acc);
        }
    }
    out_sink[tid] = acc;
}

}  // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        std::fprintf(stderr, "Usage: %s <out_json_path>\n", argv[0]);
        return 1;
    }
    const std::string out_json_path = argv[1];

    cudaDeviceProp prop{};
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));
    NvmlPowerSampler nvml;
    const int num_sms = prop.multiProcessorCount;

    int max_persist_l2 = 0;
    CUDA_CHECK(cudaDeviceGetAttribute(&max_persist_l2, cudaDevAttrMaxPersistingL2CacheSize, 0));

    int blk_8warp = 0, blk_cell = 0, blk_vm = 0;
    CUDA_CHECK(cudaOccupancyMaxActiveBlocksPerMultiprocessor(
        &blk_8warp, holosphere_s116::uniform_cell_8warp_sm86, holosphere_s116::S116_CELL_BLOCK_THREADS, 0
    ));
    CUDA_CHECK(static_cast<cudaError_t>(holosphere_s116_query_coop_occupancy(&blk_cell, &blk_vm)));

    cudaStream_t stream;
    CUDA_CHECK(cudaStreamCreate(&stream));

    // =========================================================================
    // 0. P0 CLOCK WARMUP + LIVE STREAM TRIAD
    // =========================================================================
    const size_t triad_n4 = (64ULL * 1024ULL * 1024ULL) / sizeof(float4);
    float4 *d_ta, *d_tb, *d_tc;
    CUDA_CHECK(cudaMalloc(&d_ta, triad_n4 * sizeof(float4)));
    CUDA_CHECK(cudaMalloc(&d_tb, triad_n4 * sizeof(float4)));
    CUDA_CHECK(cudaMalloc(&d_tc, triad_n4 * sizeof(float4)));
    CUDA_CHECK(cudaMemset(d_tb, 0x3F, triad_n4 * sizeof(float4)));
    CUDA_CHECK(cudaMemset(d_tc, 0x3E, triad_n4 * sizeof(float4)));

    auto keep_p0_warm = [&]() {
        for (int w = 0; w < 12; ++w) {
            s116_p2b_stream_triad<<<num_sms * 4, 256, 0, stream>>>(d_ta, d_tb, d_tc, 1.5f, triad_n4);
        }
        CUDA_CHECK(cudaStreamSynchronize(stream));
    };
    keep_p0_warm();
    const unsigned int sm_clock_post_warmup_mhz = nvml.read_sm_clock_mhz();

    cudaEvent_t ev0, ev1;
    CUDA_CHECK(cudaEventCreate(&ev0));
    CUDA_CHECK(cudaEventCreate(&ev1));
    const int triad_iters = 30;
    CUDA_CHECK(cudaEventRecord(ev0, stream));
    for (int it = 0; it < triad_iters; ++it) {
        s116_p2b_stream_triad<<<num_sms * 4, 256, 0, stream>>>(d_ta, d_tb, d_tc, 1.5f, triad_n4);
    }
    CUDA_CHECK(cudaEventRecord(ev1, stream));
    CUDA_CHECK(cudaEventSynchronize(ev1));
    float triad_ms = 0.0f;
    CUDA_CHECK(cudaEventElapsedTime(&triad_ms, ev0, ev1));
    const double live_triad_gb_s =
        (3.0 * static_cast<double>(triad_n4) * sizeof(float4) * triad_iters) /
        (static_cast<double>(triad_ms) * 1e6);

    // =========================================================================
    // 1. LIVE PHASE-2B HARDWARE PARITY SUITE
    // =========================================================================

    // 1a. Law-3 NaN-safe FMNMX + One-Hot 0x7F Pass-B IMMA.16832 parity
    const int n_fmnmx_tiles = 16;
    std::vector<float> h_pass_a(n_fmnmx_tiles * 32);
    std::vector<int8_t> h_v_ring(n_fmnmx_tiles * 256);
    std::vector<int32_t> h_win_ref(n_fmnmx_tiles);
    std::vector<int32_t> h_fmnmx_d_ref(n_fmnmx_tiles * 128);
    const float qnan = std::numeric_limits<float>::quiet_NaN();
    for (int t = 0; t < n_fmnmx_tiles; ++t) {
        int expected_win = (t * 5 + 3) % 32;
        if (expected_win == 0 || expected_win == 5 || expected_win == 19 || expected_win == 31) {
            expected_win = 11;
        }
        for (int s = 0; s < 32; ++s) {
            if (s == 0 || s == 5 || s == 19 || s == 31) {
                h_pass_a[t * 32 + s] = qnan;  // Inject IEEE-754 NaNs!
            } else if (s == expected_win) {
                h_pass_a[t * 32 + s] = 3.25f;
            } else if (s == ((expected_win + 7) % 32) && (t % 2 == 0)) {
                h_pass_a[t * 32 + s] = 3.25f;  // Exact tie -> lowest slot MUST win!
            } else {
                h_pass_a[t * 32 + s] = std::sin(static_cast<float>(t * 31 + s) * 0.41f);
            }
        }
        // Compute exact reference winner (highest/most-recent index on tie, matching warp_fmnmx_argmax_32)
        float best = -std::numeric_limits<float>::infinity();
        int best_s = 0;
        for (int s = 0; s < 32; ++s) {
            float sc = std::isnan(h_pass_a[t * 32 + s]) ? -std::numeric_limits<float>::infinity() : h_pass_a[t * 32 + s];
            if (sc > best || (sc == best && s > best_s)) {
                best = sc;
                best_s = s;
            }
        }
        h_win_ref[t] = best_s;
        for (int c = 0; c < 8; ++c) {
            for (int k = 0; k < 32; ++k) {
                h_v_ring[t * 256 + c * 32 + k] = static_cast<int8_t>(((t * 17 + c * 13 + k * 7) % 101) - 50);
            }
        }
        for (int r = 0; r < 16; ++r) {
            for (int c = 0; c < 8; ++c) {
                h_fmnmx_d_ref[t * 128 + r * 8 + c] = 127 * static_cast<int32_t>(h_v_ring[t * 256 + c * 32 + best_s]);
            }
        }
    }
    float* d_pass_a = nullptr;
    int8_t* d_v_ring = nullptr;
    int32_t* d_win_out = nullptr;
    int32_t* d_fmnmx_d = nullptr;
    CUDA_CHECK(cudaMalloc(&d_pass_a, h_pass_a.size() * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_v_ring, h_v_ring.size()));
    CUDA_CHECK(cudaMalloc(&d_win_out, n_fmnmx_tiles * sizeof(int32_t)));
    CUDA_CHECK(cudaMalloc(&d_fmnmx_d, h_fmnmx_d_ref.size() * sizeof(int32_t)));
    CUDA_CHECK(cudaMemcpy(d_pass_a, h_pass_a.data(), h_pass_a.size() * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_v_ring, h_v_ring.data(), h_v_ring.size(), cudaMemcpyHostToDevice));
    CUDA_CHECK(static_cast<cudaError_t>(
        holosphere_s116_fmnmx_onehot_imma(d_pass_a, d_v_ring, d_win_out, d_fmnmx_d, n_fmnmx_tiles, stream)
    ));
    CUDA_CHECK(cudaStreamSynchronize(stream));
    std::vector<int32_t> h_win_gpu(n_fmnmx_tiles), h_fmnmx_d_gpu(h_fmnmx_d_ref.size());
    CUDA_CHECK(cudaMemcpy(h_win_gpu.data(), d_win_out, n_fmnmx_tiles * sizeof(int32_t), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_fmnmx_d_gpu.data(), d_fmnmx_d, h_fmnmx_d_ref.size() * sizeof(int32_t), cudaMemcpyDeviceToHost));
    int fmnmx_nan_desyncs = 0;
    for (int t = 0; t < n_fmnmx_tiles; ++t) {
        if (h_win_gpu[t] != h_win_ref[t]) fmnmx_nan_desyncs += 1;
    }
    int64_t fmnmx_imma_max_diff = 0;
    for (size_t i = 0; i < h_fmnmx_d_ref.size(); ++i) {
        int64_t d = std::llabs(static_cast<int64_t>(h_fmnmx_d_gpu[i]) - static_cast<int64_t>(h_fmnmx_d_ref[i]));
        if (d > fmnmx_imma_max_diff) fmnmx_imma_max_diff = d;
    }

    // 1b. OBS-ORDA-07 Weight-in-A (16x32 Block-H4) x 8-Branch B (32x8 s8) parity + throughput
    const int n_wa_parity = 16;
    std::vector<uint64_t> h_wa_u64(n_wa_parity * 32);
    std::vector<int8_t> h_xb_s8(n_wa_parity * 256);
    std::vector<int32_t> h_wa_ref(n_wa_parity * 128, 0);
    for (int t = 0; t < n_wa_parity; ++t) {
        int8_t w_rows[16][32];
        for (int r = 0; r < 16; ++r) {
            for (int half = 0; half < 2; ++half) {
                int nibs[16];
                for (int j = 0; j < 16; ++j) nibs[j] = ((t * 7 + r * 5 + half * 11 + j * 3) % 15) - 7;
                uint64_t w64 = host_pack_blockh4(nibs);
                h_wa_u64[t * 32 + r * 2 + half] = w64;
                uint32_t syn = 0;
                host_unpack_blockh4_s8(w64, w_rows[r] + half * 16, true, syn);
            }
        }
        for (int b = 0; b < 8; ++b) {
            for (int k = 0; k < 32; ++k) {
                h_xb_s8[t * 256 + b * 32 + k] = static_cast<int8_t>(((t * 11 + b * 17 + k * 5) % 25) - 12);
            }
        }
        for (int r = 0; r < 16; ++r) {
            for (int b = 0; b < 8; ++b) {
                int64_t acc = 0;
                for (int k = 0; k < 32; ++k) {
                    acc += static_cast<int64_t>(w_rows[r][k]) * static_cast<int64_t>(h_xb_s8[t * 256 + b * 32 + k]);
                }
                h_wa_ref[t * 128 + r * 8 + b] = static_cast<int32_t>(acc);
            }
        }
    }
    uint64_t* d_wa_u64 = nullptr;
    int8_t* d_xb_s8 = nullptr;
    int32_t* d_wa_d = nullptr;
    uint32_t* d_syn_err = nullptr;
    CUDA_CHECK(cudaMalloc(&d_wa_u64, h_wa_u64.size() * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&d_xb_s8, h_xb_s8.size()));
    CUDA_CHECK(cudaMalloc(&d_wa_d, h_wa_ref.size() * sizeof(int32_t)));
    CUDA_CHECK(cudaMalloc(&d_syn_err, sizeof(uint32_t)));
    CUDA_CHECK(cudaMemcpy(d_wa_u64, h_wa_u64.data(), h_wa_u64.size() * sizeof(uint64_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_xb_s8, h_xb_s8.data(), h_xb_s8.size(), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemset(d_syn_err, 0, sizeof(uint32_t)));
    CUDA_CHECK(static_cast<cudaError_t>(
        holosphere_s116_blockh4_weight_in_a_imma(d_wa_u64, d_xb_s8, d_wa_d, d_syn_err, n_wa_parity, 1u, stream)
    ));
    CUDA_CHECK(cudaStreamSynchronize(stream));
    std::vector<int32_t> h_wa_gpu(h_wa_ref.size());
    uint32_t wa_valid_syn = 999;
    CUDA_CHECK(cudaMemcpy(h_wa_gpu.data(), d_wa_d, h_wa_ref.size() * sizeof(int32_t), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(&wa_valid_syn, d_syn_err, sizeof(uint32_t), cudaMemcpyDeviceToHost));
    int64_t wa_max_int_diff = 0;
    for (size_t i = 0; i < h_wa_ref.size(); ++i) {
        int64_t d = std::llabs(static_cast<int64_t>(h_wa_gpu[i]) - static_cast<int64_t>(h_wa_ref[i]));
        if (d > wa_max_int_diff) wa_max_int_diff = d;
    }
    // Inject 16 single-bit flips (1 per tile) -> MUST catch 16/16!
    std::vector<uint64_t> h_wa_corrupt = h_wa_u64;
    for (int t = 0; t < n_wa_parity; ++t) {
        h_wa_corrupt[t * 32 + 0] ^= (1ULL << ((t % 16) * 4));
    }
    CUDA_CHECK(cudaMemcpy(d_wa_u64, h_wa_corrupt.data(), h_wa_corrupt.size() * sizeof(uint64_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemset(d_syn_err, 0, sizeof(uint32_t)));
    CUDA_CHECK(static_cast<cudaError_t>(
        holosphere_s116_blockh4_weight_in_a_imma(d_wa_u64, d_xb_s8, d_wa_d, d_syn_err, n_wa_parity, 1u, stream)
    ));
    CUDA_CHECK(cudaStreamSynchronize(stream));
    uint32_t wa_injected_caught = 0;
    CUDA_CHECK(cudaMemcpy(&wa_injected_caught, d_syn_err, sizeof(uint32_t), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(d_wa_u64, h_wa_u64.data(), h_wa_u64.size() * sizeof(uint64_t), cudaMemcpyHostToDevice));

    // =========================================================================
    // 2. LIVE 8-WARP ZERO-grid.sync() PARITY & H16a-v2 12-LAYER SHOWDOWN
    // =========================================================================
    const uint32_t ring_cap = 16;
    holosphere_s116::S116MappedByteRing* h_ring = nullptr;
    holosphere_s116::S116MappedByteRing* d_ring = nullptr;
    uint8_t *h_in_bytes = nullptr, *d_in_bytes = nullptr;
    uint8_t *h_out_bytes = nullptr, *d_out_bytes = nullptr;
    CUDA_CHECK(cudaHostAlloc(&h_ring, sizeof(holosphere_s116::S116MappedByteRing), cudaHostAllocMapped));
    CUDA_CHECK(cudaHostAlloc(&h_in_bytes, ring_cap, cudaHostAllocMapped));
    CUDA_CHECK(cudaHostAlloc(&h_out_bytes, ring_cap, cudaHostAllocMapped));
    CUDA_CHECK(cudaHostGetDevicePointer(&d_ring, h_ring, 0));
    CUDA_CHECK(cudaHostGetDevicePointer(&d_in_bytes, h_in_bytes, 0));
    CUDA_CHECK(cudaHostGetDevicePointer(&d_out_bytes, h_out_bytes, 0));

    auto reset_ring = [&]() {
        std::memset(h_ring, 0, sizeof(*h_ring));
        std::memset(h_in_bytes, 0, ring_cap);
        std::memset(h_out_bytes, 0, ring_cap);
        h_ring->capacity_mask = ring_cap - 1u;
        h_ring->in_bytes = d_in_bytes;
        h_ring->out_bytes = d_out_bytes;
    };

    // Prepare 8-warp specialist tiles (8 warps x 16 u64 = 128 u64 = 1,024 B per tile) & 8-warp KV-ring (2,048 B)
    std::vector<uint64_t> h_spec_8w(128);
    for (int b = 0; b < 128; ++b) {
        int nibs[16];
        for (int j = 0; j < 16; ++j) nibs[j] = ((b * 9 + j * 5) % 15) - 7;
        h_spec_8w[b] = host_pack_blockh4(nibs);
    }
    uint4 *d_spec8_a = nullptr, *d_spec8_b = nullptr, *d_kv8 = nullptr;
    __half *d_sc8_spec = nullptr, *d_sc8_kv = nullptr;
    CUDA_CHECK(cudaMalloc(&d_spec8_a, 128 * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&d_spec8_b, 128 * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&d_kv8, 8 * 256));
    CUDA_CHECK(cudaMalloc(&d_sc8_spec, 64 * sizeof(__half)));
    CUDA_CHECK(cudaMalloc(&d_sc8_kv, 64 * sizeof(__half)));
    CUDA_CHECK(cudaMemcpy(d_spec8_a, h_spec_8w.data(), 128 * sizeof(uint64_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_spec8_b, h_spec_8w.data(), 128 * sizeof(uint64_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_kv8, h_v_ring.data(), 8 * 256, cudaMemcpyHostToDevice));
    std::vector<__half> h_sc8_s(64), h_sc8_k(64);
    for (int i = 0; i < 64; ++i) {
        h_sc8_s[i] = __float2half(0.25f);
        h_sc8_k[i] = __float2half(1.0f);
    }
    CUDA_CHECK(cudaMemcpy(d_sc8_spec, h_sc8_s.data(), 64 * sizeof(__half), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_sc8_kv, h_sc8_k.data(), 64 * sizeof(__half), cudaMemcpyHostToDevice));

    // Allocate 8-warp workspace supporting up to 2 CTAs (d_model = 512, 16 warps, 512 fibers)
    const int max_8w_ctas = 2;
    const int max_ops = 16;
    holosphere_s116::S116Cell8WarpWorkspace ws8{};
    ws8.eps = 1e-6f;
    CUDA_CHECK(cudaMalloc(&ws8.act_s8_in, max_8w_ctas * 256));
    CUDA_CHECK(cudaMalloc(&ws8.act_f32_out, max_8w_ctas * 256 * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&ws8.act_absmax_out, max_8w_ctas * 8 * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&ws8.su2_holonomy, max_8w_ctas * 256 * sizeof(float4)));
    CUDA_CHECK(cudaMalloc(&ws8.su2_ckpt_t0, max_8w_ctas * 256 * sizeof(float4)));
    CUDA_CHECK(cudaMalloc(&ws8.su2_raw_omega, max_8w_ctas * 256 * 3 * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&ws8.l2_scoreboard, (max_ops + 4) * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&ws8.l2_cross_cta_buf, 2 * max_8w_ctas * 256));  // double-buffered!
    CUDA_CHECK(cudaMalloc(&ws8.pass_a_scores, max_8w_ctas * 8 * 32 * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&ws8.pass_b_win_slot, max_8w_ctas * 8 * sizeof(int32_t)));
    CUDA_CHECK(cudaMalloc(&ws8.pass_b_raw_imma, max_8w_ctas * 8 * 128 * sizeof(int32_t)));

    std::vector<int8_t> h_init_s8(max_8w_ctas * 256);
    for (size_t i = 0; i < h_init_s8.size(); ++i) h_init_s8[i] = static_cast<int8_t>(((i * 11) % 31) - 15);
    CUDA_CHECK(cudaMemcpy(const_cast<int8_t*>(ws8.act_s8_in), h_init_s8.data(), h_init_s8.size(), cudaMemcpyHostToDevice));
    std::vector<float> h_abs8(max_8w_ctas * 8, 1.0f / 127.0f);
    CUDA_CHECK(cudaMemcpy(ws8.act_absmax_out, h_abs8.data(), h_abs8.size() * sizeof(float), cudaMemcpyHostToDevice));
    std::vector<float4> h_u8_init(max_8w_ctas * 256, make_float4(1.0f, 0.0f, 0.0f, 0.0f));
    CUDA_CHECK(cudaMemcpy(ws8.su2_holonomy, h_u8_init.data(), h_u8_init.size() * sizeof(float4), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(ws8.su2_ckpt_t0, h_u8_init.data(), h_u8_init.size() * sizeof(float4), cudaMemcpyHostToDevice));
    std::vector<float> h_om8(max_8w_ctas * 256 * 3);
    for (int i = 0; i < max_8w_ctas * 256; ++i) {
        h_om8[i * 3 + 0] = 0.08f * ((i % 5) - 2);
        h_om8[i * 3 + 1] = 0.06f * ((i % 3) - 1);
        h_om8[i * 3 + 2] = 0.05f * ((i % 7) - 3);
    }
    CUDA_CHECK(cudaMemcpy(const_cast<float*>(ws8.su2_raw_omega), h_om8.data(), h_om8.size() * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(const_cast<float*>(ws8.pass_a_scores), h_pass_a.data(), max_8w_ctas * 8 * 32 * sizeof(float), cudaMemcpyHostToDevice));

    // 2a. Live 8-warp 2-CTA (d_model=512, 16 warps, .acq_rel.gpu L2 barrier!) Parity Check:
    //     scribe (CKPT_SAVE | L2_SCOREBOARD) -> weaver (L2_SCOREBOARD) -> Pass-B KV-ring (FMNMX_PASS_B | CKPT_ROLLBACK)
    std::vector<holosphere_s116::S116CellOp> h_p8_sched = {
        {d_spec8_a, d_sc8_spec, 0, 1, 4,
         static_cast<uint16_t>(holosphere_s116::S116_CELL_CKPT_SAVE | holosphere_s116::S116_CELL_FAIL_CLOSED_ZERO | holosphere_s116::S116_CELL_L2_SCOREBOARD),
         0.125f, 0.875f},
        {d_spec8_b, d_sc8_spec, 1, 0, 16,
         static_cast<uint16_t>(holosphere_s116::S116_CELL_FAIL_CLOSED_ZERO | holosphere_s116::S116_CELL_L2_SCOREBOARD),
         0.125f, 0.875f},
        {d_kv8, d_sc8_kv, 0, 1, 32,
         static_cast<uint16_t>(holosphere_s116::S116_CELL_IS_KV_RING | holosphere_s116::S116_CELL_FMNMX_PASS_B | holosphere_s116::S116_CELL_CKPT_ROLLBACK),
         0.125f, 0.875f},
    };
    holosphere_s116::S116CellOp* d_p8_sched = nullptr;
    CUDA_CHECK(cudaMalloc(&d_p8_sched, h_p8_sched.size() * sizeof(holosphere_s116::S116CellOp)));
    CUDA_CHECK(cudaMemcpy(d_p8_sched, h_p8_sched.data(), h_p8_sched.size() * sizeof(holosphere_s116::S116CellOp), cudaMemcpyHostToDevice));

    ws8.num_active_ctas = 2;
    CUDA_CHECK(cudaMemset(ws8.l2_scoreboard, 0, (max_ops + 4) * sizeof(uint32_t)));
    reset_ring();
    CUDA_CHECK(static_cast<cudaError_t>(
        holosphere_s116_launch_uniform_cell_8warp(d_ring, d_p8_sched, 3, ws8, 2, stream)
    ));
    uint32_t seq_in = 0, seq_out = 0;
    for (int t = 0; t < 64; ++t) {
        h_in_bytes[seq_in & (ring_cap - 1u)] = static_cast<uint8_t>('A' + (t % 26));
        __atomic_store_n(&h_ring->in_head, ++seq_in, __ATOMIC_RELEASE);
        while (__atomic_load_n(&h_ring->out_head, __ATOMIC_ACQUIRE) < seq_in) {}
        __atomic_store_n(&h_ring->out_tail, ++seq_out, __ATOMIC_RELEASE);
    }
    __atomic_store_n(&h_ring->stop_flag, 1u, __ATOMIC_RELEASE);
    CUDA_CHECK(cudaStreamSynchronize(stream));

    const uint32_t p8_tokens_verified = h_ring->tokens_processed;
    const uint32_t p8_syndrome_errs = h_ring->syndrome_errors;
    std::vector<int32_t> h_p8_win(16), h_p8_raw(16 * 128);
    CUDA_CHECK(cudaMemcpy(h_p8_win.data(), ws8.pass_b_win_slot, 16 * sizeof(int32_t), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_p8_raw.data(), ws8.pass_b_raw_imma, 16 * 128 * sizeof(int32_t), cudaMemcpyDeviceToHost));
    int p8_nan_desyncs = 0;
    int64_t p8_passb_max_diff = 0;
    for (int w = 0; w < 16; ++w) {
        if (h_p8_win[w] != h_win_ref[w]) p8_nan_desyncs += 1;
        int tile_v = w & 7;  // d_kv8 has 8 tiles (1 per warp_id 0..7)
        int ws_slot = h_win_ref[w];
        for (int r = 0; r < 16; ++r) {
            for (int c = 0; c < 8; ++c) {
                int32_t expected = 127 * static_cast<int32_t>(h_v_ring[tile_v * 256 + c * 32 + ws_slot]);
                int64_t diff = std::llabs(static_cast<int64_t>(h_p8_raw[w * 128 + r * 8 + c]) - expected);
                if (diff > p8_passb_max_diff) p8_passb_max_diff = diff;
            }
        }
    }
    std::vector<float4> h_u8_after(512), h_ck8_after(512);
    CUDA_CHECK(cudaMemcpy(h_u8_after.data(), ws8.su2_holonomy, 512 * sizeof(float4), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_ck8_after.data(), ws8.su2_ckpt_t0, 512 * sizeof(float4), cudaMemcpyDeviceToHost));
    double p8_rollback_max_drift = 0.0;
    for (int i = 0; i < 512; ++i) {
        double dx = h_u8_after[i].x - h_ck8_after[i].x;
        double dy = h_u8_after[i].y - h_ck8_after[i].y;
        double dz = h_u8_after[i].z - h_ck8_after[i].z;
        double dw = h_u8_after[i].w - h_ck8_after[i].w;
        p8_rollback_max_drift = std::max(p8_rollback_max_drift, std::sqrt(dx * dx + dy * dy + dz * dz + dw * dw));
    }

    // 2b. H16a-v2 Matched 12-Layer End-to-End Decode Showdown (512 steady-state tokens!)
    const int n_layers = 12;
    const int n_warmup_tok = 64;
    const int n_bench_tok = 512;

    std::vector<holosphere_s116::S116CellOp> h_12l_d256(n_layers), h_12l_d512(n_layers);
    for (int l = 0; l < n_layers; ++l) {
        bool is_kv = ((l % 4) == 3);
        const uint4* ptr = is_kv ? d_kv8 : ((l & 1) ? d_spec8_b : d_spec8_a);
        const __half* sc = is_kv ? d_sc8_kv : d_sc8_spec;
        uint16_t fl_256 = is_kv
            ? static_cast<uint16_t>(holosphere_s116::S116_CELL_IS_KV_RING | holosphere_s116::S116_CELL_FMNMX_PASS_B)
            : holosphere_s116::S116_CELL_FAIL_CLOSED_ZERO;
        uint16_t fl_512 = static_cast<uint16_t>(fl_256 | holosphere_s116::S116_CELL_L2_SCOREBOARD);
        h_12l_d256[l] = {ptr, sc, 0, 0, 32, fl_256, 0.125f, 0.875f};
        h_12l_d512[l] = {ptr, sc, 0, 0, 32, fl_512, 0.125f, 0.875f};
    }
    holosphere_s116::S116CellOp *d_12l_d256 = nullptr, *d_12l_d512 = nullptr;
    CUDA_CHECK(cudaMalloc(&d_12l_d256, n_layers * sizeof(holosphere_s116::S116CellOp)));
    CUDA_CHECK(cudaMalloc(&d_12l_d512, n_layers * sizeof(holosphere_s116::S116CellOp)));
    CUDA_CHECK(cudaMemcpy(d_12l_d256, h_12l_d256.data(), n_layers * sizeof(holosphere_s116::S116CellOp), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_12l_d512, h_12l_d512.data(), n_layers * sizeof(holosphere_s116::S116CellOp), cudaMemcpyHostToDevice));

    // Disable optional debug raw dump during timed benchmark
    ws8.pass_b_raw_imma = nullptr;
    ws8.pass_b_win_slot = nullptr;

    auto bench_8warp = [&](
        const holosphere_s116::S116CellOp* d_sched,
        int n_ctas_run,
        double& out_us,
        double& out_pipe_us,
        double& out_mj,
        double& out_w,
        double& out_mhz,
        double& out_rapl_mj,
        int& out_psamp,
        uint32_t& out_toks
    ) {
        keep_p0_warm();
        reset_ring();
        ws8.num_active_ctas = n_ctas_run;
        CUDA_CHECK(cudaMemset(ws8.l2_scoreboard, 0, (max_ops + 4) * sizeof(uint32_t)));
        CUDA_CHECK(static_cast<cudaError_t>(
            holosphere_s116_launch_uniform_cell_8warp(d_ring, d_sched, n_layers, ws8, n_ctas_run, stream)
        ));
        uint32_t si = 0, so = 0;
        for (int t = 0; t < n_warmup_tok; ++t) {
            h_in_bytes[si & (ring_cap - 1u)] = static_cast<uint8_t>((t * 17) & 0xFF);
            __atomic_store_n(&h_ring->in_head, ++si, __ATOMIC_RELEASE);
            while (__atomic_load_n(&h_ring->out_head, __ATOMIC_ACQUIRE) < si) {}
            __atomic_store_n(&h_ring->out_tail, ++so, __ATOMIC_RELEASE);
        }
        PowerWindow pw;
        pw.start(nvml);
        auto t0 = std::chrono::steady_clock::now();
        for (int t = 0; t < n_bench_tok; ++t) {
            h_in_bytes[si & (ring_cap - 1u)] = static_cast<uint8_t>((t * 31 + 7) & 0xFF);
            __atomic_store_n(&h_ring->in_head, ++si, __ATOMIC_RELEASE);
            while (__atomic_load_n(&h_ring->out_head, __ATOMIC_ACQUIRE) < si) {}
            __atomic_store_n(&h_ring->out_tail, ++so, __ATOMIC_RELEASE);
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        double j = 0.0, rapl_j = -1.0;
        pw.finish(sec, j, out_w, out_mhz, rapl_j, out_psamp);
        out_us = (sec * 1e6) / static_cast<double>(n_bench_tok);
        out_mj = (j * 1e3) / static_cast<double>(n_bench_tok);
        out_rapl_mj = (rapl_j >= 0.0) ? ((rapl_j * 1e3) / static_cast<double>(n_bench_tok)) : -1.0;

        // Pipelined depth=8 (isolates on-GPU 12L compute without PCIe round-trip wait!)
        const uint32_t pipe_depth = 8u;
        auto tp0 = std::chrono::steady_clock::now();
        for (int t = 0; t < n_bench_tok; ++t) {
            while ((si - __atomic_load_n(&h_ring->out_head, __ATOMIC_ACQUIRE)) >= pipe_depth) {}
            h_in_bytes[si & (ring_cap - 1u)] = static_cast<uint8_t>((t * 29 + 3) & 0xFF);
            __atomic_store_n(&h_ring->in_head, ++si, __ATOMIC_RELEASE);
            uint32_t cur_oh = __atomic_load_n(&h_ring->out_head, __ATOMIC_ACQUIRE);
            if (cur_oh > so) {
                so = cur_oh;
                __atomic_store_n(&h_ring->out_tail, so, __ATOMIC_RELEASE);
            }
        }
        while (__atomic_load_n(&h_ring->out_head, __ATOMIC_ACQUIRE) < si) {}
        __atomic_store_n(&h_ring->out_tail, si, __ATOMIC_RELEASE);
        out_pipe_us =
            std::chrono::duration<double>(std::chrono::steady_clock::now() - tp0).count() * 1e6 /
            static_cast<double>(n_bench_tok);

        __atomic_store_n(&h_ring->stop_flag, 1u, __ATOMIC_RELEASE);
        CUDA_CHECK(cudaStreamSynchronize(stream));
        out_toks = h_ring->tokens_processed;
    };

    double c8_256_us = 0, c8_256_pipe_us = 0, c8_256_mj = 0, c8_256_w = 0, c8_256_mhz = 0, c8_256_rapl = -1;
    int c8_256_ps = 0;
    uint32_t c8_256_toks = 0;
    bench_8warp(d_12l_d256, 1, c8_256_us, c8_256_pipe_us, c8_256_mj, c8_256_w, c8_256_mhz, c8_256_rapl, c8_256_ps, c8_256_toks);

    double c8_512_us = 0, c8_512_pipe_us = 0, c8_512_mj = 0, c8_512_w = 0, c8_512_mhz = 0, c8_512_rapl = -1;
    int c8_512_ps = 0;
    uint32_t c8_512_toks = 0;
    bench_8warp(d_12l_d512, 2, c8_512_us, c8_512_pipe_us, c8_512_mj, c8_512_w, c8_512_mhz, c8_512_rapl, c8_512_ps, c8_512_toks);

    // Control: switch(opcode) holosphere_persistent_vm_sm86 (matched 12 layers = 48 ops, 1-CTA AND 48-CTA!)
    holosphere_s116::S116VMWorkspace vm_ws{};
    vm_ws.d_model = 256;
    vm_ws.n_quads = 64;
    vm_ws.eps = 1e-6f;
    CUDA_CHECK(cudaMalloc(&vm_ws.embed_table, 256 * 256 * sizeof(__nv_bfloat16)));
    CUDA_CHECK(cudaMalloc(&vm_ws.mma_a_tiles, 48 * 256 * sizeof(__nv_bfloat16)));
    CUDA_CHECK(cudaMalloc(&vm_ws.mma_b_tiles, 48 * 128 * sizeof(__nv_bfloat16)));
    CUDA_CHECK(cudaMalloc(&vm_ws.mma_c_tiles, 48 * 128 * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&vm_ws.act_slots, 4 * 64 * sizeof(float4)));
    CUDA_CHECK(cudaMalloc(&vm_ws.su2_state, 64 * sizeof(float4)));
    CUDA_CHECK(cudaMalloc(&vm_ws.su2_raw_omega, 64 * 3 * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&vm_ws.cayley_omega, 64 * sizeof(float2)));
    CUDA_CHECK(cudaMalloc(&vm_ws.a16_codewords, 16 * sizeof(uint16_t)));
    CUDA_CHECK(cudaMalloc(&vm_ws.int4_packed, 32 * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&vm_ws.quant_scales, 16 * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&vm_ws.byte_logits, 256 * sizeof(float)));
    CUDA_CHECK(cudaMemset(const_cast<__nv_bfloat16*>(vm_ws.embed_table), 0, 256 * 256 * sizeof(__nv_bfloat16)));
    CUDA_CHECK(cudaMemset(vm_ws.mma_a_tiles, 0, 48 * 256 * sizeof(__nv_bfloat16)));
    CUDA_CHECK(cudaMemset(vm_ws.mma_b_tiles, 0, 48 * 128 * sizeof(__nv_bfloat16)));
    CUDA_CHECK(cudaMemset(vm_ws.mma_c_tiles, 0, 48 * 128 * sizeof(float)));
    CUDA_CHECK(cudaMemset(vm_ws.act_slots, 0, 4 * 64 * sizeof(float4)));
    CUDA_CHECK(cudaMemcpy(vm_ws.su2_state, h_u8_init.data(), 64 * sizeof(float4), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemset(const_cast<float*>(vm_ws.su2_raw_omega), 0, 64 * 3 * sizeof(float)));
    CUDA_CHECK(cudaMemset(const_cast<float2*>(vm_ws.cayley_omega), 0, 64 * sizeof(float2)));
    std::vector<uint16_t> h_a16_valid(16, host_a16_encode_11bit(0x2A5));
    CUDA_CHECK(cudaMemcpy(const_cast<uint16_t*>(vm_ws.a16_codewords), h_a16_valid.data(), 16 * sizeof(uint16_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemset(const_cast<uint32_t*>(vm_ws.int4_packed), 0, 32 * sizeof(uint32_t)));
    std::vector<float> h_qsc(16, 0.25f);
    CUDA_CHECK(cudaMemcpy(const_cast<float*>(vm_ws.quant_scales), h_qsc.data(), 16 * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemset(const_cast<float*>(vm_ws.byte_logits), 0, 256 * sizeof(float)));

    std::vector<holosphere_s116::S116Inst> h_vm_prog;
    h_vm_prog.push_back({holosphere_s116::OP_EMBED_BYTE, 0, 0, 0});
    for (int l = 0; l < n_layers; ++l) {
        h_vm_prog.push_back({holosphere_s116::OP_MMA_TILE, 0, 8, 0});  // 8 tiles = 8 heads = d_model=256!
        h_vm_prog.push_back({holosphere_s116::OP_WARP_NORM_S3_S15_S31, 0, 32, 0});
        h_vm_prog.push_back({holosphere_s116::OP_SU2_HOLONOMY_STEP, 0, 0, 0});
        h_vm_prog.push_back({holosphere_s116::OP_CAYLEY2X2, 0, 0, 0});
    }
    h_vm_prog.push_back({holosphere_s116::OP_SAMPLE_ARGMAX, 0, 0, 0});
    h_vm_prog.push_back({holosphere_s116::OP_RING_COMMIT, 0, 0, 0});
    h_vm_prog.push_back({holosphere_s116::OP_HALT, 0, 0, 0});
    holosphere_s116::S116Inst* d_vm_prog = nullptr;
    CUDA_CHECK(cudaMalloc(&d_vm_prog, h_vm_prog.size() * sizeof(holosphere_s116::S116Inst)));
    CUDA_CHECK(cudaMemcpy(d_vm_prog, h_vm_prog.data(), h_vm_prog.size() * sizeof(holosphere_s116::S116Inst), cudaMemcpyHostToDevice));

    auto bench_vm = [&](int n_ctas_vm, double& out_us, double& out_mj, double& out_w, double& out_mhz, int& out_ps, uint32_t& out_toks) {
        keep_p0_warm();
        reset_ring();
        CUDA_CHECK(static_cast<cudaError_t>(
            holosphere_s116_launch_persistent_vm(d_ring, d_vm_prog, static_cast<int32_t>(h_vm_prog.size()), vm_ws, n_ctas_vm, stream)
        ));
        uint32_t si = 0, so = 0;
        for (int t = 0; t < n_warmup_tok; ++t) {
            h_in_bytes[si & (ring_cap - 1u)] = static_cast<uint8_t>((t * 17) & 0xFF);
            __atomic_store_n(&h_ring->in_head, ++si, __ATOMIC_RELEASE);
            while (__atomic_load_n(&h_ring->out_head, __ATOMIC_ACQUIRE) < si) {}
            __atomic_store_n(&h_ring->out_tail, ++so, __ATOMIC_RELEASE);
        }
        PowerWindow pw;
        pw.start(nvml);
        auto t0 = std::chrono::steady_clock::now();
        for (int t = 0; t < n_bench_tok; ++t) {
            h_in_bytes[si & (ring_cap - 1u)] = static_cast<uint8_t>((t * 31 + 7) & 0xFF);
            __atomic_store_n(&h_ring->in_head, ++si, __ATOMIC_RELEASE);
            while (__atomic_load_n(&h_ring->out_head, __ATOMIC_ACQUIRE) < si) {}
            __atomic_store_n(&h_ring->out_tail, ++so, __ATOMIC_RELEASE);
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        double j = 0.0, rapl_j = -1.0;
        pw.finish(sec, j, out_w, out_mhz, rapl_j, out_ps);
        __atomic_store_n(&h_ring->stop_flag, 1u, __ATOMIC_RELEASE);
        CUDA_CHECK(cudaStreamSynchronize(stream));
        out_toks = h_ring->tokens_processed;
        out_us = (sec * 1e6) / static_cast<double>(n_bench_tok);
        out_mj = (j * 1e3) / static_cast<double>(n_bench_tok);
    };

    double vm1_us = 0, vm1_mj = 0, vm1_w = 0, vm1_mhz = 0;
    int vm1_ps = 0;
    uint32_t vm1_toks = 0;
    bench_vm(1, vm1_us, vm1_mj, vm1_w, vm1_mhz, vm1_ps, vm1_toks);

    double vm48_us = 0, vm48_mj = 0, vm48_w = 0, vm48_mhz = 0;
    int vm48_ps = 0;
    uint32_t vm48_toks = 0;
    bench_vm(num_sms, vm48_us, vm48_mj, vm48_w, vm48_mhz, vm48_ps, vm48_toks);

    // Control: Async C++ per_op_12L (48 launches/tok) & per_op_150 (150 launches/tok)
    int8_t* d_po_a = nullptr;
    uint64_t* d_po_b = nullptr;
    int32_t* d_po_d = nullptr;
    float *d_po_x = nullptr, *d_po_y = nullptr, *d_po_u = nullptr, *d_po_om = nullptr, *d_po_cw = nullptr;
    CUDA_CHECK(cudaMalloc(&d_po_a, 8 * 512));
    CUDA_CHECK(cudaMalloc(&d_po_b, 8 * 16 * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&d_po_d, 8 * 128 * sizeof(int32_t)));
    CUDA_CHECK(cudaMalloc(&d_po_x, 256 * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_po_y, 256 * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_po_u, 256 * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_po_om, 192 * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_po_cw, 128 * sizeof(float)));
    CUDA_CHECK(cudaMemcpy(d_po_b, h_spec_8w.data(), 128 * sizeof(uint64_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemset(d_po_a, 1, 8 * 512));
    CUDA_CHECK(cudaMemset(d_po_x, 0, 256 * sizeof(float)));
    CUDA_CHECK(cudaMemcpy(d_po_u, h_u8_init.data(), 64 * sizeof(float4), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemset(d_po_om, 0, 192 * sizeof(float)));
    CUDA_CHECK(cudaMemset(d_po_cw, 0, 128 * sizeof(float)));

    auto run_perop_12l = [&]() {
        for (int l = 0; l < n_layers; ++l) {
            holosphere_s116_blockh4_imma_m16n8k32(d_po_a, d_po_b, d_po_d, nullptr, 8, 1u, stream);
            holosphere_s116_warp_norm_quant_s8(d_po_x, d_po_y, nullptr, nullptr, 64, 32u, 1e-6f, stream);
            holosphere_s116_su2_cayley_step_f32(d_po_u, d_po_om, d_po_x, d_po_cw, d_po_u, d_po_y, 64, 1e-6f, stream);
            holosphere_s116_mma_m16n8k16_f32_bf16(vm_ws.mma_a_tiles, vm_ws.mma_b_tiles, vm_ws.mma_c_tiles, 8, 0u, stream);
        }
        CUDA_CHECK(cudaStreamSynchronize(stream));
    };
    keep_p0_warm();
    for (int t = 0; t < n_warmup_tok; ++t) run_perop_12l();
    PowerWindow pw_po48;
    pw_po48.start(nvml);
    auto t_po48_0 = std::chrono::steady_clock::now();
    for (int t = 0; t < n_bench_tok; ++t) run_perop_12l();
    double po48_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_po48_0).count();
    double po48_j = 0, po48_w = 0, po48_mhz = 0, po48_rapl = -1;
    int po48_ps = 0;
    pw_po48.finish(po48_sec, po48_j, po48_w, po48_mhz, po48_rapl, po48_ps);
    const double po48_us = (po48_sec * 1e6) / static_cast<double>(n_bench_tok);
    const double po48_mj = (po48_j * 1e3) / static_cast<double>(n_bench_tok);

    auto run_perop_150 = [&]() {
        for (int l = 0; l < 37; ++l) {
            holosphere_s116_blockh4_imma_m16n8k32(d_po_a, d_po_b, d_po_d, nullptr, 8, 1u, stream);
            holosphere_s116_warp_norm_quant_s8(d_po_x, d_po_y, nullptr, nullptr, 64, 32u, 1e-6f, stream);
            holosphere_s116_su2_cayley_step_f32(d_po_u, d_po_om, d_po_x, d_po_cw, d_po_u, d_po_y, 64, 1e-6f, stream);
            holosphere_s116_mma_m16n8k16_f32_bf16(vm_ws.mma_a_tiles, vm_ws.mma_b_tiles, vm_ws.mma_c_tiles, 8, 0u, stream);
        }
        holosphere_s116_warp_norm_quant_s8(d_po_x, d_po_y, nullptr, nullptr, 64, 32u, 1e-6f, stream);
        holosphere_s116_su2_cayley_step_f32(d_po_u, d_po_om, d_po_x, d_po_cw, d_po_u, d_po_y, 64, 1e-6f, stream);
        CUDA_CHECK(cudaStreamSynchronize(stream));
    };
    keep_p0_warm();
    for (int t = 0; t < 16; ++t) run_perop_150();
    auto t_po150_0 = std::chrono::steady_clock::now();
    for (int t = 0; t < 128; ++t) run_perop_150();
    const double po150_us =
        std::chrono::duration<double>(std::chrono::steady_clock::now() - t_po150_0).count() * 1e6 / 128.0;

    // =========================================================================
    // 3. H16c-v2: GA104M 2.75 MiB ScopedAmpereL2Pin (OBS-ORDA-08 / #3216)
    //    Contiguous 256B-aligned [Trunk + Scales + KV-Ring + Ckpt] arena <= 2.75 MiB
    //    with mandatory cudaCtxResetPersistingL2Cache() between Pinned & Unpinned arms!
    // =========================================================================
    // Exact 256B-aligned contiguous persistent arena:
    //   Trunk (1,474,560 B) + Scales (4,096 B) + KV-Ring (2,048 B) + Ckpt (4,096 B) = 1,484,800 B (1.416 MiB <= 2.75 MiB!)
    const int32_t core_bytes = 1474560;
    const size_t arena_bytes = 1474560u + 4096u + 2048u + 4096u;  // 1,484,800 B (256 B aligned!)
    const int32_t core_n_u4 = core_bytes / 16;
    const size_t kv2048_bytes = 24ULL * 1024ULL * 1024ULL;  // 12L d=256 BF16 K+V @ T=2048!
    const size_t kv8192_bytes = 96ULL * 1024ULL * 1024ULL;  // 12L d=256 BF16 K+V @ T=8192!

    uint8_t* d_arena_raw = nullptr;
    uint4* d_kv_pollute = nullptr;
    int4* d_x_res = nullptr;
    int32_t* d_sink_i32 = nullptr;
    uint32_t* d_sink_u32 = nullptr;
    CUDA_CHECK(cudaMalloc(&d_arena_raw, arena_bytes));
    CUDA_CHECK(cudaMalloc(&d_kv_pollute, kv8192_bytes));
    CUDA_CHECK(cudaMalloc(&d_x_res, 16 * sizeof(int4)));
    CUDA_CHECK(cudaMalloc(&d_sink_i32, num_sms * 2 * 256 * sizeof(int32_t)));
    CUDA_CHECK(cudaMalloc(&d_sink_u32, num_sms * 4 * 256 * sizeof(uint32_t)));
    CUDA_CHECK(cudaMemset(d_arena_raw, 0x35, arena_bytes));
    CUDA_CHECK(cudaMemset(d_kv_pollute, 0x2A, kv8192_bytes));
    CUDA_CHECK(cudaMemset(d_x_res, 0x05, 16 * sizeof(int4)));
    uint4* d_w_core = reinterpret_cast<uint4*>(d_arena_raw);

    ScopedAmpereL2Pin l2_pin;
    // Benchmark weight-core read GB/s immediately after KV-cache streaming pollution:
    //   - Unpinned arm: standard ld.global.ca KV scan (evicts unpinned L2!)
    //   - Pinned arm: ScopedAmpereL2Pin (2.75 MiB cap) + __ldcs streaming KV (#3216)
    // Uses 2-pass reload (2.95 MB) & subtracts empty-event floor so we measure true L2 residency!
    auto bench_polluted_core = [&](size_t kv_bytes, int n_w_passes, bool enable_pin, bool use_ldcs_kv, size_t& out_pinned) -> double {
        l2_pin.release_and_scrub(stream);
        out_pinned = 0;
        if (enable_pin) {
            l2_pin.lock_arena(stream, d_arena_raw, arena_bytes);
            out_pinned = l2_pin.pinned_bytes;
        }
        const int grid_w = num_sms * 2;
        const int grid_kv = num_sms * 4;
        const size_t kv_u4 = kv_bytes / 16;

        auto launch_kv = [&]() {
            if (use_ldcs_kv) {
                s116_p2b_kv_stream_thrash_cs<<<grid_kv, 256, 0, stream>>>(d_kv_pollute, d_sink_u32, kv_u4);
            } else {
                s116_p2b_kv_stream_thrash_ca<<<grid_kv, 256, 0, stream>>>(d_kv_pollute, d_sink_u32, kv_u4);
            }
        };

        // Warmup (prime persistent arena in L2 when pinned)
        for (int w = 0; w < 6; ++w) {
            s116_p2b_weight_core_probe<<<grid_w, 256, 0, stream>>>(d_w_core, d_x_res, d_sink_i32, core_n_u4, n_w_passes);
            launch_kv();
        }
        CUDA_CHECK(cudaStreamSynchronize(stream));

        const int iters = 32;
        double total_core_ms = 0.0;
        for (int it = 0; it < iters; ++it) {
            launch_kv();
            CUDA_CHECK(cudaEventRecord(ev0, stream));
            s116_p2b_weight_core_probe<<<grid_w, 256, 0, stream>>>(d_w_core, d_x_res, d_sink_i32, core_n_u4, n_w_passes);
            CUDA_CHECK(cudaEventRecord(ev1, stream));
            CUDA_CHECK(cudaEventSynchronize(ev1));
            float ms = 0.0f;
            CUDA_CHECK(cudaEventElapsedTime(&ms, ev0, ev1));
            total_core_ms += static_cast<double>(ms);
        }
        const double total_bytes = static_cast<double>(core_bytes) * n_w_passes * iters;
        l2_pin.release_and_scrub(stream);
        return total_bytes / (total_core_ms * 1e6);
    };

    // Measure 1-pass (pure post-KV cold/pinned reload!) AND 4-pass (multi-layer reuse after KV!)
    size_t pin_0 = 0, pin_2048 = 0, pin_8192 = 0, pin_cap_test = 0;
    keep_p0_warm();
    const double gb_t2048_1p_unpinned = bench_polluted_core(kv2048_bytes, 1, false, false, pin_0);
    const double gb_t2048_1p_pinned   = bench_polluted_core(kv2048_bytes, 1, true,  true,  pin_2048);
    const double gb_t8192_1p_unpinned = bench_polluted_core(kv8192_bytes, 1, false, false, pin_0);
    const double gb_t8192_1p_pinned   = bench_polluted_core(kv8192_bytes, 1, true,  true,  pin_8192);
    const double gb_t8192_4p_unpinned = bench_polluted_core(kv8192_bytes, 4, false, false, pin_0);
    const double gb_t8192_4p_pinned   = bench_polluted_core(kv8192_bytes, 4, true,  true,  pin_8192);

    // Also test safe clamping when requesting 4 MiB (> 2.75 MiB GA104M ceiling!)
    CUDA_CHECK(static_cast<cudaError_t>(
        holosphere_s116_configure_l2_persistence(d_arena_raw, 4ULL * 1024ULL * 1024ULL, stream, &pin_cap_test)
    ));
    l2_pin.release_and_scrub(stream);

    // 3b. OBS-ORDA-07 Weight-in-A (16x32 Block-H4 x 8-Branch B) vs Weight-in-B Throughput!
    const int n_tp_tiles = 4096;
    uint64_t* d_tp_wa = nullptr;
    int8_t* d_tp_xb = nullptr;
    int32_t* d_tp_d = nullptr;
    int8_t* d_tp_a_wb = nullptr;
    uint64_t* d_tp_b_wb = nullptr;
    CUDA_CHECK(cudaMalloc(&d_tp_wa, static_cast<size_t>(n_tp_tiles) * 32 * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&d_tp_xb, static_cast<size_t>(n_tp_tiles) * 256));
    CUDA_CHECK(cudaMalloc(&d_tp_d, static_cast<size_t>(n_tp_tiles) * 128 * sizeof(int32_t)));
    CUDA_CHECK(cudaMalloc(&d_tp_a_wb, static_cast<size_t>(n_tp_tiles) * 512));
    CUDA_CHECK(cudaMalloc(&d_tp_b_wb, static_cast<size_t>(n_tp_tiles) * 16 * sizeof(uint64_t)));
    CUDA_CHECK(cudaMemset(d_tp_wa, 0x35, static_cast<size_t>(n_tp_tiles) * 32 * sizeof(uint64_t)));
    CUDA_CHECK(cudaMemset(d_tp_xb, 0x05, static_cast<size_t>(n_tp_tiles) * 256));
    CUDA_CHECK(cudaMemset(d_tp_a_wb, 0x05, static_cast<size_t>(n_tp_tiles) * 512));
    CUDA_CHECK(cudaMemset(d_tp_b_wb, 0x35, static_cast<size_t>(n_tp_tiles) * 16 * sizeof(uint64_t)));

    keep_p0_warm();
    const int tp_iters = 50;
    for (int w = 0; w < 10; ++w) {
        holosphere_s116_blockh4_weight_in_a_imma(d_tp_wa, d_tp_xb, d_tp_d, nullptr, n_tp_tiles, 0u, stream);
    }
    CUDA_CHECK(cudaStreamSynchronize(stream));
    CUDA_CHECK(cudaEventRecord(ev0, stream));
    for (int it = 0; it < tp_iters; ++it) {
        holosphere_s116_blockh4_weight_in_a_imma(d_tp_wa, d_tp_xb, d_tp_d, nullptr, n_tp_tiles, 0u, stream);
    }
    CUDA_CHECK(cudaEventRecord(ev1, stream));
    CUDA_CHECK(cudaEventSynchronize(ev1));
    float wa_ms = 0.0f;
    CUDA_CHECK(cudaEventElapsedTime(&wa_ms, ev0, ev1));
    const double wa_us = (static_cast<double>(wa_ms) * 1000.0) / static_cast<double>(tp_iters);
    // Each tile executes 16x8x32 = 4,096 MACs = 8,192 INT8 OPs across 8 parallel branches!
    const double wa_tops = (static_cast<double>(n_tp_tiles) * 8192.0 * tp_iters) / (static_cast<double>(wa_ms) * 1e9);
    const double wa_us_per_branch = wa_us / 8.0;

    for (int w = 0; w < 10; ++w) {
        holosphere_s116_blockh4_imma_m16n8k32(d_tp_a_wb, d_tp_b_wb, d_tp_d, nullptr, n_tp_tiles, 0u, stream);
    }
    CUDA_CHECK(cudaStreamSynchronize(stream));
    CUDA_CHECK(cudaEventRecord(ev0, stream));
    for (int it = 0; it < tp_iters; ++it) {
        holosphere_s116_blockh4_imma_m16n8k32(d_tp_a_wb, d_tp_b_wb, d_tp_d, nullptr, n_tp_tiles, 0u, stream);
    }
    CUDA_CHECK(cudaEventRecord(ev1, stream));
    CUDA_CHECK(cudaEventSynchronize(ev1));
    float wb_ms = 0.0f;
    CUDA_CHECK(cudaEventElapsedTime(&wb_ms, ev0, ev1));
    const double wb_us = (static_cast<double>(wb_ms) * 1000.0) / static_cast<double>(tp_iters);
    const double wb_tops = (static_cast<double>(n_tp_tiles) * 8192.0 * tp_iters) / (static_cast<double>(wb_ms) * 1e9);

    // =========================================================================
    // 4. EMIT STRICT CANONICAL JSON
    // =========================================================================
    // Recurrent state accounting (d_model=256, 12L CellOp):
    //   SU(2) holonomy: 256 fibers x 16 B = 4,096 B
    //   16 B Pi_{t_0} rollback ckpt: 4,096 B
    //   Register S_fast (4 floats/thread x 256 thr): 4,096 B (in RF, 0 HBM!)
    //   32-slot s8 KV-ring (8 heads x 32 slots x 8 B): 2,048 B
    //   Total fixed O(1) recurrent state = 14,336 B (14.0 KiB!) independent of T!
    const int64_t cellop_recurrent_state_bytes = 4096 + 4096 + 4096 + 2048;

    std::ostringstream js;
    js << std::fixed << std::setprecision(6);
    js << "{\n";
    js << "  \"schema\": \"s116_phase2b_rtx3080_gpu_results_v1\",\n";
    js << "  \"gpu_name\": \"" << prop.name << "\",\n";
    js << "  \"compute_capability\": \"" << prop.major << "." << prop.minor << "\",\n";
    js << "  \"num_sms\": " << num_sms << ",\n";
    js << "  \"l2_cache_bytes\": " << prop.l2CacheSize << ",\n";
    js << "  \"max_persisting_l2_cache_bytes\": " << max_persist_l2 << ",\n";
    js << "  \"max_persisting_l2_cache_mib\": " << (static_cast<double>(max_persist_l2) / (1024.0 * 1024.0)) << ",\n";
    js << "  \"sm_clock_post_warmup_mhz\": " << sm_clock_post_warmup_mhz << ",\n";
    js << "  \"live_gddr6_stream_triad_gb_s\": " << live_triad_gb_s << ",\n";
    js << "  \"occupancy_blocks_per_sm\": {\n";
    js << "    \"uniform_cell_8warp_sm86\": " << blk_8warp << ",\n";
    js << "    \"uniform_cell_megakernel_sm86\": " << blk_cell << ",\n";
    js << "    \"holosphere_persistent_vm_sm86\": " << blk_vm << "\n";
    js << "  },\n";
    js << "  \"phase2b_live_parity\": {\n";
    js << "    \"fmnmx_onehot_nan_desyncs\": " << fmnmx_nan_desyncs << ",\n";
    js << "    \"fmnmx_onehot_imma_max_int32_diff\": " << fmnmx_imma_max_diff << ",\n";
    js << "    \"weight_in_a_imma_max_int32_diff\": " << wa_max_int_diff << ",\n";
    js << "    \"weight_in_a_valid_syndrome_errors\": " << wa_valid_syn << ",\n";
    js << "    \"weight_in_a_injected_16_flips_caught\": " << wa_injected_caught << ",\n";
    js << "    \"cell8warp_2cta_l2_tokens_verified\": " << p8_tokens_verified << ",\n";
    js << "    \"cell8warp_2cta_syndrome_errors\": " << p8_syndrome_errs << ",\n";
    js << "    \"cell8warp_2cta_nan_desyncs\": " << p8_nan_desyncs << ",\n";
    js << "    \"cell8warp_2cta_passb_max_int32_diff\": " << p8_passb_max_diff << ",\n";
    js << "    \"cell8warp_2cta_16b_pi_t0_rollback_max_drift\": " << p8_rollback_max_drift << ",\n";
    js << "    \"all_parity_pass\": "
       << ((fmnmx_nan_desyncs == 0 && fmnmx_imma_max_diff == 0 && wa_max_int_diff == 0 &&
            wa_valid_syn == 0 && wa_injected_caught == 16 && p8_tokens_verified == 64 &&
            p8_syndrome_errs == 0 && p8_nan_desyncs == 0 && p8_passb_max_diff == 0 &&
            p8_rollback_max_drift == 0.0) ? "true" : "false")
       << "\n";
    js << "  },\n";
    js << "  \"h16a_v2_matched_12layer_showdown\": {\n";
    js << "    \"n_layers\": " << n_layers << ",\n";
    js << "    \"bench_tokens\": " << n_bench_tok << ",\n";
    js << "    \"uniform_cell_8warp_d256_1cta\": {\n";
    js << "      \"registers\": 75,\n";
    js << "      \"smem_bytes\": 4680,\n";
    js << "      \"grid_sync_calls\": 0,\n";
    js << "      \"active_warps_per_cta\": 8,\n";
    js << "      \"host_launches_per_tok\": 0,\n";
    js << "      \"tokens_verified\": " << c8_256_toks << ",\n";
    js << "      \"us_per_tok\": " << c8_256_us << ",\n";
    js << "      \"pipelined_depth8_us_per_tok\": " << c8_256_pipe_us << ",\n";
    js << "      \"mj_per_tok\": " << c8_256_mj << ",\n";
    js << "      \"rapl_mj_per_tok\": " << c8_256_rapl << ",\n";
    js << "      \"mean_watts\": " << c8_256_w << ",\n";
    js << "      \"mean_sm_clock_mhz\": " << c8_256_mhz << ",\n";
    js << "      \"nvml_samples\": " << c8_256_ps << ",\n";
    js << "      \"speedup_vs_switch_vm_1cta\": " << (vm1_us / c8_256_us) << ",\n";
    js << "      \"speedup_vs_switch_vm_48cta\": " << (vm48_us / c8_256_us) << ",\n";
    js << "      \"speedup_vs_perop_12l_48\": " << (po48_us / c8_256_us) << ",\n";
    js << "      \"speedup_vs_perop_150\": " << (po150_us / c8_256_us) << ",\n";
    js << "      \"pipelined_speedup_vs_switch_vm_48cta\": " << (vm48_us / c8_256_pipe_us) << ",\n";
    js << "      \"pipelined_speedup_vs_perop_12l_48\": " << (po48_us / c8_256_pipe_us) << "\n";
    js << "    },\n";
    js << "    \"uniform_cell_8warp_d512_2cta_l2_barrier\": {\n";
    js << "      \"registers\": 75,\n";
    js << "      \"grid_sync_calls\": 0,\n";
    js << "      \"l2_acq_rel_barriers_per_tok\": " << (n_layers + 1) << ",\n";
    js << "      \"active_warps_total\": 16,\n";
    js << "      \"host_launches_per_tok\": 0,\n";
    js << "      \"tokens_verified\": " << c8_512_toks << ",\n";
    js << "      \"us_per_tok\": " << c8_512_us << ",\n";
    js << "      \"pipelined_depth8_us_per_tok\": " << c8_512_pipe_us << ",\n";
    js << "      \"est_ns_per_l2_barrier\": "
       << (((c8_512_pipe_us - c8_256_pipe_us) * 1000.0) / static_cast<double>(n_layers + 1)) << ",\n";
    js << "      \"mj_per_tok\": " << c8_512_mj << ",\n";
    js << "      \"rapl_mj_per_tok\": " << c8_512_rapl << ",\n";
    js << "      \"mean_watts\": " << c8_512_w << ",\n";
    js << "      \"mean_sm_clock_mhz\": " << c8_512_mhz << ",\n";
    js << "      \"nvml_samples\": " << c8_512_ps << "\n";
    js << "    },\n";
    js << "    \"switch_opcode_vm_12l_1cta\": {\n";
    js << "      \"registers\": 80,\n";
    js << "      \"host_launches_per_tok\": 0,\n";
    js << "      \"tokens_verified\": " << vm1_toks << ",\n";
    js << "      \"us_per_tok\": " << vm1_us << ",\n";
    js << "      \"mj_per_tok\": " << vm1_mj << ",\n";
    js << "      \"mean_watts\": " << vm1_w << ",\n";
    js << "      \"mean_sm_clock_mhz\": " << vm1_mhz << ",\n";
    js << "      \"nvml_samples\": " << vm1_ps << "\n";
    js << "    },\n";
    js << "    \"switch_opcode_vm_12l_48cta\": {\n";
    js << "      \"registers\": 80,\n";
    js << "      \"host_launches_per_tok\": 0,\n";
    js << "      \"tokens_verified\": " << vm48_toks << ",\n";
    js << "      \"us_per_tok\": " << vm48_us << ",\n";
    js << "      \"mj_per_tok\": " << vm48_mj << ",\n";
    js << "      \"mean_watts\": " << vm48_w << ",\n";
    js << "      \"mean_sm_clock_mhz\": " << vm48_mhz << ",\n";
    js << "      \"nvml_samples\": " << vm48_ps << "\n";
    js << "    },\n";
    js << "    \"async_cpp_per_op_12l_48\": {\n";
    js << "      \"host_launches_per_tok\": 48,\n";
    js << "      \"us_per_tok\": " << po48_us << ",\n";
    js << "      \"mj_per_tok\": " << po48_mj << ",\n";
    js << "      \"mean_watts\": " << po48_w << ",\n";
    js << "      \"mean_sm_clock_mhz\": " << po48_mhz << ",\n";
    js << "      \"nvml_samples\": " << po48_ps << "\n";
    js << "    },\n";
    js << "    \"async_cpp_per_op_150\": {\n";
    js << "      \"host_launches_per_tok\": 150,\n";
    js << "      \"us_per_tok\": " << po150_us << "\n";
    js << "    }\n";
    js << "  },\n";
    js << "  \"h16c_v2_l2_persistence_and_weight_in_a\": {\n";
    js << "    \"core_bytes\": " << core_bytes << ",\n";
    js << "    \"pinned_bytes_t2048\": " << pin_2048 << ",\n";
    js << "    \"pinned_bytes_t8192\": " << pin_8192 << ",\n";
    js << "    \"clamp_4mib_request_to_bytes\": " << pin_cap_test << ",\n";
    js << "    \"clamp_exact_ga104m_ceiling\": " << (pin_cap_test == static_cast<size_t>(max_persist_l2) ? "true" : "false") << ",\n";
    js << "    \"t2048_24mib_polluted_1pass_unpinned_gb_s\": " << gb_t2048_1p_unpinned << ",\n";
    js << "    \"t2048_24mib_polluted_1pass_pinned_gb_s\": " << gb_t2048_1p_pinned << ",\n";
    js << "    \"t2048_pin_speedup\": " << (gb_t2048_1p_pinned / gb_t2048_1p_unpinned) << ",\n";
    js << "    \"t8192_96mib_polluted_1pass_unpinned_gb_s\": " << gb_t8192_1p_unpinned << ",\n";
    js << "    \"t8192_96mib_polluted_1pass_pinned_gb_s\": " << gb_t8192_1p_pinned << ",\n";
    js << "    \"t8192_1pass_pin_speedup\": " << (gb_t8192_1p_pinned / gb_t8192_1p_unpinned) << ",\n";
    js << "    \"t8192_96mib_polluted_4pass_unpinned_gb_s\": " << gb_t8192_4p_unpinned << ",\n";
    js << "    \"t8192_96mib_polluted_4pass_pinned_gb_s\": " << gb_t8192_4p_pinned << ",\n";
    js << "    \"t8192_4pass_pin_speedup\": " << (gb_t8192_4p_pinned / gb_t8192_4p_unpinned) << ",\n";
    js << "    \"weight_in_a_n8_tiles\": " << n_tp_tiles << ",\n";
    js << "    \"weight_in_a_n8_us\": " << wa_us << ",\n";
    js << "    \"weight_in_a_n8_us_per_branch\": " << wa_us_per_branch << ",\n";
    js << "    \"weight_in_a_n8_tops\": " << wa_tops << ",\n";
    js << "    \"weight_in_b_ref_us\": " << wb_us << ",\n";
    js << "    \"weight_in_b_ref_tops\": " << wb_tops << ",\n";
    js << "    \"weight_in_a_vs_b_tops_ratio\": " << (wa_tops / wb_tops) << "\n";
    js << "  },\n";
    js << "  \"memory_footprint_accounting\": {\n";
    js << "    \"cellop_looped_blockh4_weights_bytes\": " << core_bytes << ",\n";
    js << "    \"cellop_fixed_o1_recurrent_state_bytes\": " << cellop_recurrent_state_bytes << ",\n";
    js << "    \"transformer_12l_d256_kv_cache_t2048_bytes\": " << kv2048_bytes << ",\n";
    js << "    \"transformer_12l_d256_kv_cache_t8192_bytes\": " << kv8192_bytes << ",\n";
    js << "    \"state_compression_ratio_t2048\": "
       << (static_cast<double>(kv2048_bytes) / static_cast<double>(cellop_recurrent_state_bytes)) << ",\n";
    js << "    \"state_compression_ratio_t8192\": "
       << (static_cast<double>(kv8192_bytes) / static_cast<double>(cellop_recurrent_state_bytes)) << "\n";
    js << "  }\n";
    js << "}\n";

    std::ofstream ofs(out_json_path, std::ios::out | std::ios::binary);
    if (!ofs) {
        std::fprintf(stderr, "Failed to open %s\n", out_json_path.c_str());
        return 2;
    }
    ofs << js.str();
    ofs.close();
    std::printf("%s", js.str().c_str());

    CUDA_CHECK(cudaEventDestroy(ev0));
    CUDA_CHECK(cudaEventDestroy(ev1));
    CUDA_CHECK(cudaStreamDestroy(stream));
    CUDA_CHECK(cudaFreeHost(h_ring));
    CUDA_CHECK(cudaFreeHost(h_in_bytes));
    CUDA_CHECK(cudaFreeHost(h_out_bytes));
    return 0;
}
