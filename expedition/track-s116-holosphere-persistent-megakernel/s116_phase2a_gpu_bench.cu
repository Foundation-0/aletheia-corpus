// Track S116 Phase-2a Live RTX 3080 (GA104M sm_86) Zone-B Parity & Benchmark Runner.
//
// Executes strictly inside:
//   mlos gpu-lease --mode train -- mlos stamp-run \
//     --profile <mlos_profile> --zone B --require-gpu \
//     --output mlos_zone_b_s116_phase2a.json -- /tmp/s116_phase2a/s116_bench <out_json>
//
// Tests live on sm_86 silicon:
//   1. H16a Hardware & Numerical Parity:
//      - s116_blockh4_imma_m16n8k32_sm86 (bit-exact int32 vs CPU int64 + 2-shfl [16,11,4] syndrome)
//      - s116_blockh4_dp4a_gemv_sm86 (bit-exact dp4a + live syndrome catch)
//      - s116_warp_norm_sm86 (S^3 0.0% bleed vs S^15 vs S^31 + fused warp_absmax max|q|==127)
//      - s116_su2_cayley_step_sm86 (unit norm + Beltrami Cayley2x2 + non-sticky zero fallback)
//      - uniform_cell_megakernel_sm86 (48-CTA cooperative launch + cudaHostAllocMapped byte ring,
//        256 wrapped tokens at 0 host launches/tok + flags&1 verbatim "Nat.add_comm" KV-ring +
//        16 B Pi_{t_0} holonomy rollback across scribe->weaver->prover)
//      - holosphere_persistent_vm_sm86 (48-CTA cooperative launch, 256 wrapped tokens at 0 launches/tok)
//   2. H16a Fixed Launch Envelope Showdown (48-op token pass, 512 steady-state tokens, 100 Hz NVML mJ/tok):
//      - Per-op host-launched CUDA sequence (48 launches/tok)
//      - holosphere_persistent_vm_sm86 (switch(opcode) control, 0 launches/tok)
//      - uniform_cell_megakernel_sm86 (switch-free CellOp, 0 launches/tok)
//   3. H16b Norm Kernel Microbench Preview:
//      - Global cross-warp nGPT L2 norm vs S^3 (4) vs S^15 (16) vs S^31 (32)
//   4. H16c Super-HBM On-Chip L2/SRAM Residency Showdown (vs Live GA104M STREAM Triad):
//      - Live STREAM Triad (64 MiB arrays)
//      - 1.406 MiB (< 4 MiB L2) looped A_16 Block-H4 persistent CellOp core vs 16.0 MiB HBM-spilling core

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
// 100 Hz NVML Power Integrator (dlopen libnvidia-ml.so.1, zero external deps)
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
        // NVML_CLOCK_SM == 1
        if (fn_clock(device, 1u, &mhz) != 0) return 0u;
        return mhz;
    }
};

struct PowerWindow {
    std::atomic<bool> stop{false};
    std::vector<double> watts;
    std::vector<unsigned int> sm_clocks;
    std::vector<double> times_s;
    std::thread th;
    std::chrono::steady_clock::time_point t0;

    void start(const NvmlPowerSampler& sampler) {
        stop.store(false, std::memory_order_release);
        watts.clear();
        sm_clocks.clear();
        times_s.clear();
        t0 = std::chrono::steady_clock::now();
        th = std::thread([this, &sampler]() {
            while (!stop.load(std::memory_order_acquire)) {
                double t = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                watts.push_back(sampler.read_watts());
                sm_clocks.push_back(sampler.read_sm_clock_mhz());
                times_s.push_back(t);
                std::this_thread::sleep_for(std::chrono::milliseconds(5));
            }
        });
    }

    void finish(double elapsed_s, double& out_joules, double& out_mean_w, double& out_mean_mhz, int& out_samples) {
        stop.store(true, std::memory_order_release);
        if (th.joinable()) th.join();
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
// Host Reference Helpers (A_16 Block-H4 + [16,11,4] Parity + BF16/FP16)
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
// Live Benchmark Kernels: STREAM Triad, Global nGPT L2 Norm, & H16c Residency
// ---------------------------------------------------------------------------

__global__ void s116_stream_triad_kernel(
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

// Global cross-warp nGPT L2 norm baseline (1 CTA = 1 row of d_model = 256, requires __syncthreads!)
__global__ __launch_bounds__(256, 4)
void s116_global_ngpt_l2_norm_baseline(
    const float4* __restrict__ x_in, float4* __restrict__ y_out, int n_rows, int n_quads_per_row, float eps
) {
    __shared__ float sh_warp_sq[8];
    const int row = static_cast<int>(blockIdx.x);
    if (row >= n_rows) return;
    const int tid = static_cast<int>(threadIdx.x);
    const int lane = tid & 31;
    const int wid = tid >> 5;
    float sq = 0.0f;
    for (int q = tid; q < n_quads_per_row; q += blockDim.x) {
        float4 v = x_in[static_cast<int64_t>(row) * n_quads_per_row + q];
        sq = fmaf(v.x, v.x, fmaf(v.y, v.y, fmaf(v.z, v.z, fmaf(v.w, v.w, sq))));
    }
    #pragma unroll
    for (int off = 16; off > 0; off >>= 1) sq += __shfl_xor_sync(0xffffffffu, sq, off);
    if (lane == 0) sh_warp_sq[wid] = sq;
    __syncthreads();
    if (wid == 0) {
        float wv = (lane < 8) ? sh_warp_sq[lane] : 0.0f;
        #pragma unroll
        for (int off = 4; off > 0; off >>= 1) wv += __shfl_xor_sync(0xffffffffu, wv, off);
        if (lane == 0) sh_warp_sq[0] = rsqrtf(fmaf(eps, eps, wv));
    }
    __syncthreads();
    const float inv = sh_warp_sq[0];
    for (int q = tid; q < n_quads_per_row; q += blockDim.x) {
        float4 v = x_in[static_cast<int64_t>(row) * n_quads_per_row + q];
        y_out[static_cast<int64_t>(row) * n_quads_per_row + q] =
            make_float4(v.x * inv, v.y * inv, v.z * inv, v.w * inv);
    }
}

// H16c Super-HBM Residency Kernel: 48 CTAs x 256 threads (384 warps) streaming
// A_16 Block-H4 uint4 weight tiles + live Sylvester H_4 unpack + dp4a.s32.s32
// across R looped passes over either 1.406 MiB (< 4 MiB L2!) or 16.0 MiB (> 4 MiB L2).
__global__ __launch_bounds__(256, 2)
void s116_h16c_blockh4_residency_probe_sm86(
    const uint4* __restrict__ weights_u4,    // [n_u4] packed A_16 Block-H4 weights (2 u64 per u4)
    const int4* __restrict__ x_s8,           // [16] persistent activation vector in L1/const
    int32_t* __restrict__ out_sink,          // [gridDim.x * blockDim.x] anti-DCE sink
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

    int cell_blk_per_sm = 0, vm_blk_per_sm = 0;
    CUDA_CHECK(static_cast<cudaError_t>(
        holosphere_s116_query_coop_occupancy(&cell_blk_per_sm, &vm_blk_per_sm)
    ));
    const int num_sms = prop.multiProcessorCount;

    // =========================================================================
    // 0. P0 CLOCK WARMUP + LIVE STREAM TRIAD & H16c SUPER-HBM RESIDENCY FIRST!
    // (Warms GA104M cleanly out of P8 210 MHz idle into P0 ~1710 MHz boost!)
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
            s116_stream_triad_kernel<<<num_sms * 4, 256>>>(d_ta, d_tb, d_tc, 1.5f, triad_n4);
        }
        CUDA_CHECK(cudaDeviceSynchronize());
    };
    keep_p0_warm();
    const unsigned int sm_clock_post_warmup_mhz = nvml.read_sm_clock_mhz();

    cudaEvent_t te0, te1;
    CUDA_CHECK(cudaEventCreate(&te0));
    CUDA_CHECK(cudaEventCreate(&te1));
    const int triad_iters = 30;
    CUDA_CHECK(cudaEventRecord(te0));
    for (int it = 0; it < triad_iters; ++it) s116_stream_triad_kernel<<<num_sms * 4, 256>>>(d_ta, d_tb, d_tc, 1.5f, triad_n4);
    CUDA_CHECK(cudaEventRecord(te1));
    CUDA_CHECK(cudaEventSynchronize(te1));
    float triad_ms = 0.0f;
    CUDA_CHECK(cudaEventElapsedTime(&triad_ms, te0, te1));
    const double triad_bytes = 3.0 * static_cast<double>(triad_n4) * sizeof(float4) * triad_iters;
    const double live_triad_gb_s = triad_bytes / (static_cast<double>(triad_ms) * 1e6);

    const int32_t l2_bytes = 1474560;      // 1.40625 MiB (exact 2,621,440 unique params @ 4.5 bpp!)
    const int32_t hbm_bytes = 16777216;    // 16.000 MiB (4x larger than GA104M 4 MiB L2 -> guaranteed HBM!)
    const int32_t l2_n_u4 = l2_bytes / 16;
    const int32_t hbm_n_u4 = hbm_bytes / 16;
    const int32_t l2_passes = 100;
    const int32_t hbm_passes = 9;

    uint4 *d_w_l2 = nullptr, *d_w_hbm = nullptr;
    int4* d_x_res = nullptr;
    int32_t* d_sink = nullptr;
    CUDA_CHECK(cudaMalloc(&d_w_l2, l2_bytes));
    CUDA_CHECK(cudaMalloc(&d_w_hbm, hbm_bytes));
    CUDA_CHECK(cudaMalloc(&d_x_res, 16 * sizeof(int4)));
    CUDA_CHECK(cudaMalloc(&d_sink, num_sms * 2 * 256 * sizeof(int32_t)));
    CUDA_CHECK(cudaMemset(d_w_l2, 0x35, l2_bytes));
    CUDA_CHECK(cudaMemset(d_w_hbm, 0x35, hbm_bytes));
    CUDA_CHECK(cudaMemset(d_x_res, 0x05, 16 * sizeof(int4)));

    auto bench_residency = [&](const uint4* w_ptr, int32_t n_u4, int32_t n_passes) -> double {
        const int grid = num_sms * 2;
        for (int w = 0; w < 5; ++w) {
            s116_h16c_blockh4_residency_probe_sm86<<<grid, 256>>>(w_ptr, d_x_res, d_sink, n_u4, n_passes);
        }
        CUDA_CHECK(cudaDeviceSynchronize());
        const int iters = 30;
        CUDA_CHECK(cudaEventRecord(te0));
        for (int it = 0; it < iters; ++it) {
            s116_h16c_blockh4_residency_probe_sm86<<<grid, 256>>>(w_ptr, d_x_res, d_sink, n_u4, n_passes);
        }
        CUDA_CHECK(cudaEventRecord(te1));
        CUDA_CHECK(cudaEventSynchronize(te1));
        float ms = 0.0f;
        CUDA_CHECK(cudaEventElapsedTime(&ms, te0, te1));
        const double total_bytes = static_cast<double>(n_u4) * 16.0 * n_passes * iters;
        return total_bytes / (static_cast<double>(ms) * 1e6);
    };
    const double h16c_l2_resident_gb_s = bench_residency(d_w_l2, l2_n_u4, l2_passes);
    const double h16c_hbm_spilling_gb_s = bench_residency(d_w_hbm, hbm_n_u4, hbm_passes);

    CUDA_CHECK(cudaEventDestroy(te0));
    CUDA_CHECK(cudaEventDestroy(te1));

    // =========================================================================
    // 1. LIVE HARDWARE PARITY SUITE (H16a)
    // =========================================================================

    // 1a. Block-H4 -> IMMA.16832 bit-exact int32 parity + 2-shfl [16,11,4] syndrome
    const int n_imma_tiles = 16;
    std::vector<int8_t> h_a_s8(n_imma_tiles * 512);
    std::vector<uint64_t> h_b_u64(n_imma_tiles * 16);
    std::vector<int32_t> h_d_ref(n_imma_tiles * 128, 0);
    for (int t = 0; t < n_imma_tiles; ++t) {
        for (int i = 0; i < 512; ++i) {
            h_a_s8[t * 512 + i] = static_cast<int8_t>(((t * 13 + i * 7) % 25) - 12);
        }
        int8_t b_col[256];
        for (int b = 0; b < 16; ++b) {
            int nibs[16];
            for (int j = 0; j < 16; ++j) nibs[j] = ((t * 5 + b * 11 + j * 3) % 15) - 7;
            uint64_t w64 = host_pack_blockh4(nibs);
            h_b_u64[t * 16 + b] = w64;
            uint32_t syn = 0;
            host_unpack_blockh4_s8(w64, b_col + b * 16, true, syn);
        }
        for (int r = 0; r < 16; ++r) {
            for (int n = 0; n < 8; ++n) {
                int64_t acc = 0;
                for (int k = 0; k < 32; ++k) {
                    acc += static_cast<int64_t>(h_a_s8[t * 512 + r * 32 + k]) *
                           static_cast<int64_t>(b_col[n * 32 + k]);
                }
                h_d_ref[t * 128 + r * 8 + n] = static_cast<int32_t>(acc);
            }
        }
    }

    int8_t* d_a_s8 = nullptr;
    uint64_t* d_b_u64 = nullptr;
    int32_t* d_d_s32 = nullptr;
    uint32_t* d_syn_err = nullptr;
    CUDA_CHECK(cudaMalloc(&d_a_s8, h_a_s8.size()));
    CUDA_CHECK(cudaMalloc(&d_b_u64, h_b_u64.size() * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&d_d_s32, h_d_ref.size() * sizeof(int32_t)));
    CUDA_CHECK(cudaMalloc(&d_syn_err, sizeof(uint32_t)));
    CUDA_CHECK(cudaMemcpy(d_a_s8, h_a_s8.data(), h_a_s8.size(), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_b_u64, h_b_u64.data(), h_b_u64.size() * sizeof(uint64_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemset(d_syn_err, 0, sizeof(uint32_t)));

    CUDA_CHECK(static_cast<cudaError_t>(
        holosphere_s116_blockh4_imma_m16n8k32(d_a_s8, d_b_u64, d_d_s32, d_syn_err, n_imma_tiles, 1u, nullptr)
    ));
    CUDA_CHECK(cudaDeviceSynchronize());

    std::vector<int32_t> h_d_gpu(h_d_ref.size());
    uint32_t h_syn_valid = 999;
    CUDA_CHECK(cudaMemcpy(h_d_gpu.data(), d_d_s32, h_d_gpu.size() * sizeof(int32_t), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(&h_syn_valid, d_syn_err, sizeof(uint32_t), cudaMemcpyDeviceToHost));

    int64_t imma_max_int_diff = 0;
    for (size_t i = 0; i < h_d_ref.size(); ++i) {
        int64_t diff = std::llabs(static_cast<int64_t>(h_d_gpu[i]) - static_cast<int64_t>(h_d_ref[i]));
        if (diff > imma_max_int_diff) imma_max_int_diff = diff;
    }

    // Inject 16 single-bit LSB flips (1 per tile on block 0) -> MUST catch 16/16 & zero col 0!
    std::vector<uint64_t> h_b_corrupt = h_b_u64;
    for (int t = 0; t < n_imma_tiles; ++t) {
        h_b_corrupt[t * 16 + 0] ^= (1ULL << ((t % 16) * 4));
    }
    CUDA_CHECK(cudaMemcpy(d_b_u64, h_b_corrupt.data(), h_b_corrupt.size() * sizeof(uint64_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemset(d_syn_err, 0, sizeof(uint32_t)));
    CUDA_CHECK(static_cast<cudaError_t>(
        holosphere_s116_blockh4_imma_m16n8k32(d_a_s8, d_b_u64, d_d_s32, d_syn_err, n_imma_tiles, 1u, nullptr)
    ));
    CUDA_CHECK(cudaDeviceSynchronize());
    uint32_t h_syn_injected = 0;
    CUDA_CHECK(cudaMemcpy(&h_syn_injected, d_syn_err, sizeof(uint32_t), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(d_b_u64, h_b_u64.data(), h_b_u64.size() * sizeof(uint64_t), cudaMemcpyHostToDevice));

    // 1b. Block-H4 -> dp4a GEMV parity
    const int gemv_M = 64, gemv_K = 256;
    std::vector<uint64_t> h_gw(gemv_M * (gemv_K >> 4));
    std::vector<__half> h_gs(gemv_M * (gemv_K >> 5));
    std::vector<int8_t> h_gx(gemv_K);
    for (int k = 0; k < gemv_K; ++k) h_gx[k] = static_cast<int8_t>(((k * 7) % 21) - 10);
    std::vector<float> h_gy_ref(gemv_M, 0.0f);
    for (int m = 0; m < gemv_M; ++m) {
        for (int b = 0; b < (gemv_K >> 4); ++b) {
            int nibs[16];
            for (int j = 0; j < 16; ++j) nibs[j] = ((m * 5 + b * 7 + j * 3) % 15) - 7;
            h_gw[m * (gemv_K >> 4) + b] = host_pack_blockh4(nibs);
        }
        for (int s = 0; s < (gemv_K >> 5); ++s) {
            h_gs[m * (gemv_K >> 5) + s] = __float2half(0.125f + 0.03125f * static_cast<float>((m + s) % 4));
        }
        float acc = 0.0f;
        for (int b = 0; b < (gemv_K >> 4); ++b) {
            int8_t dec[16];
            uint32_t syn = 0;
            host_unpack_blockh4_s8(h_gw[m * (gemv_K >> 4) + b], dec, true, syn);
            int idot = 0;
            for (int j = 0; j < 16; ++j) idot += static_cast<int>(dec[j]) * static_cast<int>(h_gx[b * 16 + j]);
            acc += static_cast<float>(idot) * (__half2float(h_gs[m * (gemv_K >> 5) + (b >> 1)]) * 0.5f * 0.25f);
        }
        h_gy_ref[m] = acc;
    }
    uint64_t* d_gw = nullptr;
    __half* d_gs = nullptr;
    int8_t* d_gx = nullptr;
    float* d_gy = nullptr;
    CUDA_CHECK(cudaMalloc(&d_gw, h_gw.size() * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&d_gs, h_gs.size() * sizeof(__half)));
    CUDA_CHECK(cudaMalloc(&d_gx, h_gx.size()));
    CUDA_CHECK(cudaMalloc(&d_gy, gemv_M * sizeof(float)));
    CUDA_CHECK(cudaMemcpy(d_gw, h_gw.data(), h_gw.size() * sizeof(uint64_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_gs, h_gs.data(), h_gs.size() * sizeof(__half), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_gx, h_gx.data(), h_gx.size(), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemset(d_syn_err, 0, sizeof(uint32_t)));
    CUDA_CHECK(static_cast<cudaError_t>(
        holosphere_s116_blockh4_dp4a_gemv(d_gw, d_gs, d_gx, 0.25f, d_gy, d_syn_err, gemv_M, gemv_K, 1u, nullptr)
    ));
    CUDA_CHECK(cudaDeviceSynchronize());
    std::vector<float> h_gy_gpu(gemv_M);
    uint32_t h_dp4a_syn = 999;
    CUDA_CHECK(cudaMemcpy(h_gy_gpu.data(), d_gy, gemv_M * sizeof(float), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(&h_dp4a_syn, d_syn_err, sizeof(uint32_t), cudaMemcpyDeviceToHost));
    double dp4a_max_err = 0.0;
    for (int m = 0; m < gemv_M; ++m) {
        dp4a_max_err = std::max(dp4a_max_err, static_cast<double>(std::fabs(h_gy_gpu[m] - h_gy_ref[m])));
    }

    // 1c. Warp Norm (S^3 / S^15 / S^31) + fused warp_absmax s8 quant parity + H16b latency preview
    const int norm_rows = 4096;
    const int norm_quads_per_row = 64;  // d_model = 256
    const int64_t total_norm_quads = static_cast<int64_t>(norm_rows) * norm_quads_per_row;
    std::vector<float> h_nx(total_norm_quads * 4);
    for (int64_t i = 0; i < total_norm_quads * 4; ++i) {
        h_nx[i] = std::sin(static_cast<float>(i) * 0.37f + 0.2f) * 2.0f;
    }
    float* d_nx = nullptr;
    float* d_ny = nullptr;
    uint32_t* d_nq_s8 = nullptr;
    float* d_nsc = nullptr;
    CUDA_CHECK(cudaMalloc(&d_nx, h_nx.size() * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_ny, h_nx.size() * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_nq_s8, total_norm_quads * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_nsc, total_norm_quads * sizeof(float)));
    CUDA_CHECK(cudaMemcpy(d_nx, h_nx.data(), h_nx.size() * sizeof(float), cudaMemcpyHostToDevice));

    // Verify S^31 fused warp_absmax s8 hits max|q| == 127 live on GPU!
    CUDA_CHECK(static_cast<cudaError_t>(
        holosphere_s116_warp_norm_quant_s8(d_nx, d_ny, d_nq_s8, d_nsc, total_norm_quads, 32u, 1e-6f, nullptr)
    ));
    CUDA_CHECK(cudaDeviceSynchronize());
    std::vector<uint32_t> h_nq32(8);
    std::vector<float> h_ny32(32);
    CUDA_CHECK(cudaMemcpy(h_nq32.data(), d_nq_s8, 8 * sizeof(uint32_t), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_ny32.data(), d_ny, 32 * sizeof(float), cudaMemcpyDeviceToHost));
    int gpu_s31_max_abs_q = 0;
    double gpu_s31_norm_err = 0.0;
    double sq32 = 0.0;
    for (int i = 0; i < 32; ++i) sq32 += static_cast<double>(h_ny32[i]) * h_ny32[i];
    gpu_s31_norm_err = std::fabs(std::sqrt(sq32) - 1.0);
    for (int q = 0; q < 8; ++q) {
        for (int b = 0; b < 4; ++b) {
            int8_t v = static_cast<int8_t>((h_nq32[q] >> (b * 8)) & 0xFFu);
            gpu_s31_max_abs_q = std::max(gpu_s31_max_abs_q, std::abs(static_cast<int>(v)));
        }
    }

    // Verify S^3 exact 0.0 cross-bank bleed live on GPU
    CUDA_CHECK(static_cast<cudaError_t>(
        holosphere_s116_warp_norm_quant_s8(d_nx, d_ny, nullptr, nullptr, 64, 4u, 1e-6f, nullptr)
    ));
    CUDA_CHECK(cudaDeviceSynchronize());
    std::vector<float> h_s3_base(8);
    CUDA_CHECK(cudaMemcpy(h_s3_base.data(), d_ny, 8 * sizeof(float), cudaMemcpyDeviceToHost));
    std::vector<float> h_nx_pert(h_nx.begin(), h_nx.begin() + 256);
    h_nx_pert[4] += 7.5f;
    h_nx_pert[5] -= 4.25f;
    CUDA_CHECK(cudaMemcpy(d_nx, h_nx_pert.data(), 256 * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(static_cast<cudaError_t>(
        holosphere_s116_warp_norm_quant_s8(d_nx, d_ny, nullptr, nullptr, 64, 4u, 1e-6f, nullptr)
    ));
    CUDA_CHECK(cudaDeviceSynchronize());
    std::vector<float> h_s3_after(8);
    CUDA_CHECK(cudaMemcpy(h_s3_after.data(), d_ny, 8 * sizeof(float), cudaMemcpyDeviceToHost));
    double gpu_s3_cross_bank_bleed = 0.0;
    for (int i = 0; i < 4; ++i) {
        gpu_s3_cross_bank_bleed = std::max(gpu_s3_cross_bank_bleed, static_cast<double>(std::fabs(h_s3_base[i] - h_s3_after[i])));
    }
    CUDA_CHECK(cudaMemcpy(d_nx, h_nx.data(), 256 * sizeof(float), cudaMemcpyHostToDevice));

    // H16b norm kernel latency microbench (Global nGPT L2 vs S^3 vs S^15 vs S^31)
    auto bench_norm = [&](auto launch_fn) -> double {
        for (int w = 0; w < 20; ++w) launch_fn();
        CUDA_CHECK(cudaDeviceSynchronize());
        cudaEvent_t ev0, ev1;
        CUDA_CHECK(cudaEventCreate(&ev0));
        CUDA_CHECK(cudaEventCreate(&ev1));
        const int iters = 200;
        CUDA_CHECK(cudaEventRecord(ev0));
        for (int it = 0; it < iters; ++it) launch_fn();
        CUDA_CHECK(cudaEventRecord(ev1));
        CUDA_CHECK(cudaEventSynchronize(ev1));
        float ms = 0.0f;
        CUDA_CHECK(cudaEventElapsedTime(&ms, ev0, ev1));
        CUDA_CHECK(cudaEventDestroy(ev0));
        CUDA_CHECK(cudaEventDestroy(ev1));
        return static_cast<double>(ms) * 1000.0 / static_cast<double>(iters);  // us/call
    };
    const double us_norm_global = bench_norm([&]() {
        s116_global_ngpt_l2_norm_baseline<<<norm_rows, 256>>>(
            reinterpret_cast<const float4*>(d_nx), reinterpret_cast<float4*>(d_ny), norm_rows, norm_quads_per_row, 1e-6f
        );
    });
    const double us_norm_s3 = bench_norm([&]() {
        holosphere_s116_warp_norm_quant_s8(d_nx, d_ny, nullptr, nullptr, total_norm_quads, 4u, 1e-6f, nullptr);
    });
    const double us_norm_s15 = bench_norm([&]() {
        holosphere_s116_warp_norm_quant_s8(d_nx, d_ny, nullptr, nullptr, total_norm_quads, 16u, 1e-6f, nullptr);
    });
    const double us_norm_s31 = bench_norm([&]() {
        holosphere_s116_warp_norm_quant_s8(d_nx, d_ny, nullptr, nullptr, total_norm_quads, 32u, 1e-6f, nullptr);
    });

    // Also measure L2-resident batch-1 decode norm (rows=16, d_model=1024 -> 64 KiB << 4 MiB L2)
    // where cross-warp __syncthreads() + SMEM reduction is NOT hidden by HBM bandwidth!
    const int b1_norm_rows = 16;
    const int b1_norm_quads_per_row = 256;  // d_model = 1024
    const int64_t b1_total_quads = static_cast<int64_t>(b1_norm_rows) * b1_norm_quads_per_row;
    keep_p0_warm();
    const double us_b1_norm_global = bench_norm([&]() {
        s116_global_ngpt_l2_norm_baseline<<<b1_norm_rows, 256>>>(
            reinterpret_cast<const float4*>(d_nx), reinterpret_cast<float4*>(d_ny), b1_norm_rows, b1_norm_quads_per_row, 1e-6f
        );
    });
    const double us_b1_norm_s3 = bench_norm([&]() {
        holosphere_s116_warp_norm_quant_s8(d_nx, d_ny, nullptr, nullptr, b1_total_quads, 4u, 1e-6f, nullptr);
    });
    const double us_b1_norm_s31 = bench_norm([&]() {
        holosphere_s116_warp_norm_quant_s8(d_nx, d_ny, nullptr, nullptr, b1_total_quads, 32u, 1e-6f, nullptr);
    });

    // 1d. SU(2) Cayley + Beltrami Cayley2x2 live parity
    const int n_su2_q = 256;
    std::vector<float> h_up(n_su2_q * 4, 0.0f), h_rw(n_su2_q * 3), h_ain(n_su2_q * 4), h_cw(n_su2_q * 2);
    for (int q = 0; q < n_su2_q; ++q) {
        h_up[q * 4 + 0] = (q == 0) ? 0.0f : 1.0f;  // q=0 tests zero-norm non-sticky fallback!
        h_rw[q * 3 + 0] = (q == 0) ? 0.0f : 0.1f * ((q % 5) - 2);
        h_rw[q * 3 + 1] = (q == 0) ? 0.0f : -0.08f * ((q % 3) - 1);
        h_rw[q * 3 + 2] = (q == 0) ? 0.0f : 0.06f * ((q % 7) - 3);
        for (int c = 0; c < 4; ++c) h_ain[q * 4 + c] = std::sin(static_cast<float>(q * 4 + c) * 0.25f + 0.5f);
        h_cw[q * 2 + 0] = 0.5f * ((q % 4) - 1.5f);
        h_cw[q * 2 + 1] = -0.35f * ((q % 5) - 2.0f);
    }
    float *d_up, *d_rw, *d_ain, *d_cw, *d_un, *d_aout;
    CUDA_CHECK(cudaMalloc(&d_up, h_up.size() * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_rw, h_rw.size() * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_ain, h_ain.size() * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_cw, h_cw.size() * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_un, h_up.size() * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_aout, h_ain.size() * sizeof(float)));
    CUDA_CHECK(cudaMemcpy(d_up, h_up.data(), h_up.size() * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_rw, h_rw.data(), h_rw.size() * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_ain, h_ain.data(), h_ain.size() * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_cw, h_cw.data(), h_cw.size() * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(static_cast<cudaError_t>(
        holosphere_s116_su2_cayley_step_f32(d_up, d_rw, d_ain, d_cw, d_un, d_aout, n_su2_q, 1e-6f, nullptr)
    ));
    CUDA_CHECK(cudaDeviceSynchronize());
    std::vector<float> h_un_gpu(h_up.size()), h_aout_gpu(h_ain.size());
    CUDA_CHECK(cudaMemcpy(h_un_gpu.data(), d_un, h_un_gpu.size() * sizeof(float), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_aout_gpu.data(), d_aout, h_aout_gpu.size() * sizeof(float), cudaMemcpyDeviceToHost));
    bool su2_zero_fallback_identity =
        (std::fabs(h_un_gpu[0] - 1.0f) < 1e-6f && std::fabs(h_un_gpu[1]) < 1e-6f &&
         std::fabs(h_un_gpu[2]) < 1e-6f && std::fabs(h_un_gpu[3]) < 1e-6f);
    double su2_max_norm_drift = 0.0;
    double cayley_max_isometry_err = 0.0;
    for (int q = 0; q < n_su2_q; ++q) {
        double un2 = 0.0, in2 = 0.0, out2 = 0.0;
        for (int c = 0; c < 4; ++c) {
            un2 += static_cast<double>(h_un_gpu[q * 4 + c]) * h_un_gpu[q * 4 + c];
            in2 += static_cast<double>(h_ain[q * 4 + c]) * h_ain[q * 4 + c];
            out2 += static_cast<double>(h_aout_gpu[q * 4 + c]) * h_aout_gpu[q * 4 + c];
        }
        su2_max_norm_drift = std::max(su2_max_norm_drift, std::fabs(std::sqrt(un2) - 1.0));
        cayley_max_isometry_err = std::max(cayley_max_isometry_err, std::fabs(std::sqrt(out2) - std::sqrt(in2)));
    }

    // =========================================================================
    // 2. LIVE 48-CTA COOPERATIVE PERSISTENT MEGAKERNEL PARITY & H16a SHOWDOWN
    // =========================================================================
    const int num_ctas = num_sms;  // 48 persistent CTAs = 1 CTA/SM on GA104M!
    const int n_slots = 4;
    const uint32_t ring_cap = 16;

    // Allocate cudaHostAllocMapped zero-copy ring buffer
    holosphere_s116::S116MappedByteRing* h_ring = nullptr;
    holosphere_s116::S116MappedByteRing* d_ring = nullptr;
    uint8_t* h_in_bytes = nullptr;
    uint8_t* d_in_bytes = nullptr;
    uint8_t* h_out_bytes = nullptr;
    uint8_t* d_out_bytes = nullptr;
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

    // Prepare CellOp workspace & specialist tiles (scribe, weaver, prover) + KV-ring ("Nat.add_comm")
    uint4 *d_tile_scribe, *d_tile_weaver, *d_tile_prover, *d_tile_kv;
    __half *d_sc_spec, *d_sc_kv;
    CUDA_CHECK(cudaMalloc(&d_tile_scribe, 16 * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&d_tile_weaver, 16 * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&d_tile_prover, 16 * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&d_tile_kv, 256));  // 8 cols x 32 s8
    CUDA_CHECK(cudaMalloc(&d_sc_spec, 8 * sizeof(__half)));
    CUDA_CHECK(cudaMalloc(&d_sc_kv, 8 * sizeof(__half)));

    CUDA_CHECK(cudaMemcpy(d_tile_scribe, h_b_u64.data(), 16 * sizeof(uint64_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_tile_weaver, h_b_u64.data() + 16, 16 * sizeof(uint64_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_tile_prover, h_b_u64.data() + 32, 16 * sizeof(uint64_t), cudaMemcpyHostToDevice));

    const char* lean_ident = "Nat.add_comm";
    const int lean_len = 12;
    std::vector<int8_t> h_kv_s8(256, 0);
    for (int k = 0; k < lean_len; ++k) h_kv_s8[0 * 32 + k] = static_cast<int8_t>(lean_ident[k]);
    CUDA_CHECK(cudaMemcpy(d_tile_kv, h_kv_s8.data(), 256, cudaMemcpyHostToDevice));

    std::vector<__half> h_sc_spec_v(8), h_sc_kv_v(8);
    for (int i = 0; i < 8; ++i) {
        h_sc_spec_v[i] = __float2half(0.25f);
        h_sc_kv_v[i] = __float2half(1.0f);
    }
    CUDA_CHECK(cudaMemcpy(d_sc_spec, h_sc_spec_v.data(), 8 * sizeof(__half), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_sc_kv, h_sc_kv_v.data(), 8 * sizeof(__half), cudaMemcpyHostToDevice));

    holosphere_s116::S116CellWorkspace cell_ws{};
    cell_ws.n_slots = n_slots;
    cell_ws.eps = 1e-6f;
    CUDA_CHECK(cudaMalloc(&cell_ws.act_s8_slots, static_cast<size_t>(num_ctas) * n_slots * 512));
    CUDA_CHECK(cudaMalloc(&cell_ws.act_f32_slots, static_cast<size_t>(num_ctas) * n_slots * 128 * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&cell_ws.act_absmax_slots, static_cast<size_t>(num_ctas) * n_slots * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&cell_ws.raw_imma_out, static_cast<size_t>(n_slots) * 128 * sizeof(int32_t)));
    CUDA_CHECK(cudaMalloc(&cell_ws.su2_holonomy, static_cast<size_t>(num_ctas) * 32 * sizeof(float4)));
    CUDA_CHECK(cudaMalloc(&cell_ws.su2_ckpt_t0, static_cast<size_t>(num_ctas) * 32 * sizeof(float4)));
    CUDA_CHECK(cudaMalloc(&cell_ws.su2_raw_omega, static_cast<size_t>(num_ctas) * 32 * 3 * sizeof(float)));

    // Slot 2 holds one-hot identity query for verbatim KV-ring "Nat.add_comm" verification!
    std::vector<int8_t> h_cell_s8(static_cast<size_t>(num_ctas) * n_slots * 512, 0);
    for (int r = 0; r < lean_len; ++r) h_cell_s8[2 * 512 + r * 32 + r] = 1;
    for (int i = 0; i < 512; ++i) h_cell_s8[0 * 512 + i] = static_cast<int8_t>(((i * 7) % 15) - 7);
    CUDA_CHECK(cudaMemcpy(cell_ws.act_s8_slots, h_cell_s8.data(), h_cell_s8.size(), cudaMemcpyHostToDevice));
    std::vector<float> h_abs_init(static_cast<size_t>(num_ctas) * n_slots, 1.0f / 127.0f);
    CUDA_CHECK(cudaMemcpy(cell_ws.act_absmax_slots, h_abs_init.data(), h_abs_init.size() * sizeof(float), cudaMemcpyHostToDevice));
    std::vector<float4> h_u_init(static_cast<size_t>(num_ctas) * 32, make_float4(1.0f, 0.0f, 0.0f, 0.0f));
    CUDA_CHECK(cudaMemcpy(cell_ws.su2_holonomy, h_u_init.data(), h_u_init.size() * sizeof(float4), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(cell_ws.su2_ckpt_t0, h_u_init.data(), h_u_init.size() * sizeof(float4), cudaMemcpyHostToDevice));
    std::vector<float> h_cell_om(static_cast<size_t>(num_ctas) * 32 * 3);
    for (int i = 0; i < num_ctas * 32; ++i) {
        h_cell_om[i * 3 + 0] = 0.08f * ((i % 5) - 2);
        h_cell_om[i * 3 + 1] = 0.06f * ((i % 3) - 1);
        h_cell_om[i * 3 + 2] = 0.05f * ((i % 7) - 3);
    }
    CUDA_CHECK(cudaMemcpy(const_cast<float*>(cell_ws.su2_raw_omega), h_cell_om.data(), h_cell_om.size() * sizeof(float), cudaMemcpyHostToDevice));

    // 2a. Parity schedule: scribe (CKPT_SAVE) -> weaver (mutates holonomy) -> KV-ring ("Nat.add_comm" + CKPT_ROLLBACK)
    std::vector<holosphere_s116::S116CellOp> h_parity_sched = {
        {d_tile_scribe, d_sc_spec, 0, 1, 4, static_cast<uint16_t>(holosphere_s116::S116_CELL_CKPT_SAVE | holosphere_s116::S116_CELL_FAIL_CLOSED_ZERO), 0.125f, 0.875f},
        {d_tile_weaver, d_sc_spec, 1, 0, 16, static_cast<uint16_t>(holosphere_s116::S116_CELL_FAIL_CLOSED_ZERO), 0.125f, 0.875f},
        {d_tile_kv,     d_sc_kv,   2, 3, 32, static_cast<uint16_t>(holosphere_s116::S116_CELL_IS_KV_RING | holosphere_s116::S116_CELL_CKPT_ROLLBACK), 0.125f, 0.875f},
    };
    holosphere_s116::S116CellOp* d_parity_sched = nullptr;
    CUDA_CHECK(cudaMalloc(&d_parity_sched, h_parity_sched.size() * sizeof(holosphere_s116::S116CellOp)));
    CUDA_CHECK(cudaMemcpy(d_parity_sched, h_parity_sched.data(), h_parity_sched.size() * sizeof(holosphere_s116::S116CellOp), cudaMemcpyHostToDevice));

    cudaStream_t stream;
    CUDA_CHECK(cudaStreamCreate(&stream));

    reset_ring();
    CUDA_CHECK(static_cast<cudaError_t>(
        holosphere_s116_launch_uniform_cell(d_ring, d_parity_sched, 3, cell_ws, num_ctas, stream)
    ));
    // Stream 1 token through mapped ring to test verbatim KV-ring + 16 B Pi_{t_0} rollback live!
    h_in_bytes[0] = 'H';
    __atomic_store_n(&h_ring->in_head, 1u, __ATOMIC_RELEASE);
    while (__atomic_load_n(&h_ring->out_head, __ATOMIC_ACQUIRE) < 1u) {}
    __atomic_store_n(&h_ring->out_tail, 1u, __ATOMIC_RELEASE);
    __atomic_store_n(&h_ring->stop_flag, 1u, __ATOMIC_RELEASE);
    CUDA_CHECK(cudaStreamSynchronize(stream));

    std::vector<int32_t> h_kv_imma(128);
    CUDA_CHECK(cudaMemcpy(h_kv_imma.data(), cell_ws.raw_imma_out + 3 * 128, 128 * sizeof(int32_t), cudaMemcpyDeviceToHost));
    std::string gpu_kv_recovered;
    for (int r = 0; r < lean_len; ++r) {
        gpu_kv_recovered.push_back(static_cast<char>(h_kv_imma[r * 8 + 0] & 0xFF));
    }
    bool kv_ring_exact_match = (gpu_kv_recovered == lean_ident);

    std::vector<float4> h_u_after(32), h_ckpt_after(32);
    CUDA_CHECK(cudaMemcpy(h_u_after.data(), cell_ws.su2_holonomy, 32 * sizeof(float4), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_ckpt_after.data(), cell_ws.su2_ckpt_t0, 32 * sizeof(float4), cudaMemcpyDeviceToHost));
    double gpu_rollback_max_drift = 0.0;
    for (int l = 0; l < 32; ++l) {
        double dx = h_u_after[l].x - h_ckpt_after[l].x;
        double dy = h_u_after[l].y - h_ckpt_after[l].y;
        double dz = h_u_after[l].z - h_ckpt_after[l].z;
        double dw = h_u_after[l].w - h_ckpt_after[l].w;
        gpu_rollback_max_drift = std::max(gpu_rollback_max_drift, std::sqrt(dx * dx + dy * dy + dz * dz + dw * dw));
    }
    const uint32_t cell_parity_syndrome_errs = h_ring->syndrome_errors;

    // 2b. H16a Fixed Launch Envelope Showdown: 48-op decode pass x 512 steady-state tokens!
    const int ops_per_tok = 48;  // 12 layers x 4 ops (representative batch-1 token decode)
    const int n_warmup_tok = 64;
    const int n_bench_tok = 512;

    // Build 48-op uniform CellOp schedule (1-in-8 KV-ring, rotating scribe/weaver/prover)
    std::vector<holosphere_s116::S116CellOp> h_bench_sched(ops_per_tok);
    for (int p = 0; p < ops_per_tok; ++p) {
        bool is_kv = ((p % 8) == 7);
        const uint4* ptr = is_kv ? d_tile_kv : ((p % 3 == 0) ? d_tile_scribe : ((p % 3 == 1) ? d_tile_weaver : d_tile_prover));
        uint16_t fl = is_kv ? holosphere_s116::S116_CELL_IS_KV_RING : holosphere_s116::S116_CELL_FAIL_CLOSED_ZERO;
        h_bench_sched[p] = {
            ptr, is_kv ? d_sc_kv : d_sc_spec,
            static_cast<uint16_t>(p & 1), static_cast<uint16_t>((p + 1) & 1),
            32, fl, 0.125f, 0.875f
        };
    }
    holosphere_s116::S116CellOp* d_bench_sched = nullptr;
    CUDA_CHECK(cudaMalloc(&d_bench_sched, ops_per_tok * sizeof(holosphere_s116::S116CellOp)));
    CUDA_CHECK(cudaMemcpy(d_bench_sched, h_bench_sched.data(), ops_per_tok * sizeof(holosphere_s116::S116CellOp), cudaMemcpyHostToDevice));
    cell_ws.raw_imma_out = nullptr;

    // Arm 3: switch-free uniform_cell_megakernel_sm86 (56 regs, 256 thr, 48 CTAs, 0 launches/tok!)
    keep_p0_warm();
    reset_ring();
    CUDA_CHECK(static_cast<cudaError_t>(
        holosphere_s116_launch_uniform_cell(d_ring, d_bench_sched, ops_per_tok, cell_ws, num_ctas, stream)
    ));
    uint32_t seq_in = 0, seq_out = 0;
    for (int t = 0; t < n_warmup_tok; ++t) {
        h_in_bytes[seq_in & (ring_cap - 1u)] = static_cast<uint8_t>((t * 17) & 0xFF);
        __atomic_store_n(&h_ring->in_head, ++seq_in, __ATOMIC_RELEASE);
        while (__atomic_load_n(&h_ring->out_head, __ATOMIC_ACQUIRE) < seq_in) {}
        __atomic_store_n(&h_ring->out_tail, ++seq_out, __ATOMIC_RELEASE);
    }
    PowerWindow pw_cell;
    pw_cell.start(nvml);
    auto t_cell_0 = std::chrono::steady_clock::now();
    for (int t = 0; t < n_bench_tok; ++t) {
        h_in_bytes[seq_in & (ring_cap - 1u)] = static_cast<uint8_t>((t * 31 + 7) & 0xFF);
        __atomic_store_n(&h_ring->in_head, ++seq_in, __ATOMIC_RELEASE);
        while (__atomic_load_n(&h_ring->out_head, __ATOMIC_ACQUIRE) < seq_in) {}
        __atomic_store_n(&h_ring->out_tail, ++seq_out, __ATOMIC_RELEASE);
    }
    double cell_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_cell_0).count();
    double cell_j = 0.0, cell_w = 0.0, cell_mhz = 0.0;
    int cell_psamp = 0;
    pw_cell.finish(cell_sec, cell_j, cell_w, cell_mhz, cell_psamp);

    // Also measure pipelined mapped-ring streaming (depth=8 bytes in flight, 0 host launches/tok!)
    const uint32_t pipe_depth = 8u;
    auto t_pipe_0 = std::chrono::steady_clock::now();
    for (int t = 0; t < n_bench_tok; ++t) {
        while ((seq_in - __atomic_load_n(&h_ring->out_head, __ATOMIC_ACQUIRE)) >= pipe_depth) {}
        h_in_bytes[seq_in & (ring_cap - 1u)] = static_cast<uint8_t>((t * 29 + 3) & 0xFF);
        __atomic_store_n(&h_ring->in_head, ++seq_in, __ATOMIC_RELEASE);
        uint32_t cur_oh = __atomic_load_n(&h_ring->out_head, __ATOMIC_ACQUIRE);
        if (cur_oh > seq_out) {
            seq_out = cur_oh;
            __atomic_store_n(&h_ring->out_tail, seq_out, __ATOMIC_RELEASE);
        }
    }
    while (__atomic_load_n(&h_ring->out_head, __ATOMIC_ACQUIRE) < seq_in) {}
    __atomic_store_n(&h_ring->out_tail, seq_in, __ATOMIC_RELEASE);
    double cell_pipe_us_per_tok =
        std::chrono::duration<double>(std::chrono::steady_clock::now() - t_pipe_0).count() * 1e6 /
        static_cast<double>(n_bench_tok);

    __atomic_store_n(&h_ring->stop_flag, 1u, __ATOMIC_RELEASE);
    CUDA_CHECK(cudaStreamSynchronize(stream));
    const uint32_t cell_tokens_verified = h_ring->tokens_processed;
    const double cell_us_per_tok = (cell_sec * 1e6) / static_cast<double>(n_bench_tok);
    const double cell_mj_per_tok = (cell_j * 1e3) / static_cast<double>(n_bench_tok);

    // Arm 2: switch(opcode) control holosphere_persistent_vm_sm86 (80 regs, 128 thr, 48 CTAs, 0 launches/tok!)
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
    CUDA_CHECK(cudaMemcpy(vm_ws.su2_state, h_u_init.data(), 64 * sizeof(float4), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemset(const_cast<float*>(vm_ws.su2_raw_omega), 0, 64 * 3 * sizeof(float)));
    CUDA_CHECK(cudaMemset(const_cast<float2*>(vm_ws.cayley_omega), 0, 64 * sizeof(float2)));
    std::vector<uint16_t> h_a16_valid(16, host_a16_encode_11bit(0x2A5));
    CUDA_CHECK(cudaMemcpy(const_cast<uint16_t*>(vm_ws.a16_codewords), h_a16_valid.data(), 16 * sizeof(uint16_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemset(const_cast<uint32_t*>(vm_ws.int4_packed), 0, 32 * sizeof(uint32_t)));
    std::vector<float> h_qsc(16, 0.25f);
    CUDA_CHECK(cudaMemcpy(const_cast<float*>(vm_ws.quant_scales), h_qsc.data(), 16 * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemset(const_cast<float*>(vm_ws.byte_logits), 0, 256 * sizeof(float)));

    // 48-instruction VM program matching 12 layers x 4 ops + embed + sample + commit + halt
    std::vector<holosphere_s116::S116Inst> h_vm_prog;
    h_vm_prog.push_back({holosphere_s116::OP_EMBED_BYTE, 0, 0, 0});
    for (int l = 0; l < 12; ++l) {
        h_vm_prog.push_back({holosphere_s116::OP_MMA_TILE, 0, 48, 0});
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

    keep_p0_warm();
    reset_ring();
    CUDA_CHECK(static_cast<cudaError_t>(
        holosphere_s116_launch_persistent_vm(d_ring, d_vm_prog, static_cast<int32_t>(h_vm_prog.size()), vm_ws, num_ctas, stream)
    ));
    seq_in = 0;
    seq_out = 0;
    for (int t = 0; t < n_warmup_tok; ++t) {
        h_in_bytes[seq_in & (ring_cap - 1u)] = static_cast<uint8_t>((t * 17) & 0xFF);
        __atomic_store_n(&h_ring->in_head, ++seq_in, __ATOMIC_RELEASE);
        while (__atomic_load_n(&h_ring->out_head, __ATOMIC_ACQUIRE) < seq_in) {}
        __atomic_store_n(&h_ring->out_tail, ++seq_out, __ATOMIC_RELEASE);
    }
    PowerWindow pw_vm;
    pw_vm.start(nvml);
    auto t_vm_0 = std::chrono::steady_clock::now();
    for (int t = 0; t < n_bench_tok; ++t) {
        h_in_bytes[seq_in & (ring_cap - 1u)] = static_cast<uint8_t>((t * 31 + 7) & 0xFF);
        __atomic_store_n(&h_ring->in_head, ++seq_in, __ATOMIC_RELEASE);
        while (__atomic_load_n(&h_ring->out_head, __ATOMIC_ACQUIRE) < seq_in) {}
        __atomic_store_n(&h_ring->out_tail, ++seq_out, __ATOMIC_RELEASE);
    }
    double vm_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_vm_0).count();
    double vm_j = 0.0, vm_w = 0.0, vm_mhz = 0.0;
    int vm_psamp = 0;
    pw_vm.finish(vm_sec, vm_j, vm_w, vm_mhz, vm_psamp);
    __atomic_store_n(&h_ring->stop_flag, 1u, __ATOMIC_RELEASE);
    CUDA_CHECK(cudaStreamSynchronize(stream));
    const uint32_t vm_tokens_verified = h_ring->tokens_processed;
    const double vm_us_per_tok = (vm_sec * 1e6) / static_cast<double>(n_bench_tok);
    const double vm_mj_per_tok = (vm_j * 1e3) / static_cast<double>(n_bench_tok);

    // Arm 1: Per-op host-launched CUDA sequence (48 separate kernel launches/token + sync!)
    keep_p0_warm();
    auto run_per_op_token = [&]() {
        for (int l = 0; l < 12; ++l) {
            holosphere_s116_blockh4_imma_m16n8k32(d_a_s8, d_b_u64, d_d_s32, nullptr, 16, 1u, stream);
            holosphere_s116_warp_norm_quant_s8(d_nx, d_ny, d_nq_s8, d_nsc, 64, 32u, 1e-6f, stream);
            holosphere_s116_su2_cayley_step_f32(d_up, d_rw, d_ain, d_cw, d_un, d_aout, 64, 1e-6f, stream);
            holosphere_s116_mma_m16n8k16_f32_bf16(vm_ws.mma_a_tiles, vm_ws.mma_b_tiles, vm_ws.mma_c_tiles, 16, 0u, stream);
        }
        CUDA_CHECK(cudaStreamSynchronize(stream));
    };
    for (int t = 0; t < n_warmup_tok; ++t) run_per_op_token();
    PowerWindow pw_perop;
    pw_perop.start(nvml);
    auto t_perop_0 = std::chrono::steady_clock::now();
    for (int t = 0; t < n_bench_tok; ++t) run_per_op_token();
    double perop_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_perop_0).count();
    double perop_j = 0.0, perop_w = 0.0, perop_mhz = 0.0;
    int perop_psamp = 0;
    pw_perop.finish(perop_sec, perop_j, perop_w, perop_mhz, perop_psamp);
    const double perop_us_per_tok = (perop_sec * 1e6) / static_cast<double>(n_bench_tok);
    const double perop_mj_per_tok = (perop_j * 1e3) / static_cast<double>(n_bench_tok);

    // Matched 150-launch/tok baseline (standard Transformer batch-1 decode launch count)
    keep_p0_warm();
    auto run_150_launch_token = [&]() {
        for (int l = 0; l < 37; ++l) {
            holosphere_s116_blockh4_imma_m16n8k32(d_a_s8, d_b_u64, d_d_s32, nullptr, 16, 1u, stream);
            holosphere_s116_warp_norm_quant_s8(d_nx, d_ny, d_nq_s8, d_nsc, 64, 32u, 1e-6f, stream);
            holosphere_s116_su2_cayley_step_f32(d_up, d_rw, d_ain, d_cw, d_un, d_aout, 64, 1e-6f, stream);
            holosphere_s116_mma_m16n8k16_f32_bf16(vm_ws.mma_a_tiles, vm_ws.mma_b_tiles, vm_ws.mma_c_tiles, 16, 0u, stream);
        }
        holosphere_s116_warp_norm_quant_s8(d_nx, d_ny, d_nq_s8, d_nsc, 64, 32u, 1e-6f, stream);
        holosphere_s116_su2_cayley_step_f32(d_up, d_rw, d_ain, d_cw, d_un, d_aout, 64, 1e-6f, stream);
        CUDA_CHECK(cudaStreamSynchronize(stream));
    };
    for (int t = 0; t < 16; ++t) run_150_launch_token();
    auto t_150_0 = std::chrono::steady_clock::now();
    for (int t = 0; t < 128; ++t) run_150_launch_token();
    double perop150_us_per_tok =
        std::chrono::duration<double>(std::chrono::steady_clock::now() - t_150_0).count() * 1e6 / 128.0;

    // =========================================================================
    // 4. EMIT STRICT CANONICAL JSON RESULTS
    // =========================================================================
    std::ostringstream js;
    js << std::fixed << std::setprecision(6);
    js << "{\n";
    js << "  \"schema\": \"s116_phase2a_rtx3080_gpu_results_v2\",\n";
    js << "  \"gpu_name\": \"" << prop.name << "\",\n";
    js << "  \"compute_capability\": \"" << prop.major << "." << prop.minor << "\",\n";
    js << "  \"num_sms\": " << num_sms << ",\n";
    js << "  \"l2_cache_bytes\": " << prop.l2CacheSize << ",\n";
    js << "  \"sm_clock_post_warmup_mhz\": " << sm_clock_post_warmup_mhz << ",\n";
    js << "  \"coop_occupancy\": {\n";
    js << "    \"uniform_cell_blocks_per_sm\": " << cell_blk_per_sm << ",\n";
    js << "    \"switch_vm_blocks_per_sm\": " << vm_blk_per_sm << ",\n";
    js << "    \"persistent_ctas_launched\": " << num_ctas << "\n";
    js << "  },\n";
    js << "  \"h16a_live_parity\": {\n";
    js << "    \"blockh4_imma_m16n8k32_max_int32_diff\": " << imma_max_int_diff << ",\n";
    js << "    \"blockh4_imma_valid_syndrome_errors\": " << h_syn_valid << ",\n";
    js << "    \"blockh4_imma_injected_16_flips_caught\": " << h_syn_injected << ",\n";
    js << "    \"blockh4_dp4a_gemv_max_abs_err\": " << dp4a_max_err << ",\n";
    js << "    \"blockh4_dp4a_valid_syndrome_errors\": " << h_dp4a_syn << ",\n";
    js << "    \"warp_norm_s31_norm_err\": " << gpu_s31_norm_err << ",\n";
    js << "    \"warp_norm_s31_fused_absmax_max_abs_q\": " << gpu_s31_max_abs_q << ",\n";
    js << "    \"warp_norm_s3_cross_bank_bleed\": " << gpu_s3_cross_bank_bleed << ",\n";
    js << "    \"su2_zero_fallback_identity\": " << (su2_zero_fallback_identity ? "true" : "false") << ",\n";
    js << "    \"su2_max_unit_norm_drift\": " << su2_max_norm_drift << ",\n";
    js << "    \"cayley2x2_max_isometry_err\": " << cayley_max_isometry_err << ",\n";
    js << "    \"cellop_kv_ring_recovered_ident\": \"" << gpu_kv_recovered << "\",\n";
    js << "    \"cellop_kv_ring_exact_match\": " << (kv_ring_exact_match ? "true" : "false") << ",\n";
    js << "    \"cellop_16b_pi_t0_rollback_max_drift\": " << gpu_rollback_max_drift << ",\n";
    js << "    \"cellop_parity_syndrome_errors\": " << cell_parity_syndrome_errs << "\n";
    js << "  },\n";
    js << "  \"h16a_fixed_launch_envelope_showdown\": {\n";
    js << "    \"ops_per_token\": " << ops_per_tok << ",\n";
    js << "    \"bench_tokens\": " << n_bench_tok << ",\n";
    js << "    \"per_op_48_launches\": {\n";
    js << "      \"host_launches_per_tok\": " << ops_per_tok << ",\n";
    js << "      \"us_per_tok\": " << perop_us_per_tok << ",\n";
    js << "      \"mj_per_tok\": " << perop_mj_per_tok << ",\n";
    js << "      \"mean_watts\": " << perop_w << ",\n";
    js << "      \"mean_sm_clock_mhz\": " << perop_mhz << ",\n";
    js << "      \"nvml_samples\": " << perop_psamp << "\n";
    js << "    },\n";
    js << "    \"per_op_150_launches\": {\n";
    js << "      \"host_launches_per_tok\": 150,\n";
    js << "      \"us_per_tok\": " << perop150_us_per_tok << "\n";
    js << "    },\n";
    js << "    \"switch_opcode_vm_sm86\": {\n";
    js << "      \"registers\": 80,\n";
    js << "      \"threads_per_cta\": 128,\n";
    js << "      \"host_launches_per_tok\": 0,\n";
    js << "      \"tokens_verified\": " << vm_tokens_verified << ",\n";
    js << "      \"us_per_tok\": " << vm_us_per_tok << ",\n";
    js << "      \"mj_per_tok\": " << vm_mj_per_tok << ",\n";
    js << "      \"mean_watts\": " << vm_w << ",\n";
    js << "      \"mean_sm_clock_mhz\": " << vm_mhz << ",\n";
    js << "      \"nvml_samples\": " << vm_psamp << ",\n";
    js << "      \"speedup_vs_perop_48\": " << (perop_us_per_tok / vm_us_per_tok) << ",\n";
    js << "      \"speedup_vs_perop_150\": " << (perop150_us_per_tok / vm_us_per_tok) << "\n";
    js << "    },\n";
    js << "    \"uniform_cell_megakernel_sm86\": {\n";
    js << "      \"registers\": 56,\n";
    js << "      \"threads_per_cta\": 256,\n";
    js << "      \"host_launches_per_tok\": 0,\n";
    js << "      \"tokens_verified\": " << cell_tokens_verified << ",\n";
    js << "      \"us_per_tok\": " << cell_us_per_tok << ",\n";
    js << "      \"pipelined_depth8_us_per_tok\": " << cell_pipe_us_per_tok << ",\n";
    js << "      \"mj_per_tok\": " << cell_mj_per_tok << ",\n";
    js << "      \"mean_watts\": " << cell_w << ",\n";
    js << "      \"mean_sm_clock_mhz\": " << cell_mhz << ",\n";
    js << "      \"nvml_samples\": " << cell_psamp << ",\n";
    js << "      \"speedup_vs_perop_48\": " << (perop_us_per_tok / cell_us_per_tok) << ",\n";
    js << "      \"speedup_vs_perop_150\": " << (perop150_us_per_tok / cell_us_per_tok) << ",\n";
    js << "      \"pipelined_speedup_vs_perop_150\": " << (perop150_us_per_tok / cell_pipe_us_per_tok) << ",\n";
    js << "      \"speedup_vs_switch_vm\": " << (vm_us_per_tok / cell_us_per_tok) << "\n";
    js << "    }\n";
    js << "  },\n";
    js << "  \"h16b_norm_microbench_us\": {\n";
    js << "    \"hbm_bound_rows4096_d256\": {\n";
    js << "      \"global_ngpt_l2_us\": " << us_norm_global << ",\n";
    js << "      \"s3_float4_us\": " << us_norm_s3 << ",\n";
    js << "      \"s15_shfl_us\": " << us_norm_s15 << ",\n";
    js << "      \"s31_shfl_us\": " << us_norm_s31 << ",\n";
    js << "      \"s3_speedup_vs_global\": " << (us_norm_global / us_norm_s3) << "\n";
    js << "    },\n";
    js << "    \"l2_resident_rows16_d1024\": {\n";
    js << "      \"global_ngpt_l2_us\": " << us_b1_norm_global << ",\n";
    js << "      \"s3_float4_us\": " << us_b1_norm_s3 << ",\n";
    js << "      \"s31_shfl_us\": " << us_b1_norm_s31 << ",\n";
    js << "      \"s3_speedup_vs_global\": " << (us_b1_norm_global / us_b1_norm_s3) << ",\n";
    js << "      \"s31_speedup_vs_global\": " << (us_b1_norm_global / us_b1_norm_s31) << "\n";
    js << "    }\n";
    js << "  },\n";
    js << "  \"h16c_super_hbm_residency\": {\n";
    js << "    \"prereg_gddr6_triad_gb_s\": 356.600000,\n";
    js << "    \"live_gddr6_stream_triad_gb_s\": " << live_triad_gb_s << ",\n";
    js << "    \"l2_resident_core_bytes\": " << l2_bytes << ",\n";
    js << "    \"l2_resident_core_mib\": " << (static_cast<double>(l2_bytes) / (1024.0 * 1024.0)) << ",\n";
    js << "    \"l2_resident_effective_gb_s\": " << h16c_l2_resident_gb_s << ",\n";
    js << "    \"hbm_spilling_core_bytes\": " << hbm_bytes << ",\n";
    js << "    \"hbm_spilling_core_mib\": " << (static_cast<double>(hbm_bytes) / (1024.0 * 1024.0)) << ",\n";
    js << "    \"hbm_spilling_effective_gb_s\": " << h16c_hbm_spilling_gb_s << ",\n";
    js << "    \"l2_vs_hbm_ratio\": " << (h16c_l2_resident_gb_s / h16c_hbm_spilling_gb_s) << ",\n";
    js << "    \"l2_vs_live_triad_ratio\": " << (h16c_l2_resident_gb_s / live_triad_gb_s) << ",\n";
    js << "    \"beats_356p6_gddr6_triad\": " << ((h16c_l2_resident_gb_s > 356.6) ? "true" : "false") << ",\n";
    js << "    \"beats_live_stream_triad\": " << ((h16c_l2_resident_gb_s > live_triad_gb_s) ? "true" : "false") << "\n";
    js << "  }\n";
    js << "}\n";

    std::ofstream ofs(out_json_path, std::ios::out | std::ios::binary);
    if (!ofs) {
        std::fprintf(stderr, "Failed to open %s for writing\n", out_json_path.c_str());
        return 2;
    }
    ofs << js.str();
    ofs.close();
    std::printf("%s", js.str().c_str());

    // Clean up GPU allocations
    CUDA_CHECK(cudaStreamDestroy(stream));
    CUDA_CHECK(cudaFreeHost(h_ring));
    CUDA_CHECK(cudaFreeHost(h_in_bytes));
    CUDA_CHECK(cudaFreeHost(h_out_bytes));
    return 0;
}
