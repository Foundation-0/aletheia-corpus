// SPDX-License-Identifier: Apache-2.0
// Track S238: sm_86 48 KiB 3-Stage cp.async SMEM Ring GEMV for TensorFold 12-bit bf16x vs Raw BF16
// Includes fail-closed 100 Hz NVML telemetry monitor (fn_thr_, unk=0, UNCONTROLLED_LAPTOP_NOT_CLAIMED).

#include "s238_codecs.hpp"

#include <cuda_bf16.h>
#include <cuda_runtime.h>
#include <dlfcn.h>

#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <vector>

namespace {

#define CUDA_CHECK(call)                                                                 \
    do {                                                                                 \
        cudaError_t err__ = (call);                                                      \
        if (err__ != cudaSuccess) {                                                      \
            std::fprintf(stderr, "CUDA_ERR %s:%d: %s\n", __FILE__, __LINE__,             \
                         cudaGetErrorString(err__));                                     \
            std::exit(2);                                                                \
        }                                                                                \
    } while (0)

// ----------------------------------------------------------------------------
// Fail-Closed 100 Hz NVML Monitor (with fn_thr_ & unknown_bits == 0)
// Matches /opt/cuda/include/nvml.h nvmlClocksEventReasonAll (bits 0..10)
// ----------------------------------------------------------------------------
constexpr uint64_t KNOWN_THROTTLE_MASK = 0x00000000000007FFull;

struct NvmlSummary {
    bool available = false;
    bool telemetry_complete = false;
    uint32_t samples = 0;
    double elapsed_s = 0.0;
    double nvml_hz = 0.0;
    double avg_power_w = 0.0;
    double peak_power_w = 0.0;
    double energy_j = 0.0;
    double energy_wh = 0.0;
    double mean_temp_c = 0.0;
    double peak_temp_c = 0.0;
    double avg_sm_clock_mhz = 0.0;
    uint64_t throttle_mask = 0ULL;
    uint64_t unknown_bits = 0ULL;
};

class NvmlMonitor {
public:
    ~NvmlMonitor() {
        (void)stop();
        std::lock_guard<std::mutex> lk(mu_);
        if (nvml_inited_ && f_shutdown_) {
            using fn_shut_t = int (*)();
            (void)reinterpret_cast<fn_shut_t>(f_shutdown_)();
            nvml_inited_ = false;
        }
        if (lib_) {
            dlclose(lib_);
            lib_ = nullptr;
        }
    }

    bool init(uint32_t dev_idx = 0u) {
        std::lock_guard<std::mutex> lk(mu_);
        if (inited_) return available_;
        inited_ = true;
        lib_ = dlopen("libnvidia-ml.so.1", RTLD_LAZY);
        if (!lib_) return false;
        using fn_init_t = int (*)();
        using fn_cnt_t = int (*)(uint32_t*);
        using fn_hnd_t = int (*)(uint32_t, void**);
        auto f_init = reinterpret_cast<fn_init_t>(dlsym(lib_, "nvmlInit_v2"));
        auto f_cnt = reinterpret_cast<fn_cnt_t>(dlsym(lib_, "nvmlDeviceGetCount_v2"));
        auto f_hnd = reinterpret_cast<fn_hnd_t>(dlsym(lib_, "nvmlDeviceGetHandleByIndex_v2"));
        f_shutdown_ = dlsym(lib_, "nvmlShutdown");
        f_pwr_ = dlsym(lib_, "nvmlDeviceGetPowerUsage");
        f_tmp_ = dlsym(lib_, "nvmlDeviceGetTemperature");
        f_clk_ = dlsym(lib_, "nvmlDeviceGetClockInfo");
        f_thr_ = dlsym(lib_, "nvmlDeviceGetCurrentClocksThrottleReasons");
        if (!f_init || !f_hnd || !f_pwr_ || !f_tmp_ || !f_clk_ || !f_thr_) return false;
        if (f_init() != 0) return false;
        nvml_inited_ = true;
        uint32_t cnt = 1u;
        if (f_cnt && f_cnt(&cnt) == 0 && dev_idx >= cnt) return false;
        if (f_hnd(dev_idx, &dev_) != 0 || !dev_) return false;
        available_ = true;
        return true;
    }

    void start() {
        (void)stop();
        std::lock_guard<std::mutex> lk(mu_);
        samples_.clear();
        samples_.reserve(2048);
        throttle_mask_or_ = 0ULL;
        thr_ok_cnt_ = 0u;
        thr_fail_cnt_ = 0u;
        getter_fail_cnt_ = 0u;
        running_.store(true, std::memory_order_release);
        t_start_ = std::chrono::steady_clock::now();
        const bool avail = available_;
        void* const dev = dev_;
        const auto t0 = t_start_;
        using fn_pwr_t = int (*)(void*, uint32_t*);
        using fn_tmp_t = int (*)(void*, uint32_t, uint32_t*);
        using fn_clk_t = int (*)(void*, uint32_t, uint32_t*);
        using fn_thr_t = int (*)(void*, unsigned long long*);
        auto fp = reinterpret_cast<fn_pwr_t>(f_pwr_);
        auto ft = reinterpret_cast<fn_tmp_t>(f_tmp_);
        auto fc = reinterpret_cast<fn_clk_t>(f_clk_);
        auto fr = reinterpret_cast<fn_thr_t>(f_thr_);
        thr_ = std::thread([this, avail, dev, t0, fp, ft, fc, fr]() {
            while (running_.load(std::memory_order_acquire)) {
                uint32_t mw = 0u, tc = 0u, mhz = 0u;
                unsigned long long thr_bits = 0ULL;
                if (avail && fp && fp(dev, &mw) == 0) {
                    const bool tmp_ok = (ft && ft(dev, 0u, &tc) == 0);
                    const bool clk_ok = (fc && fc(dev, 1u, &mhz) == 0);  // NVML_CLOCK_SM = 1
                    const bool thr_ok = (fr && fr(dev, &thr_bits) == 0);
                    const double t_s = std::chrono::duration<double>(
                        std::chrono::steady_clock::now() - t0).count();
                    std::lock_guard<std::mutex> wlk(mu_);
                    if (thr_ok) {
                        throttle_mask_or_ |= static_cast<uint64_t>(thr_bits);
                        ++thr_ok_cnt_;
                    } else {
                        ++thr_fail_cnt_;
                    }
                    if (!tmp_ok || !clk_ok) ++getter_fail_cnt_;
                    samples_.push_back({t_s, double(mw) * 1.0e-3, double(tc), double(mhz)});
                } else if (avail) {
                    std::lock_guard<std::mutex> wlk(mu_);
                    ++getter_fail_cnt_;
                }
                std::this_thread::sleep_for(std::chrono::milliseconds(10));
            }
        });
    }

    NvmlSummary stop() {
        running_.store(false, std::memory_order_release);
        if (thr_.joinable()) thr_.join();
        std::lock_guard<std::mutex> lk(mu_);
        const double wall_s = std::max(1.0e-6, std::chrono::duration<double>(
            std::chrono::steady_clock::now() - t_start_).count());
        NvmlSummary s{};
        s.available = available_;
        s.samples = static_cast<uint32_t>(samples_.size());
        s.elapsed_s = wall_s;
        s.nvml_hz = double(samples_.size()) / wall_s;
        s.throttle_mask = throttle_mask_or_;
        s.unknown_bits = throttle_mask_or_ & ~KNOWN_THROTTLE_MASK;
        if (samples_.empty()) return s;
        double sum_w = 0.0, pk_w = 0.0, sum_c = 0.0, pk_c = 0.0, sum_clk = 0.0, ej = 0.0;
        for (size_t i = 0; i < samples_.size(); ++i) {
            const auto& x = samples_[i];
            sum_w += x.w;
            if (x.w > pk_w) pk_w = x.w;
            sum_c += x.c;
            if (x.c > pk_c) pk_c = x.c;
            sum_clk += x.mhz;
            if (i > 0) ej += 0.5 * (x.w + samples_[i - 1].w) * (x.t - samples_[i - 1].t);
        }
        const double avg_w = sum_w / double(samples_.size());
        if (samples_.size() < 2) ej = avg_w * wall_s;
        else ej += samples_.front().w * samples_.front().t +
                   samples_.back().w * std::max(0.0, wall_s - samples_.back().t);
        s.avg_power_w = avg_w;
        s.peak_power_w = pk_w;
        s.energy_j = ej;
        s.energy_wh = ej / 3600.0;
        s.mean_temp_c = sum_c / double(samples_.size());
        s.peak_temp_c = pk_c;
        s.avg_sm_clock_mhz = sum_clk / double(samples_.size());
        s.telemetry_complete = available_ && (f_thr_ != nullptr) && (thr_ok_cnt_ >= 10u) &&
                               (thr_fail_cnt_ == 0u) && (getter_fail_cnt_ == 0u) &&
                               (samples_.size() >= 10u) && (ej > 0.0) &&
                               (avg_w >= 1.0 && avg_w <= 600.0) &&
                               (s.mean_temp_c > 0.0 && s.mean_temp_c <= s.peak_temp_c && s.peak_temp_c <= 115.0) &&
                               (s.nvml_hz >= 50.0 && s.nvml_hz <= 500.0) &&
                               (wall_s > 0.0 && wall_s <= 86400.0) &&
                               (s.unknown_bits == 0ULL);
        return s;
    }

private:
    struct Sample { double t; double w; double c; double mhz; };
    std::mutex mu_;
    bool inited_ = false;
    bool nvml_inited_ = false;
    bool available_ = false;
    void* lib_ = nullptr;
    void* dev_ = nullptr;
    void* f_shutdown_ = nullptr;
    void* f_pwr_ = nullptr;
    void* f_tmp_ = nullptr;
    void* f_clk_ = nullptr;
    void* f_thr_ = nullptr;
    uint64_t throttle_mask_or_ = 0ULL;
    uint32_t thr_ok_cnt_ = 0u;
    uint32_t thr_fail_cnt_ = 0u;
    uint32_t getter_fail_cnt_ = 0u;
    std::atomic<bool> running_{false};
    std::thread thr_;
    std::chrono::steady_clock::time_point t_start_{};
    std::vector<Sample> samples_;
};

// ----------------------------------------------------------------------------
// sm_86 cp.async Helpers & 48 KiB 3-Stage SMEM Ring Kernels
// ----------------------------------------------------------------------------
__device__ __forceinline__ void cp_async_16(void* smem_ptr, const void* gmem_ptr) {
    const unsigned smem_addr = static_cast<unsigned>(__cvta_generic_to_shared(smem_ptr));
    asm volatile("cp.async.ca.shared.global [%0], [%1], 16;\n" :: "r"(smem_addr), "l"(gmem_ptr));
}

__device__ __forceinline__ void cp_async_commit() {
    asm volatile("cp.async.commit_group;\n" ::: "memory");
}

template <int N>
__device__ __forceinline__ void cp_async_wait() {
    asm volatile("cp.async.wait_group %0;\n" :: "n"(N) : "memory");
}

__device__ __forceinline__ float bf16_bits_to_f32(uint16_t u) {
    uint32_t bits = static_cast<uint32_t>(u) << 16;
    return __uint_as_float(bits);
}

// 48 KiB 3-stage SMEM ring:
//   3 stages * 16384 B = 49152 B (48 KiB)
//   Each stage holds:
//     - x_stage: 256 uint16_t BF16 activations (512 B)
//     - w_stage: 24 tiles (3 tile-rows x 8 tile-cols) * 512 B/tile-slot (12288 B)
//   Total active per stage: 12800 B, padded to 16384 B stride -> exact 49152 B ring.
constexpr int RING_STAGES = 3;
constexpr int STAGE_STRIDE_B = 16384;
constexpr int TILE_ROWS_PER_CTA = 3;   // 24 output rows per CTA
constexpr int TILE_COLS_PER_STAGE = 8; // 256 K-elements per stage
constexpr int TILES_PER_STAGE = TILE_ROWS_PER_CTA * TILE_COLS_PER_STAGE; // 24
constexpr int BLOCK_THREADS = 256;

__global__
void bf16x_ring_gemv_sm86(
    const uint16_t* __restrict__ tile_meta,
    const uint32_t* __restrict__ tile_offsets,
    const uint8_t* __restrict__ payload,
    const uint16_t* __restrict__ x_bf16,
    float* __restrict__ y_out,
    uint32_t M,
    uint32_t K)
{
    extern __shared__ __align__(16) uint8_t smem_ring[];
    if ((M & 7u) != 0u || (K & 255u) != 0u || M == 0u || K == 0u) return;
    const uint32_t tid = threadIdx.x;
    const uint32_t tr_base = blockIdx.x * TILE_ROWS_PER_CTA;
    const uint32_t tiles_r = M / 8u;
    const uint32_t tiles_c = K / 32u;
    const uint32_t num_stages = K / 256u;

    auto issue_stage = [&](uint32_t s_idx) {
        uint8_t* stage_ptr = smem_ring + (s_idx % RING_STAGES) * STAGE_STRIDE_B;
        uint8_t* x_smem = stage_ptr;
        uint8_t* w_smem = stage_ptr + 512;
        const uint32_t tc_base = s_idx * TILE_COLS_PER_STAGE;

        // Load 512 B of x (32 x 16B chunks)
        if (tid < 32u) {
            cp_async_16(x_smem + tid * 16u,
                        reinterpret_cast<const uint8_t*>(x_bf16 + tc_base * 32u) + tid * 16u);
        }
        // Load 24 tiles; each tile is 384 B (24 x 16B) or 512 B (32 x 16B)
        // Map 256 threads: 8 warps, 3 tiles per warp -> 32 lanes load 16B chunks!
        const uint32_t warp_id = tid >> 5;
        const uint32_t lane_id = tid & 31u;
        for (uint32_t step = 0; step < 3u; ++step) {
            const uint32_t local_tile = warp_id + step * 8u;
            if (local_tile < TILES_PER_STAGE) {
                const uint32_t lr_tile = local_tile / TILE_COLS_PER_STAGE;
                const uint32_t lc_tile = local_tile % TILE_COLS_PER_STAGE;
                const uint32_t tr = tr_base + lr_tile;
                const uint32_t tc = tc_base + lc_tile;
                if (tr < tiles_r && tc < tiles_c) {
                    const uint32_t t_idx = tr * tiles_c + tc;
                    const uint16_t meta = tile_meta[t_idx];
                    const uint32_t off = tile_offsets[t_idx];
                    const uint16_t flag = meta >> 8;
                    const bool is_raw = (flag == 1u);
                    const uint32_t n_chunks = is_raw ? 32u : 24u;
                    if (lane_id < n_chunks) {
                        cp_async_16(w_smem + local_tile * 512u + lane_id * 16u,
                                    payload + off + lane_id * 16u);
                    }
                }
            }
        }
        cp_async_commit();
    };

    // Prime 2 stages
    const uint32_t prime = (num_stages < 2u) ? num_stages : 2u;
    for (uint32_t s = 0; s < prime; ++s) issue_stage(s);

    // Each thread accumulates one (row_in_block, k_group) partial sum;
    // 24 rows * 8 warps? Better: 24 threads per warp? No: 24 rows, 256 threads ->
    // Each thread computes 1 of 24 rows? Let's have 32 threads per row? 24 * 10 = 240.
    // Even cleaner: 8 warps = 256 threads. Each warp handles 3 rows? No, 24 rows,
    // let tid % 24? Wait: tid = 0..239 -> row = tid / 10 (0..23), lane = tid % 10?
    // Even faster & cleaner: 24 rows, 8 warps: warp w (0..7) handles 3 rows,
    // or each of the 24 rows is assigned to a group of 8 threads (192 threads active),
    // reducing across 8 threads via warp shuffle!
    // Let's check: 24 rows * 8 threads/row = 192 threads (6 warps of 32 threads: 4 rows/warp, 8 lanes/row!).
    // Each thread in the 8-thread group processes 1 of the 8 tile-cols (32 elements per stage)!
    const uint32_t active_row = tid >> 3;  // 0..23 for tid < 192
    const uint32_t col_grp = tid & 7u;     // 0..7 (matches lc_tile!)
    float acc = 0.0f;

    for (uint32_t s = 0; s < num_stages; ++s) {
        if (s + 2u < num_stages) issue_stage(s + 2u);
        if (s + 2u < num_stages) cp_async_wait<2>();
        else if (s + 1u < num_stages) cp_async_wait<1>();
        else cp_async_wait<0>();
        __syncthreads();

        if (tid < 192u) {
            const uint32_t tr = tr_base + (active_row >> 3);
            const uint32_t lr = active_row & 7u;
            const uint32_t tc = s * TILE_COLS_PER_STAGE + col_grp;
            if (tr < tiles_r && tc < tiles_c) {
                const uint8_t* stage_ptr = smem_ring + (s % RING_STAGES) * STAGE_STRIDE_B;
                const uint16_t* x_smem = reinterpret_cast<const uint16_t*>(stage_ptr);
                const uint8_t* w_smem = stage_ptr + 512;
                const uint32_t local_tile = (active_row >> 3) * TILE_COLS_PER_STAGE + col_grp;
                const uint8_t* tile_ptr = w_smem + local_tile * 512u;
                const uint32_t t_idx = tr * tiles_c + tc;
                const uint16_t meta = tile_meta[t_idx];
                const uint16_t flag = meta >> 8;
                const uint32_t x_off = col_grp * 32u;
                if (flag > 1u) {
                    acc = __uint_as_float(0x7FC00000u);
                } else if (flag == 1u) {
                    const uint16_t* raw_w = reinterpret_cast<const uint16_t*>(tile_ptr) + lr * 32u;
                    #pragma unroll
                    for (uint32_t k = 0; k < 32u; ++k) {
                        acc += bf16_bits_to_f32(raw_w[k]) * bf16_bits_to_f32(x_smem[x_off + k]);
                    }
                } else {
                    const uint32_t base_exp = static_cast<uint32_t>(meta & 0xFFu);
                    const uint8_t* sm_row = tile_ptr + lr * 32u;
                    const uint8_t* ex_row = tile_ptr + 256u + lr * 16u;
                    #pragma unroll 1
                    for (uint32_t j = 0; j < 16u; ++j) {
                        const uint8_t nib = ex_row[j];
                        const uint8_t sm0 = sm_row[2u * j];
                        const uint8_t sm1 = sm_row[2u * j + 1u];
                        const uint32_t e0 = base_exp + static_cast<uint32_t>(nib & 0xFu);
                        const uint32_t e1 = base_exp + static_cast<uint32_t>(nib >> 4);
                        const uint16_t w0 = static_cast<uint16_t>(((sm0 & 0x80u) << 8) | (e0 << 7) | (sm0 & 0x7Fu));
                        const uint16_t w1 = static_cast<uint16_t>(((sm1 & 0x80u) << 8) | (e1 << 7) | (sm1 & 0x7Fu));
                        acc += bf16_bits_to_f32(w0) * bf16_bits_to_f32(x_smem[x_off + 2u * j]);
                        acc += bf16_bits_to_f32(w1) * bf16_bits_to_f32(x_smem[x_off + 2u * j + 1u]);
                    }
                }
            }
        }
        __syncthreads();
    }

    // Reduce across 8-lane groups via warp shuffle
    if (tid < 192u) {
        acc += __shfl_down_sync(0xFFFFFFFFu, acc, 4);
        acc += __shfl_down_sync(0xFFFFFFFFu, acc, 2);
        acc += __shfl_down_sync(0xFFFFFFFFu, acc, 1);
        if (col_grp == 0u) {
            const uint32_t row = tr_base * 8u + active_row;
            if (row < M) y_out[row] = acc;
        }
    }
}

__global__ __launch_bounds__(BLOCK_THREADS, 2)
void raw_bf16_ring_gemv_sm86(
    const uint16_t* __restrict__ w_raw,
    const uint16_t* __restrict__ x_bf16,
    float* __restrict__ y_out,
    uint32_t M,
    uint32_t K)
{
    extern __shared__ __align__(16) uint8_t smem_ring[];
    if ((M & 7u) != 0u || (K & 255u) != 0u || M == 0u || K == 0u) return;
    const uint32_t tid = threadIdx.x;
    const uint32_t row_base = blockIdx.x * 24u;
    const uint32_t num_stages = K / 256u;

    auto issue_stage = [&](uint32_t s_idx) {
        uint8_t* stage_ptr = smem_ring + (s_idx % RING_STAGES) * STAGE_STRIDE_B;
        uint8_t* x_smem = stage_ptr;
        uint8_t* w_smem = stage_ptr + 512;
        const uint32_t k_base = s_idx * 256u;
        if (tid < 32u) {
            cp_async_16(x_smem + tid * 16u,
                        reinterpret_cast<const uint8_t*>(x_bf16 + k_base) + tid * 16u);
        }
        // 24 rows * 512 B/row = 12288 B = 768 x 16B chunks -> 3 chunks/thread
        for (uint32_t c = 0; c < 3u; ++c) {
            const uint32_t chunk = tid + c * 256u;
            const uint32_t r = chunk >> 5;       // / 32 (0..23)
            const uint32_t off = (chunk & 31u) * 16u;
            if (row_base + r < M) {
                cp_async_16(w_smem + r * 512u + off,
                            reinterpret_cast<const uint8_t*>(w_raw + static_cast<size_t>(row_base + r) * K + k_base) + off);
            }
        }
        cp_async_commit();
    };

    const uint32_t prime = (num_stages < 2u) ? num_stages : 2u;
    for (uint32_t s = 0; s < prime; ++s) issue_stage(s);

    const uint32_t active_row = tid >> 3;
    const uint32_t col_grp = tid & 7u;
    float acc = 0.0f;

    for (uint32_t s = 0; s < num_stages; ++s) {
        if (s + 2u < num_stages) issue_stage(s + 2u);
        if (s + 2u < num_stages) cp_async_wait<2>();
        else if (s + 1u < num_stages) cp_async_wait<1>();
        else cp_async_wait<0>();
        __syncthreads();

        if (tid < 192u && (row_base + active_row < M)) {
            const uint8_t* stage_ptr = smem_ring + (s % RING_STAGES) * STAGE_STRIDE_B;
            const uint16_t* x_smem = reinterpret_cast<const uint16_t*>(stage_ptr);
            const uint16_t* w_row = reinterpret_cast<const uint16_t*>(stage_ptr + 512 + active_row * 512u);
            const uint32_t x_off = col_grp * 32u;
            #pragma unroll
            for (uint32_t k = 0; k < 32u; ++k) {
                acc += bf16_bits_to_f32(w_row[x_off + k]) * bf16_bits_to_f32(x_smem[x_off + k]);
            }
        }
        __syncthreads();
    }

    if (tid < 192u) {
        acc += __shfl_down_sync(0xFFFFFFFFu, acc, 4);
        acc += __shfl_down_sync(0xFFFFFFFFu, acc, 2);
        acc += __shfl_down_sync(0xFFFFFFFFu, acc, 1);
        if (col_grp == 0u && (row_base + active_row < M)) {
            y_out[row_base + active_row] = acc;
        }
    }
}

struct BenchArmResult {
    uint32_t M = 0;
    uint32_t K = 0;
    double raw_ms = 0.0;
    double bf16x_ms = 0.0;
    double raw_gbps = 0.0;
    double bf16x_eff_gbps = 0.0;
    double speedup = 0.0;
    double max_abs_diff = 0.0;
    double bf16x_ratio = 0.0;
    uint32_t raw_tiles = 0;
    uint32_t total_tiles = 0;
    NvmlSummary nvml_raw;
    NvmlSummary nvml_bf16x;
};

BenchArmResult run_gemv_bench_arm(uint32_t M, uint32_t K, int warmup, int iters, NvmlMonitor& nvml) {
    if (M == 0u || K == 0u || (M % 8u) != 0u || (K % 256u) != 0u) {
        std::fprintf(stderr, "Invalid GEMV shape (%u x %u): requires M>0, K>0, M%%8==0, K%%256==0\n", M, K);
        std::exit(2);
    }
    std::mt19937 rng(23886u + M);
    std::vector<uint16_t> h_w(static_cast<size_t>(M) * K);
    std::vector<uint16_t> h_x(K);
    for (size_t i = 0; i < h_w.size(); ++i) {
        uint16_t s = static_cast<uint16_t>(rng() & 1u);
        uint16_t e = static_cast<uint16_t>(120u + (rng() % 9u));
        uint16_t m = static_cast<uint16_t>(rng() & 0x7Fu);
        h_w[i] = static_cast<uint16_t>((s << 15) | (e << 7) | m);
    }
    for (uint32_t i = 0; i < K; ++i) {
        uint16_t s = static_cast<uint16_t>(rng() & 1u);
        uint16_t e = static_cast<uint16_t>(124u + (rng() % 5u));
        uint16_t m = static_cast<uint16_t>(rng() & 0x7Fu);
        h_x[i] = static_cast<uint16_t>((s << 15) | (e << 7) | m);
    }

    s238::Bf16xPacked packed;
    if (!s238::bf16x_pack(h_w.data(), M, K, packed)) {
        std::fprintf(stderr, "bf16x_pack failed\n");
        std::exit(2);
    }

    uint16_t *d_w_raw = nullptr, *d_x = nullptr, *d_meta = nullptr;
    uint32_t* d_off = nullptr;
    uint8_t* d_pay = nullptr;
    float *d_y_raw = nullptr, *d_y_bx = nullptr;

    CUDA_CHECK(cudaMalloc(&d_w_raw, h_w.size() * sizeof(uint16_t)));
    CUDA_CHECK(cudaMalloc(&d_x, h_x.size() * sizeof(uint16_t)));
    CUDA_CHECK(cudaMalloc(&d_meta, packed.tile_meta.size() * sizeof(uint16_t)));
    CUDA_CHECK(cudaMalloc(&d_off, packed.tile_offsets.size() * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_pay, packed.payload.size()));
    CUDA_CHECK(cudaMalloc(&d_y_raw, M * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_y_bx, M * sizeof(float)));

    CUDA_CHECK(cudaMemcpy(d_w_raw, h_w.data(), h_w.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_x, h_x.data(), h_x.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_meta, packed.tile_meta.data(), packed.tile_meta.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_off, packed.tile_offsets.data(), packed.tile_offsets.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_pay, packed.payload.data(), packed.payload.size(), cudaMemcpyHostToDevice));

    const uint32_t smem_bytes = RING_STAGES * STAGE_STRIDE_B; // 49152 B = 48 KiB
    CUDA_CHECK(cudaFuncSetAttribute(bf16x_ring_gemv_sm86, cudaFuncAttributeMaxDynamicSharedMemorySize, smem_bytes));
    CUDA_CHECK(cudaFuncSetAttribute(raw_bf16_ring_gemv_sm86, cudaFuncAttributeMaxDynamicSharedMemorySize, smem_bytes));

    const uint32_t grid = (M + 23u) / 24u;

    // Parity check first
    raw_bf16_ring_gemv_sm86<<<grid, BLOCK_THREADS, smem_bytes>>>(d_w_raw, d_x, d_y_raw, M, K);
    bf16x_ring_gemv_sm86<<<grid, BLOCK_THREADS, smem_bytes>>>(d_meta, d_off, d_pay, d_x, d_y_bx, M, K);
    CUDA_CHECK(cudaDeviceSynchronize());

    std::vector<float> h_y_raw(M), h_y_bx(M);
    CUDA_CHECK(cudaMemcpy(h_y_raw.data(), d_y_raw, M * sizeof(float), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_y_bx.data(), d_y_bx, M * sizeof(float), cudaMemcpyDeviceToHost));
    double max_diff = 0.0;
    for (uint32_t i = 0; i < M; ++i) {
        double d = std::fabs(double(h_y_raw[i]) - double(h_y_bx[i]));
        if (d > max_diff) max_diff = d;
    }

    cudaEvent_t ev0, ev1;
    CUDA_CHECK(cudaEventCreate(&ev0));
    CUDA_CHECK(cudaEventCreate(&ev1));

    // Timed Raw BF16
    for (int i = 0; i < warmup; ++i) {
        raw_bf16_ring_gemv_sm86<<<grid, BLOCK_THREADS, smem_bytes>>>(d_w_raw, d_x, d_y_raw, M, K);
    }
    CUDA_CHECK(cudaDeviceSynchronize());
    nvml.start();
    CUDA_CHECK(cudaEventRecord(ev0));
    for (int i = 0; i < iters; ++i) {
        raw_bf16_ring_gemv_sm86<<<grid, BLOCK_THREADS, smem_bytes>>>(d_w_raw, d_x, d_y_raw, M, K);
    }
    CUDA_CHECK(cudaEventRecord(ev1));
    CUDA_CHECK(cudaEventSynchronize(ev1));
    NvmlSummary nv_raw = nvml.stop();
    float raw_total_ms = 0.0f;
    CUDA_CHECK(cudaEventElapsedTime(&raw_total_ms, ev0, ev1));

    // Timed bf16x
    for (int i = 0; i < warmup; ++i) {
        bf16x_ring_gemv_sm86<<<grid, BLOCK_THREADS, smem_bytes>>>(d_meta, d_off, d_pay, d_x, d_y_bx, M, K);
    }
    CUDA_CHECK(cudaDeviceSynchronize());
    nvml.start();
    CUDA_CHECK(cudaEventRecord(ev0));
    for (int i = 0; i < iters; ++i) {
        bf16x_ring_gemv_sm86<<<grid, BLOCK_THREADS, smem_bytes>>>(d_meta, d_off, d_pay, d_x, d_y_bx, M, K);
    }
    CUDA_CHECK(cudaEventRecord(ev1));
    CUDA_CHECK(cudaEventSynchronize(ev1));
    NvmlSummary nv_bx = nvml.stop();
    float bx_total_ms = 0.0f;
    CUDA_CHECK(cudaEventElapsedTime(&bx_total_ms, ev0, ev1));

    CUDA_CHECK(cudaEventDestroy(ev0));
    CUDA_CHECK(cudaEventDestroy(ev1));
    CUDA_CHECK(cudaFree(d_w_raw));
    CUDA_CHECK(cudaFree(d_x));
    CUDA_CHECK(cudaFree(d_meta));
    CUDA_CHECK(cudaFree(d_off));
    CUDA_CHECK(cudaFree(d_pay));
    CUDA_CHECK(cudaFree(d_y_raw));
    CUDA_CHECK(cudaFree(d_y_bx));

    BenchArmResult r;
    r.M = M;
    r.K = K;
    r.raw_ms = double(raw_total_ms) / double(iters);
    r.bf16x_ms = double(bx_total_ms) / double(iters);
    const double raw_bytes = double(M) * double(K) * 2.0;
    r.raw_gbps = (raw_bytes / 1.0e9) / (r.raw_ms / 1.0e3);
    r.bf16x_eff_gbps = (raw_bytes / 1.0e9) / (r.bf16x_ms / 1.0e3);
    r.speedup = r.raw_ms / r.bf16x_ms;
    r.max_abs_diff = max_diff;
    r.bf16x_ratio = raw_bytes / double(packed.total_bytes());
    r.raw_tiles = packed.raw_tile_count;
    r.total_tiles = packed.num_tiles;
    r.nvml_raw = nv_raw;
    r.nvml_bf16x = nv_bx;
    return r;
}

bool verify_is_raw_device_parity(uint32_t& out_raw_tiles) {
    constexpr uint32_t M = 24u;
    constexpr uint32_t K = 256u;
    std::mt19937 rng(23899u);
    std::vector<uint16_t> h_w(M * K);
    std::vector<uint16_t> h_x(K);
    for (size_t i = 0; i < h_w.size(); ++i) {
        uint16_t s = static_cast<uint16_t>(rng() & 1u);
        // Wide exponent span [105..145] forces is_raw escape tiles on device
        uint16_t e = static_cast<uint16_t>(105u + (rng() % 41u));
        uint16_t m = static_cast<uint16_t>(rng() & 0x7Fu);
        h_w[i] = static_cast<uint16_t>((s << 15) | (e << 7) | m);
    }
    for (uint32_t i = 0; i < K; ++i) {
        uint16_t s = static_cast<uint16_t>(rng() & 1u);
        uint16_t e = static_cast<uint16_t>(124u + (rng() % 5u));
        uint16_t m = static_cast<uint16_t>(rng() & 0x7Fu);
        h_x[i] = static_cast<uint16_t>((s << 15) | (e << 7) | m);
    }
    s238::Bf16xPacked packed;
    if (!s238::bf16x_pack(h_w.data(), M, K, packed) || packed.raw_tile_count == 0u) return false;
    out_raw_tiles = packed.raw_tile_count;

    uint16_t *d_w_raw = nullptr, *d_x = nullptr, *d_meta = nullptr;
    uint32_t* d_off = nullptr;
    uint8_t* d_pay = nullptr;
    float *d_y_raw = nullptr, *d_y_bx = nullptr;
    CUDA_CHECK(cudaMalloc(&d_w_raw, h_w.size() * sizeof(uint16_t)));
    CUDA_CHECK(cudaMalloc(&d_x, h_x.size() * sizeof(uint16_t)));
    CUDA_CHECK(cudaMalloc(&d_meta, packed.tile_meta.size() * sizeof(uint16_t)));
    CUDA_CHECK(cudaMalloc(&d_off, packed.tile_offsets.size() * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_pay, packed.payload.size()));
    CUDA_CHECK(cudaMalloc(&d_y_raw, M * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_y_bx, M * sizeof(float)));

    CUDA_CHECK(cudaMemcpy(d_w_raw, h_w.data(), h_w.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_x, h_x.data(), h_x.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_meta, packed.tile_meta.data(), packed.tile_meta.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_off, packed.tile_offsets.data(), packed.tile_offsets.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_pay, packed.payload.data(), packed.payload.size(), cudaMemcpyHostToDevice));

    const uint32_t smem_bytes = RING_STAGES * STAGE_STRIDE_B;
    CUDA_CHECK(cudaFuncSetAttribute(bf16x_ring_gemv_sm86, cudaFuncAttributeMaxDynamicSharedMemorySize, smem_bytes));
    CUDA_CHECK(cudaFuncSetAttribute(raw_bf16_ring_gemv_sm86, cudaFuncAttributeMaxDynamicSharedMemorySize, smem_bytes));

    raw_bf16_ring_gemv_sm86<<<1u, BLOCK_THREADS, smem_bytes>>>(d_w_raw, d_x, d_y_raw, M, K);
    bf16x_ring_gemv_sm86<<<1u, BLOCK_THREADS, smem_bytes>>>(d_meta, d_off, d_pay, d_x, d_y_bx, M, K);
    CUDA_CHECK(cudaDeviceSynchronize());

    std::vector<float> h_y_raw(M), h_y_bx(M);
    CUDA_CHECK(cudaMemcpy(h_y_raw.data(), d_y_raw, M * sizeof(float), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_y_bx.data(), d_y_bx, M * sizeof(float), cudaMemcpyDeviceToHost));
    double max_diff = 0.0;
    for (uint32_t i = 0; i < M; ++i) {
        double d = std::fabs(double(h_y_raw[i]) - double(h_y_bx[i]));
        if (d > max_diff) max_diff = d;
    }
    CUDA_CHECK(cudaFree(d_w_raw));
    CUDA_CHECK(cudaFree(d_x));
    CUDA_CHECK(cudaFree(d_meta));
    CUDA_CHECK(cudaFree(d_off));
    CUDA_CHECK(cudaFree(d_pay));
    CUDA_CHECK(cudaFree(d_y_raw));
    CUDA_CHECK(cudaFree(d_y_bx));
    return max_diff == 0.0;
}

}  // namespace

int main(int argc, char** argv) {
    const char* out_json = (argc > 1) ? argv[1] : "/tmp/s238_build/s238_gpu_bench.json";
    CUDA_CHECK(cudaSetDevice(0));
    cudaDeviceProp prop{};
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));

    NvmlMonitor nvml;
    if (!nvml.init(0u)) {
        std::fprintf(stderr, "NVML init failed (fail-closed)\n");
        return 3;
    }

    uint32_t raw_escape_tiles = 0u;
    if (!verify_is_raw_device_parity(raw_escape_tiles)) {
        std::fprintf(stderr, "Device is_raw escape parity check failed\n");
        return 5;
    }

    // Two flagship-scale GEMV shapes (iters tuned so each arm runs ~1.2-1.5s for >=100 NVML samples)
    BenchArmResult a1 = run_gemv_bench_arm(16384u, 4096u, 32, 3500, nvml);
    BenchArmResult a2 = run_gemv_bench_arm(32768u, 2304u, 32, 3000, nvml);

    FILE* fp = std::fopen(out_json, "w");
    if (!fp) {
        std::fprintf(stderr, "Failed to open %s\n", out_json);
        return 4;
    }
    auto print_nv = [&](const NvmlSummary& n) {
        std::fprintf(fp,
            "{\"available\":%s,\"telemetry_complete\":%s,\"samples\":%u,\"elapsed_s\":%.6f,"
            "\"nvml_hz\":%.3f,\"avg_power_w\":%.3f,\"peak_power_w\":%.3f,\"energy_j\":%.6f,"
            "\"energy_wh\":%.8f,\"mean_temp_c\":%.3f,\"peak_temp_c\":%.3f,"
            "\"avg_sm_clock_mhz\":%.3f,\"throttle_mask\":%llu,\"unknown_bits\":%llu}",
            n.available ? "true" : "false",
            n.telemetry_complete ? "true" : "false",
            n.samples, n.elapsed_s, n.nvml_hz, n.avg_power_w, n.peak_power_w,
            n.energy_j, n.energy_wh, n.mean_temp_c, n.peak_temp_c, n.avg_sm_clock_mhz,
            static_cast<unsigned long long>(n.throttle_mask),
            static_cast<unsigned long long>(n.unknown_bits));
    };
    auto print_arm = [&](const BenchArmResult& a) {
        std::fprintf(fp,
            "{\"M\":%u,\"K\":%u,\"raw_ms\":%.6f,\"bf16x_ms\":%.6f,"
            "\"raw_gbps\":%.3f,\"bf16x_eff_gbps\":%.3f,\"speedup\":%.6f,"
            "\"max_abs_diff\":%.10e,\"bf16x_ratio\":%.6f,\"raw_tiles\":%u,\"total_tiles\":%u,",
            a.M, a.K, a.raw_ms, a.bf16x_ms, a.raw_gbps, a.bf16x_eff_gbps,
            a.speedup, a.max_abs_diff, a.bf16x_ratio, a.raw_tiles, a.total_tiles);
        std::fprintf(fp, "\"nvml_raw\":");
        print_nv(a.nvml_raw);
        std::fprintf(fp, ",\"nvml_bf16x\":");
        print_nv(a.nvml_bf16x);
        std::fprintf(fp, "}");
    };

    std::fprintf(fp, "{\"device_name\":\"%s\",\"sm_major\":%d,\"sm_minor\":%d,"
                     "\"smem_ring_bytes\":%d,\"raw_escape_parity_ok\":true,\"raw_escape_tiles_tested\":%u,"
                     "\"nvml_claim_scope\":\"UNCONTROLLED_LAPTOP_NOT_CLAIMED\",\"arms\":[",
                 prop.name, prop.major, prop.minor, RING_STAGES * STAGE_STRIDE_B, raw_escape_tiles);
    print_arm(a1);
    std::fprintf(fp, ",");
    print_arm(a2);
    std::fprintf(fp, "]}\n");
    std::fclose(fp);

    std::printf("S238_GPU_BENCH_OK: (16384x4096) raw=%.4fms bf16x=%.4fms speedup=%.3fx diff=%.3g | (32768x2304) raw=%.4fms bf16x=%.4fms speedup=%.3fx diff=%.3g\n",
                a1.raw_ms, a1.bf16x_ms, a1.speedup, a1.max_abs_diff,
                a2.raw_ms, a2.bf16x_ms, a2.speedup, a2.max_abs_diff);
    return 0;
}
