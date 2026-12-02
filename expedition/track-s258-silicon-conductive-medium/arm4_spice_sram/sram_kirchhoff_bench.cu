/*
 * EXP-Q126 Arm 4B: RTX 3080 (sm_86) SRAM (__shared__)-Pinned vs HBM-Global Kirchhoff / Physarum Kernel
 *
 * Pure lightweight raw CUDA C++ + NVML (<50 MiB device footprint, zero PyTorch).
 * Sweeps graph sizes N in {128, 256, 512, 768, 1024, 2048} (degree d=4, W_smem = 56*N bytes)
 * at constant total batch workload B*N = 294,912 nodes (15.75 MiB working set > 4 MiB RTX 3080 L2),
 * crossing BOTH the 48 KiB static __shared__ cliff (N=877) and 99 KiB Ampere opt-in ceiling (N=1810).
 *
 * Modes benchmarked at T in {64, 256} iterative Kirchhoff + Physarum relaxation steps:
 *   1. B0_hbm_global        : 1 relaxation step per launch (2*T launches, global HBM round-trips)
 *   2. R5_hbm_forced_flush  : 1 single launch, all T steps forced via L1-bypass __ldcg/__stcg HBM
 *   3. M_sram_pinned_48k    : 100% __shared__ SRAM resident for W <= 48 KiB; spills edges for W > 48 KiB
 *   4. M_sram_optin_99k     : Ampere 99 KiB opt-in __shared__ SRAM; spills edges only for W > 99 KiB
 *
 * Build:
 *   nvcc -O3 -arch=sm_86 -std=c++17 sram_kirchhoff_bench.cu -L/usr/lib -lnvidia-ml -o sram_kirchhoff_bench
 */

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <thread>
#include <vector>

#include <cuda_runtime.h>
#include <nvml.h>

#define DEG 4
#define BLOCK_DIM 256
#define TOTAL_BATCH_NODES 294912  /* Exact multiple of 48 SMs and lcm(128..2048) */
#define STATIC_SMEM_LIMIT 49152   /* 48 KiB RTX 3080 static __shared__ per block */
#define OPTIN_SMEM_LIMIT  101376  /* 99 KiB RTX 3080 Ampere opt-in __shared__ per block */

/* Relaxation & Physarum constants (identical on GPU and CPU FP32 reference) */
#define OMEGA_JACOBI 0.80f
#define PHYS_ETA     0.05f
#define PHYS_GAMMA   0.15f
#define PHYS_DMIN    1.0e-4f
#define PHYS_DMAX    10.0f

#define CUDA_CHECK(expr)                                                                        \
    do {                                                                                        \
        cudaError_t _err = (expr);                                                              \
        if (_err != cudaSuccess) {                                                              \
            fprintf(stderr, "CUDA error %s:%d: %s\n", __FILE__, __LINE__,                       \
                    cudaGetErrorString(_err));                                                  \
            std::exit(1);                                                                       \
        }                                                                                       \
    } while (0)

/* ============================================================================
 * Deterministic SplitMix64 Host Graph Generator & FNV-1a Checksum
 * ============================================================================ */
static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline int chord_stride_for_n(int n) {
    switch (n) {
        case 128:  return 13;
        case 256:  return 17;
        case 512:  return 23;
        case 768:  return 29;
        case 1024: return 33;
        case 2048: return 45;
        default:   return 7;
    }
}

static void generate_batch_graphs(
    int B, int N, uint64_t seed,
    std::vector<int32_t> &col,
    std::vector<float> &L,
    std::vector<float> &D_init,
    std::vector<float> &V_init
) {
    col.resize((size_t)B * N * DEG);
    L.resize((size_t)B * N * DEG);
    D_init.resize((size_t)B * N * DEG);
    V_init.resize((size_t)B * N);

    int S = chord_stride_for_n(N);
    uint64_t rng = seed;

    std::vector<float> l_ring(N), l_chord(N);
    for (int b = 0; b < B; ++b) {
        for (int u = 0; u < N; ++u) {
            float u_ring = (float)(splitmix64(&rng) & 0xFFFFULL) / 65535.0f;
            float u_chord = (float)(splitmix64(&rng) & 0xFFFFULL) / 65535.0f;
            /* Create heterogeneous resistance landscape with a lower-resistance corridor */
            float corridor_bias = ((u % S) == 0) ? 0.65f : 1.0f;
            l_ring[u] = (0.6f + 2.4f * u_ring) * corridor_bias;
            l_chord[u] = 0.8f + 3.2f * u_chord;
        }
        size_t v_base = (size_t)b * N;
        size_t e_base = (size_t)b * N * DEG;
        for (int u = 0; u < N; ++u) {
            if (u == 0) {
                V_init[v_base + u] = 1.0f;
            } else if (u == N - 1) {
                V_init[v_base + u] = 0.0f;
            } else {
                V_init[v_base + u] = 1.0f - (float)u / (float)(N - 1);
            }
            int up1 = (u + 1) % N;
            int um1 = (u - 1 + N) % N;
            int upS = (u + S) % N;
            int umS = (u - S + N) % N;

            size_t idx = e_base + (size_t)u * DEG;
            col[idx + 0] = up1;  L[idx + 0] = l_ring[u];    D_init[idx + 0] = 1.0f;
            col[idx + 1] = um1;  L[idx + 1] = l_ring[um1];  D_init[idx + 1] = 1.0f;
            col[idx + 2] = upS;  L[idx + 2] = l_chord[u];   D_init[idx + 2] = 1.0f;
            col[idx + 3] = umS;  L[idx + 3] = l_chord[umS]; D_init[idx + 3] = 1.0f;
        }
    }
}

static uint64_t fnv1a_floats(const float *data, size_t count) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < count; ++i) {
        uint32_t bits = 0;
        std::memcpy(&bits, &data[i], sizeof(uint32_t));
        h ^= (uint64_t)bits;
        h *= 1099511628211ULL;
    }
    return h;
}

/* ============================================================================
 * CPU FP32 Exact Reference Implementation (matches GPU kernels identically)
 * ============================================================================ */
static void run_cpu_reference_graph(
    int N, int T,
    const int32_t *col,
    const float *L,
    std::vector<float> &V,
    std::vector<float> &D
) {
    std::vector<float> V_next(N);
    for (int t = 0; t < T; ++t) {
        for (int u = 0; u < N; ++u) {
            if (u == 0) {
                V_next[u] = 1.0f;
            } else if (u == N - 1) {
                V_next[u] = 0.0f;
            } else {
                float g_sum = 0.0f;
                float i_sum = 0.0f;
                int base = u * DEG;
                for (int k = 0; k < DEG; ++k) {
                    float g = D[base + k] / L[base + k];
                    g_sum += g;
                    i_sum += g * V[col[base + k]];
                }
                V_next[u] = (1.0f - OMEGA_JACOBI) * V[u] + OMEGA_JACOBI * (i_sum / g_sum);
            }
        }
        for (int u = 0; u < N; ++u) {
            float vu = V_next[u];
            int base = u * DEG;
            for (int k = 0; k < DEG; ++k) {
                float dv = fabsf(vu - V_next[col[base + k]]);
                float d_old = D[base + k];
                float q = (d_old / L[base + k]) * dv;
                float d_new = d_old + PHYS_ETA * (q - PHYS_GAMMA * d_old);
                if (d_new < PHYS_DMIN) d_new = PHYS_DMIN;
                if (d_new > PHYS_DMAX) d_new = PHYS_DMAX;
                D[base + k] = d_new;
            }
        }
        V.swap(V_next);
    }
}

static float compute_kcl_residual_graph(int N, const int32_t *col, const float *L,
                                        const float *V, const float *D) {
    float max_res = 0.0f;
    for (int u = 1; u < N - 1; ++u) {
        float net = 0.0f;
        int base = u * DEG;
        for (int k = 0; k < DEG; ++k) {
            float g = D[base + k] / L[base + k];
            net += g * (V[u] - V[col[base + k]]);
        }
        float a = fabsf(net);
        if (a > max_res) max_res = a;
    }
    return max_res;
}

/* ============================================================================
 * CUDA Kernels
 * ============================================================================ */

/* Mode 1 (B0_hbm_global): 2 launches per step, full HBM round-trip */
__global__ void k_b0_kirchhoff_step(
    int N,
    const int32_t *__restrict__ col,
    const float *__restrict__ L,
    const float *__restrict__ D,
    const float *__restrict__ V_in,
    float *__restrict__ V_out
) {
    int b = blockIdx.x;
    size_t v_off = (size_t)b * N;
    size_t e_off = (size_t)b * N * DEG;
    for (int u = threadIdx.x; u < N; u += blockDim.x) {
        if (u == 0) {
            V_out[v_off + u] = 1.0f;
        } else if (u == N - 1) {
            V_out[v_off + u] = 0.0f;
        } else {
            float g_sum = 0.0f;
            float i_sum = 0.0f;
            size_t base = e_off + (size_t)u * DEG;
            #pragma unroll
            for (int k = 0; k < DEG; ++k) {
                float g = D[base + k] / L[base + k];
                g_sum += g;
                i_sum += g * V_in[v_off + col[base + k]];
            }
            V_out[v_off + u] = (1.0f - OMEGA_JACOBI) * V_in[v_off + u] + OMEGA_JACOBI * (i_sum / g_sum);
        }
    }
}

__global__ void k_b0_physarum_step(
    int N,
    const int32_t *__restrict__ col,
    const float *__restrict__ L,
    const float *__restrict__ V_cur,
    float *__restrict__ D
) {
    int b = blockIdx.x;
    size_t v_off = (size_t)b * N;
    size_t e_off = (size_t)b * N * DEG;
    for (int u = threadIdx.x; u < N; u += blockDim.x) {
        float vu = V_cur[v_off + u];
        size_t base = e_off + (size_t)u * DEG;
        #pragma unroll
        for (int k = 0; k < DEG; ++k) {
            float dv = fabsf(vu - V_cur[v_off + col[base + k]]);
            float d_old = D[base + k];
            float q = (d_old / L[base + k]) * dv;
            float d_new = d_old + PHYS_ETA * (q - PHYS_GAMMA * d_old);
            d_new = fminf(PHYS_DMAX, fmaxf(PHYS_DMIN, d_new));
            D[base + k] = d_new;
        }
    }
}

/* Mode 2 (R5_hbm_forced_flush): 1 single launch, ZERO __shared__ SRAM, L1-bypassed global HBM */
__global__ void k_r5_hbm_forced_flush(
    int N, int T,
    const int32_t *__restrict__ col,
    const float *__restrict__ L,
    float *__restrict__ D,
    float *__restrict__ V_a,
    float *__restrict__ V_b
) {
    int b = blockIdx.x;
    size_t v_off = (size_t)b * N;
    size_t e_off = (size_t)b * N * DEG;

    float *v_in = V_a + v_off;
    float *v_out = V_b + v_off;
    const int32_t *c_ptr = col + e_off;
    const float *l_ptr = L + e_off;
    float *d_ptr = D + e_off;

    for (int t = 0; t < T; ++t) {
        for (int u = threadIdx.x; u < N; u += blockDim.x) {
            if (u == 0) {
                __stcg(&v_out[u], 1.0f);
            } else if (u == N - 1) {
                __stcg(&v_out[u], 0.0f);
            } else {
                float g_sum = 0.0f;
                float i_sum = 0.0f;
                int base = u * DEG;
                #pragma unroll
                for (int k = 0; k < DEG; ++k) {
                    int nb = __ldcg(&c_ptr[base + k]);
                    float dk = __ldcg(&d_ptr[base + k]);
                    float lk = __ldcg(&l_ptr[base + k]);
                    float vn = __ldcg(&v_in[nb]);
                    float g = dk / lk;
                    g_sum += g;
                    i_sum += g * vn;
                }
                float vu = __ldcg(&v_in[u]);
                __stcg(&v_out[u], (1.0f - OMEGA_JACOBI) * vu + OMEGA_JACOBI * (i_sum / g_sum));
            }
        }
        __syncthreads();

        for (int u = threadIdx.x; u < N; u += blockDim.x) {
            float vu = __ldcg(&v_out[u]);
            int base = u * DEG;
            #pragma unroll
            for (int k = 0; k < DEG; ++k) {
                int nb = __ldcg(&c_ptr[base + k]);
                float vn = __ldcg(&v_out[nb]);
                float d_old = __ldcg(&d_ptr[base + k]);
                float lk = __ldcg(&l_ptr[base + k]);
                float q = (d_old / lk) * fabsf(vu - vn);
                float d_new = d_old + PHYS_ETA * (q - PHYS_GAMMA * d_old);
                d_new = fminf(PHYS_DMAX, fmaxf(PHYS_DMIN, d_new));
                __stcg(&d_ptr[base + k], d_new);
            }
        }
        __syncthreads();

        float *tmp = v_in;
        v_in = v_out;
        v_out = tmp;
    }
    /* Ensure final V lands in V_a when T is odd (T in {64, 256} is even, so v_in == V_a + v_off) */
    if ((T & 1) != 0) {
        for (int u = threadIdx.x; u < N; u += blockDim.x) {
            V_a[v_off + u] = v_in[u];
        }
    }
}

/* Mode 3A & 4A (Full SRAM-Pinned): V, V_tmp, col, D, L 100% resident in __shared__ SRAM! */
__global__ void k_sram_full_pinned(
    int N, int T,
    const int32_t *__restrict__ col,
    const float *__restrict__ L,
    float *__restrict__ D,
    float *__restrict__ V
) {
    extern __shared__ unsigned char smem_raw[];
    float *s_v0 = reinterpret_cast<float *>(smem_raw);
    float *s_v1 = s_v0 + N;
    float *s_D  = s_v1 + N;
    float *s_L  = s_D  + (size_t)N * DEG;
    int32_t *s_col = reinterpret_cast<int32_t *>(s_L + (size_t)N * DEG);

    int b = blockIdx.x;
    size_t v_off = (size_t)b * N;
    size_t e_off = (size_t)b * N * DEG;
    int M = N * DEG;

    /* Single compulsory HBM load at kernel entry */
    for (int u = threadIdx.x; u < N; u += blockDim.x) {
        s_v0[u] = V[v_off + u];
    }
    for (int e = threadIdx.x; e < M; e += blockDim.x) {
        s_col[e] = col[e_off + e];
        s_L[e]   = L[e_off + e];
        s_D[e]   = D[e_off + e];
    }
    __syncthreads();

    float *v_in = s_v0;
    float *v_out = s_v1;

    /* ALL T iterative Kirchhoff + Physarum steps 100% inside on-chip __shared__ SRAM! */
    for (int t = 0; t < T; ++t) {
        for (int u = threadIdx.x; u < N; u += blockDim.x) {
            if (u == 0) {
                v_out[u] = 1.0f;
            } else if (u == N - 1) {
                v_out[u] = 0.0f;
            } else {
                float g_sum = 0.0f;
                float i_sum = 0.0f;
                int base = u * DEG;
                #pragma unroll
                for (int k = 0; k < DEG; ++k) {
                    float g = s_D[base + k] / s_L[base + k];
                    g_sum += g;
                    i_sum += g * v_in[s_col[base + k]];
                }
                v_out[u] = (1.0f - OMEGA_JACOBI) * v_in[u] + OMEGA_JACOBI * (i_sum / g_sum);
            }
        }
        __syncthreads();

        for (int u = threadIdx.x; u < N; u += blockDim.x) {
            float vu = v_out[u];
            int base = u * DEG;
            #pragma unroll
            for (int k = 0; k < DEG; ++k) {
                float dv = fabsf(vu - v_out[s_col[base + k]]);
                float d_old = s_D[base + k];
                float q = (d_old / s_L[base + k]) * dv;
                float d_new = d_old + PHYS_ETA * (q - PHYS_GAMMA * d_old);
                s_D[base + k] = fminf(PHYS_DMAX, fmaxf(PHYS_DMIN, d_new));
            }
        }
        __syncthreads();

        float *tmp = v_in;
        v_in = v_out;
        v_out = tmp;
    }

    /* Single compulsory HBM writeback on convergence */
    for (int u = threadIdx.x; u < N; u += blockDim.x) {
        V[v_off + u] = v_in[u];
    }
    for (int e = threadIdx.x; e < M; e += blockDim.x) {
        D[e_off + e] = s_D[e];
    }
}

/* Mode 3B & 4B (Post-SRAM-Cliff Spilled Edges): V/V_tmp in __shared__ SRAM, edges spilled to HBM */
__global__ void k_sram_spilled_edges(
    int N, int T,
    const int32_t *__restrict__ col,
    const float *__restrict__ L,
    float *__restrict__ D,
    float *__restrict__ V
) {
    extern __shared__ unsigned char smem_raw[];
    float *s_v0 = reinterpret_cast<float *>(smem_raw);
    float *s_v1 = s_v0 + N;

    int b = blockIdx.x;
    size_t v_off = (size_t)b * N;
    size_t e_off = (size_t)b * N * DEG;
    const int32_t *c_ptr = col + e_off;
    const float *l_ptr = L + e_off;
    float *d_ptr = D + e_off;

    for (int u = threadIdx.x; u < N; u += blockDim.x) {
        s_v0[u] = V[v_off + u];
    }
    __syncthreads();

    float *v_in = s_v0;
    float *v_out = s_v1;

    for (int t = 0; t < T; ++t) {
        for (int u = threadIdx.x; u < N; u += blockDim.x) {
            if (u == 0) {
                v_out[u] = 1.0f;
            } else if (u == N - 1) {
                v_out[u] = 0.0f;
            } else {
                float g_sum = 0.0f;
                float i_sum = 0.0f;
                int base = u * DEG;
                #pragma unroll
                for (int k = 0; k < DEG; ++k) {
                    int nb = c_ptr[base + k];
                    float dk = d_ptr[base + k];
                    float lk = l_ptr[base + k];
                    float g = dk / lk;
                    g_sum += g;
                    i_sum += g * v_in[nb];
                }
                v_out[u] = (1.0f - OMEGA_JACOBI) * v_in[u] + OMEGA_JACOBI * (i_sum / g_sum);
            }
        }
        __syncthreads();

        for (int u = threadIdx.x; u < N; u += blockDim.x) {
            float vu = v_out[u];
            int base = u * DEG;
            #pragma unroll
            for (int k = 0; k < DEG; ++k) {
                int nb = c_ptr[base + k];
                float d_old = d_ptr[base + k];
                float lk = l_ptr[base + k];
                float q = (d_old / lk) * fabsf(vu - v_out[nb]);
                float d_new = d_old + PHYS_ETA * (q - PHYS_GAMMA * d_old);
                d_ptr[base + k] = fminf(PHYS_DMAX, fmaxf(PHYS_DMIN, d_new));
            }
        }
        __syncthreads();

        float *tmp = v_in;
        v_in = v_out;
        v_out = tmp;
    }

    for (int u = threadIdx.x; u < N; u += blockDim.x) {
        V[v_off + u] = v_in[u];
    }
}

/* ============================================================================
 * Thread-Safe NVML Power & Energy Sampler (lock + thread join before shutdown)
 * ============================================================================ */
struct NvmlWindowStats {
    int n_samples;
    double mean_power_w;
    double peak_power_w;
    double wall_ms;
    double total_energy_mj;
    double mj_per_batch;
    double uj_per_graph;
};

class NvmlPowerSampler {
public:
    NvmlPowerSampler(nvmlDevice_t dev, bool enabled) : dev_(dev), enabled_(enabled), stop_(false) {}

    void start() {
        stop_.store(false, std::memory_order_release);
        samples_w_.clear();
        t0_ = std::chrono::steady_clock::now();
        if (!enabled_) return;
        worker_ = std::thread([this]() {
            while (!stop_.load(std::memory_order_acquire)) {
                unsigned int mw = 0;
                nvmlReturn_t r;
                {
                    std::lock_guard<std::mutex> lk(mtx_);
                    r = nvmlDeviceGetPowerUsage(dev_, &mw);
                }
                if (r == NVML_SUCCESS) {
                    std::lock_guard<std::mutex> lk(mtx_);
                    samples_w_.push_back((double)mw * 1.0e-3);
                }
                std::this_thread::sleep_for(std::chrono::milliseconds(5));
            }
        });
    }

    NvmlWindowStats stop_and_collect(int n_reps, int batch_size, double kernel_batch_ms) {
        stop_.store(true, std::memory_order_release);
        if (worker_.joinable()) {
            worker_.join();
        }
        auto t1 = std::chrono::steady_clock::now();
        double wall_s = std::chrono::duration<double>(t1 - t0_).count();

        NvmlWindowStats st{};
        st.wall_ms = wall_s * 1.0e3;
        std::lock_guard<std::mutex> lk(mtx_);
        /* Ensure at least one synchronous sample if the window finished ultra-fast */
        if (enabled_ && samples_w_.empty()) {
            unsigned int mw = 0;
            if (nvmlDeviceGetPowerUsage(dev_, &mw) == NVML_SUCCESS) {
                samples_w_.push_back((double)mw * 1.0e-3);
            }
        }
        st.n_samples = (int)samples_w_.size();
        if (st.n_samples > 0) {
            double sum = 0.0, peak = 0.0;
            for (double w : samples_w_) {
                sum += w;
                if (w > peak) peak = w;
            }
            st.mean_power_w = sum / (double)st.n_samples;
            st.peak_power_w = peak;
            /* Attribute energy cleanly using GPU active time (kernel_batch_ms * n_reps) * mean_power_w */
            st.total_energy_mj = st.mean_power_w * (kernel_batch_ms * (double)n_reps);
            st.mj_per_batch = st.mean_power_w * kernel_batch_ms;
            st.uj_per_graph = (st.mj_per_batch * 1000.0) / (double)batch_size;
        }
        return st;
    }

private:
    nvmlDevice_t dev_;
    bool enabled_;
    std::atomic<bool> stop_;
    std::mutex mtx_;
    std::thread worker_;
    std::vector<double> samples_w_;
    std::chrono::steady_clock::time_point t0_;
};

/* ============================================================================
 * Timing Harness
 * ============================================================================ */
struct ModeBench {
    const char *name;
    const char *residency;
    size_t smem_bytes_used;
    int n_reps;
    double batch_ms;
    double us_per_graph;
    double eff_gflops;
    NvmlWindowStats nvml;
    float max_abs_err_v_vs_hbm;
    float max_abs_err_d_vs_hbm;
    float max_abs_err_v_vs_cpu;
    float max_abs_err_d_vs_cpu;
    uint64_t checksum;
};

template <typename LaunchFn>
static ModeBench benchmark_mode(
    const char *name,
    const char *residency,
    size_t smem_bytes_used,
    int B, int N, int T,
    const float *d_V_init,
    const float *d_D_init,
    float *d_V,
    float *d_D,
    nvmlDevice_t nvml_dev,
    bool nvml_ok,
    LaunchFn launch_once,
    std::vector<float> &h_V_out,
    std::vector<float> &h_D_out
) {
    size_t v_bytes = (size_t)B * N * sizeof(float);
    size_t d_bytes = (size_t)B * N * DEG * sizeof(float);

    /* 1. Verification pass from exact clean initial state */
    CUDA_CHECK(cudaMemcpy(d_V, d_V_init, v_bytes, cudaMemcpyDeviceToDevice));
    CUDA_CHECK(cudaMemcpy(d_D, d_D_init, d_bytes, cudaMemcpyDeviceToDevice));
    launch_once();
    CUDA_CHECK(cudaDeviceSynchronize());

    h_V_out.resize((size_t)B * N);
    h_D_out.resize((size_t)B * N * DEG);
    CUDA_CHECK(cudaMemcpy(h_V_out.data(), d_V, v_bytes, cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_D_out.data(), d_D, d_bytes, cudaMemcpyDeviceToHost));

    /* 2. Warmup + adaptive repetition count targeting ~180 ms measurement window for clean NVML sampling */
    cudaEvent_t ev0, ev1;
    CUDA_CHECK(cudaEventCreate(&ev0));
    CUDA_CHECK(cudaEventCreate(&ev1));

    CUDA_CHECK(cudaEventRecord(ev0));
    launch_once();
    CUDA_CHECK(cudaEventRecord(ev1));
    CUDA_CHECK(cudaEventSynchronize(ev1));
    float probe_ms = 0.0f;
    CUDA_CHECK(cudaEventElapsedTime(&probe_ms, ev0, ev1));
    if (probe_ms < 0.05f) probe_ms = 0.05f;

    int n_reps = (int)std::ceil(180.0 / (double)probe_ms);
    if (n_reps < 6) n_reps = 6;
    if (n_reps > 400) n_reps = 400;

    /* 3. Timed GPU kernel loop with concurrent lock-protected NVML power sampling */
    NvmlPowerSampler sampler(nvml_dev, nvml_ok);
    sampler.start();
    CUDA_CHECK(cudaEventRecord(ev0));
    for (int r = 0; r < n_reps; ++r) {
        launch_once();
    }
    CUDA_CHECK(cudaEventRecord(ev1));
    CUDA_CHECK(cudaEventSynchronize(ev1));

    float total_ms = 0.0f;
    CUDA_CHECK(cudaEventElapsedTime(&total_ms, ev0, ev1));
    double batch_ms = (double)total_ms / (double)n_reps;
    NvmlWindowStats nv = sampler.stop_and_collect(n_reps, B, batch_ms);

    CUDA_CHECK(cudaEventDestroy(ev0));
    CUDA_CHECK(cudaEventDestroy(ev1));

    double total_flops = 48.0 * (double)B * (double)N * (double)T;
    ModeBench mb{};
    mb.name = name;
    mb.residency = residency;
    mb.smem_bytes_used = smem_bytes_used;
    mb.n_reps = n_reps;
    mb.batch_ms = batch_ms;
    mb.us_per_graph = (batch_ms * 1000.0) / (double)B;
    mb.eff_gflops = total_flops / (batch_ms * 1.0e6);
    mb.nvml = nv;
    mb.checksum = fnv1a_floats(h_V_out.data(), h_V_out.size()) ^
                  fnv1a_floats(h_D_out.data(), h_D_out.size());
    return mb;
}

static float max_abs_diff(const std::vector<float> &a, const std::vector<float> &b) {
    float mx = 0.0f;
    size_t n = std::min(a.size(), b.size());
    for (size_t i = 0; i < n; ++i) {
        float d = fabsf(a[i] - b[i]);
        if (d > mx) mx = d;
    }
    return mx;
}

static float max_abs_diff_slice(const float *a, const float *b, size_t count) {
    float mx = 0.0f;
    for (size_t i = 0; i < count; ++i) {
        float d = fabsf(a[i] - b[i]);
        if (d > mx) mx = d;
    }
    return mx;
}

int main(int argc, char **argv) {
    const char *out_path = nullptr;
    for (int i = 1; i < argc; ++i) {
        if (std::strcmp(argv[i], "--out") == 0 && i + 1 < argc) {
            out_path = argv[++i];
        }
    }

    /* Device properties */
    int dev_count = 0;
    CUDA_CHECK(cudaGetDeviceCount(&dev_count));
    if (dev_count <= 0) {
        fprintf(stderr, "No CUDA device found\n");
        return 1;
    }
    cudaDeviceProp prop{};
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));
    CUDA_CHECK(cudaSetDevice(0));

    /* Opt into Ampere 99 KiB dynamic shared memory on k_sram_full_pinned */
    int max_optin = (int)prop.sharedMemPerBlockOptin;
    CUDA_CHECK(cudaFuncSetAttribute(k_sram_full_pinned,
                                    cudaFuncAttributeMaxDynamicSharedMemorySize,
                                    max_optin));

    /* Initialize NVML cleanly */
    bool nvml_ok = false;
    nvmlDevice_t nvml_dev{};
    double idle_power_w = 0.0;
    unsigned int gpu_temp_c = 0;
    if (nvmlInit_v2() == NVML_SUCCESS &&
        nvmlDeviceGetHandleByIndex_v2(0, &nvml_dev) == NVML_SUCCESS) {
        nvml_ok = true;
        unsigned int mw = 0;
        if (nvmlDeviceGetPowerUsage(nvml_dev, &mw) == NVML_SUCCESS) {
            idle_power_w = (double)mw * 1.0e-3;
        }
        nvmlTemperature_t temp_info{};
        temp_info.version = nvmlTemperature_v1;
        temp_info.sensorType = NVML_TEMPERATURE_GPU;
        if (nvmlDeviceGetTemperatureV(nvml_dev, &temp_info) == NVML_SUCCESS && temp_info.temperature >= 0) {
            gpu_temp_c = (unsigned int)temp_info.temperature;
        }
    }

    /* Pre-allocate constant-footprint GPU buffers (total ~24.8 MiB << 50 MiB!) */
    const size_t v_bytes = (size_t)TOTAL_BATCH_NODES * sizeof(float);
    const size_t e_bytes = (size_t)TOTAL_BATCH_NODES * DEG * sizeof(float);
    const size_t c_bytes = (size_t)TOTAL_BATCH_NODES * DEG * sizeof(int32_t);
    const size_t total_alloc_bytes = 3 * v_bytes + 3 * e_bytes + c_bytes;

    int32_t *d_col = nullptr;
    float *d_L = nullptr, *d_D_init = nullptr, *d_D = nullptr;
    float *d_V_init = nullptr, *d_V = nullptr, *d_Vtmp = nullptr;

    CUDA_CHECK(cudaMalloc(&d_col, c_bytes));
    CUDA_CHECK(cudaMalloc(&d_L, e_bytes));
    CUDA_CHECK(cudaMalloc(&d_D_init, e_bytes));
    CUDA_CHECK(cudaMalloc(&d_D, e_bytes));
    CUDA_CHECK(cudaMalloc(&d_V_init, v_bytes));
    CUDA_CHECK(cudaMalloc(&d_V, v_bytes));
    CUDA_CHECK(cudaMalloc(&d_Vtmp, v_bytes));

    /* Short P0 clock/power stabilization warmup (~450 ms) before timed NVML rows */
    {
        std::vector<int32_t> w_col;
        std::vector<float> w_L, w_D, w_V;
        int wN = 256, wB = TOTAL_BATCH_NODES / wN;
        generate_batch_graphs(wB, wN, 99999ULL, w_col, w_L, w_D, w_V);
        CUDA_CHECK(cudaMemcpy(d_col, w_col.data(), c_bytes, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_L, w_L.data(), e_bytes, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_D, w_D.data(), e_bytes, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_V, w_V.data(), v_bytes, cudaMemcpyHostToDevice));
        auto wt0 = std::chrono::steady_clock::now();
        while (std::chrono::duration<double>(std::chrono::steady_clock::now() - wt0).count() < 0.45) {
            k_sram_full_pinned<<<wB, BLOCK_DIM, (size_t)wN * 56>>>(wN, 64, d_col, d_L, d_D, d_V);
            CUDA_CHECK(cudaDeviceSynchronize());
        }
    }

    const int ns[6] = {128, 256, 512, 768, 1024, 2048};
    const int ts[2] = {64, 256};

    FILE *fp = (out_path != nullptr) ? std::fopen(out_path, "w") : stdout;
    if (!fp) {
        fprintf(stderr, "Failed to open output file\n");
        return 1;
    }

    fprintf(fp, "{\n");
    fprintf(fp, "  \"schema\": \"s258.arm4b.rtx3080_sram_kirchhoff.v1\",\n");
    fprintf(fp, "  \"gpu_telemetry\": {\n");
    fprintf(fp, "    \"device_name\": \"%s\",\n", prop.name);
    fprintf(fp, "    \"compute_capability\": \"%d.%d\",\n", prop.major, prop.minor);
    fprintf(fp, "    \"sm_count\": %d,\n", prop.multiProcessorCount);
    fprintf(fp, "    \"smem_static_per_block_bytes\": %zu,\n", prop.sharedMemPerBlock);
    fprintf(fp, "    \"smem_optin_per_block_bytes\": %zu,\n", prop.sharedMemPerBlockOptin);
    fprintf(fp, "    \"smem_per_sm_bytes\": %zu,\n", prop.sharedMemPerMultiprocessor);
    fprintf(fp, "    \"l2_cache_bytes\": %d,\n", prop.l2CacheSize);
    fprintf(fp, "    \"device_alloc_bytes\": %zu,\n", total_alloc_bytes);
    fprintf(fp, "    \"device_alloc_mib\": %.3f,\n", (double)total_alloc_bytes / (1024.0 * 1024.0));
    fprintf(fp, "    \"nvml_available\": %s,\n", nvml_ok ? "true" : "false");
    fprintf(fp, "    \"idle_power_w\": %.3f,\n", idle_power_w);
    fprintf(fp, "    \"start_temp_c\": %u\n", gpu_temp_c);
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"workload\": {\n");
    fprintf(fp, "    \"degree\": %d,\n", DEG);
    fprintf(fp, "    \"bytes_per_node_smem\": 56,\n");
    fprintf(fp, "    \"total_nodes_per_batch\": %d,\n", TOTAL_BATCH_NODES);
    fprintf(fp, "    \"total_working_set_mib\": %.3f,\n",
            (double)TOTAL_BATCH_NODES * 56.0 / (1024.0 * 1024.0));
    fprintf(fp, "    \"n_cliff_48k_static\": %d,\n", STATIC_SMEM_LIMIT / 56);
    fprintf(fp, "    \"n_cliff_99k_optin\": %d\n", OPTIN_SMEM_LIMIT / 56);
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"sweep\": [\n");

    std::vector<int32_t> h_col;
    std::vector<float> h_L, h_D_init, h_V_init;
    std::vector<float> h_V_b0, h_D_b0;
    std::vector<float> h_V_r5, h_D_r5;
    std::vector<float> h_V_s48, h_D_s48;
    std::vector<float> h_V_s99, h_D_s99;

    float global_max_err_gpu = 0.0f;
    float global_max_err_cpu = 0.0f;
    bool r5_1bit_changed = false;
    uint64_t r5_1bit_base_csum = 0, r5_1bit_pert_csum = 0;

    int row_idx = 0;
    const int total_rows = 6 * 2;

    for (int ni = 0; ni < 6; ++ni) {
        int N = ns[ni];
        int B = TOTAL_BATCH_NODES / N;
        size_t w_smem = (size_t)N * 56;
        bool fits_48k = (w_smem <= STATIC_SMEM_LIMIT);
        bool fits_99k = (w_smem <= (size_t)max_optin);

        generate_batch_graphs(B, N, 258000ULL + (uint64_t)N, h_col, h_L, h_D_init, h_V_init);
        CUDA_CHECK(cudaMemcpy(d_col, h_col.data(), c_bytes, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_L, h_L.data(), e_bytes, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_D_init, h_D_init.data(), e_bytes, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_V_init, h_V_init.data(), v_bytes, cudaMemcpyHostToDevice));

        for (int ti = 0; ti < 2; ++ti) {
            int T = ts[ti];

            /* CPU FP32 reference on graph 0 and graph B-1 */
            std::vector<float> cpu_V0(h_V_init.begin(), h_V_init.begin() + N);
            std::vector<float> cpu_D0(h_D_init.begin(), h_D_init.begin() + N * DEG);
            run_cpu_reference_graph(N, T, h_col.data(), h_L.data(), cpu_V0, cpu_D0);

            size_t last_v = (size_t)(B - 1) * N;
            size_t last_e = (size_t)(B - 1) * N * DEG;
            std::vector<float> cpu_VL(h_V_init.begin() + last_v, h_V_init.begin() + last_v + N);
            std::vector<float> cpu_DL(h_D_init.begin() + last_e, h_D_init.begin() + last_e + N * DEG);
            run_cpu_reference_graph(N, T, h_col.data() + last_e, h_L.data() + last_e, cpu_VL, cpu_DL);

            /* 1. B0_hbm_global */
            ModeBench mb_b0 = benchmark_mode(
                "B0_hbm_global", "HBM_MULTI_LAUNCH", 0, B, N, T,
                d_V_init, d_D_init, d_V, d_D, nvml_dev, nvml_ok,
                [&]() {
                    float *va = d_V;
                    float *vb = d_Vtmp;
                    for (int t = 0; t < T; ++t) {
                        k_b0_kirchhoff_step<<<B, BLOCK_DIM>>>(N, d_col, d_L, d_D, va, vb);
                        k_b0_physarum_step<<<B, BLOCK_DIM>>>(N, d_col, d_L, vb, d_D);
                        float *tmp = va; va = vb; vb = tmp;
                    }
                },
                h_V_b0, h_D_b0
            );

            /* 2. R5_hbm_forced_flush */
            ModeBench mb_r5 = benchmark_mode(
                "R5_hbm_forced_flush", "HBM_SINGLE_LAUNCH_NO_SMEM", 0, B, N, T,
                d_V_init, d_D_init, d_V, d_D, nvml_dev, nvml_ok,
                [&]() {
                    k_r5_hbm_forced_flush<<<B, BLOCK_DIM>>>(N, T, d_col, d_L, d_D, d_V, d_Vtmp);
                },
                h_V_r5, h_D_r5
            );

            /* 3. M_sram_pinned_48k (100% SRAM if <= 48 KiB, else V-only SRAM + spilled HBM edges) */
            size_t smem_48 = fits_48k ? w_smem : (size_t)N * 8;
            ModeBench mb_s48 = benchmark_mode(
                "M_sram_pinned_48k", fits_48k ? "SRAM_100PCT_48K" : "SRAM_V_ONLY_EDGES_SPILLED_HBM",
                smem_48, B, N, T,
                d_V_init, d_D_init, d_V, d_D, nvml_dev, nvml_ok,
                [&]() {
                    if (fits_48k) {
                        k_sram_full_pinned<<<B, BLOCK_DIM, smem_48>>>(N, T, d_col, d_L, d_D, d_V);
                    } else {
                        k_sram_spilled_edges<<<B, BLOCK_DIM, smem_48>>>(N, T, d_col, d_L, d_D, d_V);
                    }
                },
                h_V_s48, h_D_s48
            );

            /* 4. M_sram_optin_99k (100% SRAM if <= 99 KiB opt-in, else V-only SRAM + spilled HBM edges) */
            size_t smem_99 = fits_99k ? w_smem : (size_t)N * 8;
            ModeBench mb_s99 = benchmark_mode(
                "M_sram_optin_99k", fits_99k ? "SRAM_100PCT_OPTIN_99K" : "SRAM_V_ONLY_EDGES_SPILLED_HBM",
                smem_99, B, N, T,
                d_V_init, d_D_init, d_V, d_D, nvml_dev, nvml_ok,
                [&]() {
                    if (fits_99k) {
                        k_sram_full_pinned<<<B, BLOCK_DIM, smem_99>>>(N, T, d_col, d_L, d_D, d_V);
                    } else {
                        k_sram_spilled_edges<<<B, BLOCK_DIM, smem_99>>>(N, T, d_col, d_L, d_D, d_V);
                    }
                },
                h_V_s99, h_D_s99
            );

            /* Parity checks: GPU-vs-HBM (full batch) and GPU-vs-CPU (graphs 0 and B-1) */
            auto compute_parity = [&](ModeBench &mb, const std::vector<float> &hv, const std::vector<float> &hd) {
                mb.max_abs_err_v_vs_hbm = max_abs_diff(hv, h_V_b0);
                mb.max_abs_err_d_vs_hbm = max_abs_diff(hd, h_D_b0);
                float ev0 = max_abs_diff_slice(hv.data(), cpu_V0.data(), (size_t)N);
                float evL = max_abs_diff_slice(hv.data() + last_v, cpu_VL.data(), (size_t)N);
                float ed0 = max_abs_diff_slice(hd.data(), cpu_D0.data(), (size_t)N * DEG);
                float edL = max_abs_diff_slice(hd.data() + last_e, cpu_DL.data(), (size_t)N * DEG);
                mb.max_abs_err_v_vs_cpu = std::max(ev0, evL);
                mb.max_abs_err_d_vs_cpu = std::max(ed0, edL);
                global_max_err_gpu = std::max(global_max_err_gpu, std::max(mb.max_abs_err_v_vs_hbm, mb.max_abs_err_d_vs_hbm));
                global_max_err_cpu = std::max(global_max_err_cpu, std::max(mb.max_abs_err_v_vs_cpu, mb.max_abs_err_d_vs_cpu));
            };
            compute_parity(mb_b0, h_V_b0, h_D_b0);
            compute_parity(mb_r5, h_V_r5, h_D_r5);
            compute_parity(mb_s48, h_V_s48, h_D_s48);
            compute_parity(mb_s99, h_V_s99, h_D_s99);

            /* Physics diagnostics on graph 0 (KCL residual & Physarum conductance spread) */
            float kcl_res0 = compute_kcl_residual_graph(N, h_col.data(), h_L.data(), h_V_s48.data(), h_D_s48.data());
            float d_min0 = h_D_s48[0], d_max0 = h_D_s48[0];
            for (int e = 0; e < N * DEG; ++e) {
                if (h_D_s48[e] < d_min0) d_min0 = h_D_s48[e];
                if (h_D_s48[e] > d_max0) d_max0 = h_D_s48[e];
            }

            /* 1-bit input perturbation sensitivity probe at N=512, T=64 */
            if (N == 512 && T == 64) {
                r5_1bit_base_csum = mb_s48.checksum;
                float orig_l = h_L[0];
                float pert_l = orig_l + 1.0e-3f;
                CUDA_CHECK(cudaMemcpy(d_L, &pert_l, sizeof(float), cudaMemcpyHostToDevice));
                CUDA_CHECK(cudaMemcpy(d_V, d_V_init, v_bytes, cudaMemcpyDeviceToDevice));
                CUDA_CHECK(cudaMemcpy(d_D, d_D_init, e_bytes, cudaMemcpyDeviceToDevice));
                k_sram_full_pinned<<<B, BLOCK_DIM, w_smem>>>(N, T, d_col, d_L, d_D, d_V);
                CUDA_CHECK(cudaDeviceSynchronize());
                std::vector<float> pv((size_t)B * N), pd((size_t)B * N * DEG);
                CUDA_CHECK(cudaMemcpy(pv.data(), d_V, v_bytes, cudaMemcpyDeviceToHost));
                CUDA_CHECK(cudaMemcpy(pd.data(), d_D, e_bytes, cudaMemcpyDeviceToHost));
                r5_1bit_pert_csum = fnv1a_floats(pv.data(), pv.size()) ^ fnv1a_floats(pd.data(), pd.size());
                r5_1bit_changed = (r5_1bit_pert_csum != r5_1bit_base_csum);
                CUDA_CHECK(cudaMemcpy(d_L, &orig_l, sizeof(float), cudaMemcpyHostToDevice));
            }

            auto emit_mode = [&](const ModeBench &m, bool trailing_comma) {
                fprintf(fp,
                    "        \"%s\": {\n"
                    "          \"residency\": \"%s\",\n"
                    "          \"smem_bytes_used\": %zu,\n"
                    "          \"n_reps\": %d,\n"
                    "          \"batch_ms\": %.6f,\n"
                    "          \"us_per_graph\": %.6f,\n"
                    "          \"eff_gflops\": %.3f,\n"
                    "          \"nvml_samples\": %d,\n"
                    "          \"nvml_mean_power_w\": %.3f,\n"
                    "          \"nvml_peak_power_w\": %.3f,\n"
                    "          \"nvml_mj_per_batch\": %.6f,\n"
                    "          \"nvml_uj_per_graph\": %.6f,\n"
                    "          \"max_abs_err_v_vs_hbm\": %.3e,\n"
                    "          \"max_abs_err_d_vs_hbm\": %.3e,\n"
                    "          \"max_abs_err_v_vs_cpu\": %.3e,\n"
                    "          \"max_abs_err_d_vs_cpu\": %.3e,\n"
                    "          \"checksum_hex\": \"0x%016llx\"\n"
                    "        }%s\n",
                    m.name, m.residency, m.smem_bytes_used, m.n_reps,
                    m.batch_ms, m.us_per_graph, m.eff_gflops,
                    m.nvml.n_samples, m.nvml.mean_power_w, m.nvml.peak_power_w,
                    m.nvml.mj_per_batch, m.nvml.uj_per_graph,
                    m.max_abs_err_v_vs_hbm, m.max_abs_err_d_vs_hbm,
                    m.max_abs_err_v_vs_cpu, m.max_abs_err_d_vs_cpu,
                    (unsigned long long)m.checksum,
                    trailing_comma ? "," : "");
            };

            fprintf(fp, "    {\n");
            fprintf(fp, "      \"N\": %d,\n", N);
            fprintf(fp, "      \"B\": %d,\n", B);
            fprintf(fp, "      \"T\": %d,\n", T);
            fprintf(fp, "      \"working_set_bytes\": %zu,\n", w_smem);
            fprintf(fp, "      \"working_set_kib\": %.2f,\n", (double)w_smem / 1024.0);
            fprintf(fp, "      \"fits_48k_static_smem\": %s,\n", fits_48k ? "true" : "false");
            fprintf(fp, "      \"fits_99k_optin_smem\": %s,\n", fits_99k ? "true" : "false");
            fprintf(fp, "      \"speedup_sram48_over_b0_hbm\": %.4f,\n", mb_b0.batch_ms / mb_s48.batch_ms);
            fprintf(fp, "      \"speedup_sram48_over_r5_flush\": %.4f,\n", mb_r5.batch_ms / mb_s48.batch_ms);
            fprintf(fp, "      \"speedup_sram99_over_b0_hbm\": %.4f,\n", mb_b0.batch_ms / mb_s99.batch_ms);
            fprintf(fp, "      \"speedup_sram99_over_r5_flush\": %.4f,\n", mb_r5.batch_ms / mb_s99.batch_ms);
            fprintf(fp, "      \"energy_ratio_b0_over_sram48\": %.4f,\n",
                    (mb_s48.nvml.mj_per_batch > 0.0) ? (mb_b0.nvml.mj_per_batch / mb_s48.nvml.mj_per_batch) : 0.0);
            fprintf(fp, "      \"energy_ratio_r5_over_sram48\": %.4f,\n",
                    (mb_s48.nvml.mj_per_batch > 0.0) ? (mb_r5.nvml.mj_per_batch / mb_s48.nvml.mj_per_batch) : 0.0);
            fprintf(fp, "      \"physics_graph0\": {\"kcl_max_residual\": %.6e, \"d_min\": %.6f, \"d_max\": %.6f, \"d_spread_ratio\": %.4f},\n",
                    kcl_res0, d_min0, d_max0, d_max0 / std::max(1.0e-9f, d_min0));
            fprintf(fp, "      \"modes\": {\n");
            emit_mode(mb_b0, true);
            emit_mode(mb_r5, true);
            emit_mode(mb_s48, true);
            emit_mode(mb_s99, false);
            fprintf(fp, "      }\n");
            fprintf(fp, "    }%s\n", (++row_idx < total_rows) ? "," : "");
        }
    }

    fprintf(fp, "  ],\n");
    fprintf(fp, "  \"r5_1bit_sensitivity\": {\n");
    fprintf(fp, "    \"base_checksum_hex\": \"0x%016llx\",\n", (unsigned long long)r5_1bit_base_csum);
    fprintf(fp, "    \"perturbed_checksum_hex\": \"0x%016llx\",\n", (unsigned long long)r5_1bit_pert_csum);
    fprintf(fp, "    \"changed\": %s\n", r5_1bit_changed ? "true" : "false");
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"parity_summary\": {\n");
    fprintf(fp, "    \"global_max_abs_err_gpu_vs_hbm\": %.3e,\n", global_max_err_gpu);
    fprintf(fp, "    \"global_max_abs_err_gpu_vs_cpu\": %.3e,\n", global_max_err_cpu);
    fprintf(fp, "    \"parity_lt_1e5\": %s\n",
            (global_max_err_gpu < 1.0e-5f && global_max_err_cpu < 1.0e-5f) ? "true" : "false");
    fprintf(fp, "  }\n");
    fprintf(fp, "}\n");

    if (out_path != nullptr) {
        std::fclose(fp);
    }

    /* Clean GPU free & NVML shutdown AFTER all threads have joined */
    CUDA_CHECK(cudaFree(d_col));
    CUDA_CHECK(cudaFree(d_L));
    CUDA_CHECK(cudaFree(d_D_init));
    CUDA_CHECK(cudaFree(d_D));
    CUDA_CHECK(cudaFree(d_V_init));
    CUDA_CHECK(cudaFree(d_V));
    CUDA_CHECK(cudaFree(d_Vtmp));
    CUDA_CHECK(cudaDeviceReset());

    if (nvml_ok) {
        nvmlShutdown();
    }
    return 0;
}
