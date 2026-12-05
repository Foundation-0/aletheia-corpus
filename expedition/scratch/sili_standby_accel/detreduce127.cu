/* SPDX-License-Identifier: Apache-2.0 */
#include "detreduce127.h"

#include <cuda_runtime.h>
#include <stdint.h>

#define DET127_THREADS 256
#define DET127_MAX_BLOCKS 256

__device__ __forceinline__ void det127_ptx_add(
    uint64_t &acc_lo,
    uint64_t &acc_hi,
    uint64_t x_lo,
    uint64_t x_hi
) {
    asm("add.cc.u64 %0, %0, %2;\n\t"
        "addc.u64   %1, %1, %3;"
        : "+l"(acc_lo), "+l"(acc_hi)
        : "l"(x_lo), "l"(x_hi));
}

/* Exact 128-bit signed overflow check using sign bits of a_hi, b_hi, sum_hi. */
__device__ __forceinline__ uint32_t det127_ptx_add_checked(
    uint64_t &acc_lo,
    uint64_t &acc_hi,
    uint64_t x_lo,
    uint64_t x_hi
) {
    uint64_t old_hi = acc_hi;
    det127_ptx_add(acc_lo, acc_hi, x_lo, x_hi);
    uint64_t ov = (~(old_hi ^ x_hi) & (old_hi ^ acc_hi)) >> 63;
    return (uint32_t)ov;
}

__device__ __forceinline__ void det127_warp_reduce(
    uint64_t &lo,
    uint64_t &hi
) {
    #pragma unroll
    for (int offset = 16; offset > 0; offset >>= 1) {
        uint64_t o_lo = __shfl_down_sync(0xFFFFFFFFU, lo, offset);
        uint64_t o_hi = __shfl_down_sync(0xFFFFFFFFU, hi, offset);
        det127_ptx_add(lo, hi, o_lo, o_hi);
    }
}

__device__ __forceinline__ void det127_warp_reduce_checked(
    uint64_t &lo,
    uint64_t &hi,
    uint32_t &ov
) {
    #pragma unroll
    for (int offset = 16; offset > 0; offset >>= 1) {
        uint64_t o_lo = __shfl_down_sync(0xFFFFFFFFU, lo, offset);
        uint64_t o_hi = __shfl_down_sync(0xFFFFFFFFU, hi, offset);
        uint32_t o_ov = __shfl_down_sync(0xFFFFFFFFU, ov, offset);
        ov |= o_ov | det127_ptx_add_checked(lo, hi, o_lo, o_hi);
    }
}

__global__ void det127_reduce_i64_stage1_kernel(
    const int64_t *__restrict__ vals,
    size_t n,
    det127_t *__restrict__ block_partials
) {
    __shared__ uint64_t s_lo[DET127_THREADS / 32];
    __shared__ uint64_t s_hi[DET127_THREADS / 32];

    uint64_t acc_lo = 0ULL;
    uint64_t acc_hi = 0ULL;

    size_t idx = (size_t)blockIdx.x * (size_t)blockDim.x + (size_t)threadIdx.x;
    size_t step = (size_t)gridDim.x * (size_t)blockDim.x;

    for (size_t i = idx; i < n; i += step) {
        int64_t v = vals[i];
        uint64_t v_lo = (uint64_t)v;
        uint64_t v_hi = (v < 0) ? ~0ULL : 0ULL;
        det127_ptx_add(acc_lo, acc_hi, v_lo, v_hi);
    }

    det127_warp_reduce(acc_lo, acc_hi);

    int lane = threadIdx.x & 31;
    int warp = threadIdx.x >> 5;
    if (lane == 0) {
        s_lo[warp] = acc_lo;
        s_hi[warp] = acc_hi;
    }
    __syncthreads();

    if (warp == 0) {
        uint64_t w_lo = (lane < (DET127_THREADS / 32)) ? s_lo[lane] : 0ULL;
        uint64_t w_hi = (lane < (DET127_THREADS / 32)) ? s_hi[lane] : 0ULL;
        det127_warp_reduce(w_lo, w_hi);
        if (lane == 0) {
            block_partials[blockIdx.x].lo = w_lo;
            block_partials[blockIdx.x].hi = (int64_t)w_hi;
        }
    }
}

__global__ void det127_reduce_pair_stage1_kernel(
    const det127_t *__restrict__ vals,
    size_t n,
    det127_t *__restrict__ block_partials,
    uint32_t *__restrict__ block_ov
) {
    __shared__ uint64_t s_lo[DET127_THREADS / 32];
    __shared__ uint64_t s_hi[DET127_THREADS / 32];
    __shared__ uint32_t s_ov[DET127_THREADS / 32];

    uint64_t acc_lo = 0ULL;
    uint64_t acc_hi = 0ULL;
    uint32_t ov = 0U;

    size_t idx = (size_t)blockIdx.x * (size_t)blockDim.x + (size_t)threadIdx.x;
    size_t step = (size_t)gridDim.x * (size_t)blockDim.x;

    for (size_t i = idx; i < n; i += step) {
        det127_t v = vals[i];
        if (v.hi < DET127_HI_MIN || v.hi > DET127_HI_MAX) {
            ov = 1U;
        }
        ov |= det127_ptx_add_checked(acc_lo, acc_hi, v.lo, (uint64_t)v.hi);
    }

    det127_warp_reduce_checked(acc_lo, acc_hi, ov);

    int lane = threadIdx.x & 31;
    int warp = threadIdx.x >> 5;
    if (lane == 0) {
        s_lo[warp] = acc_lo;
        s_hi[warp] = acc_hi;
        s_ov[warp] = ov;
    }
    __syncthreads();

    if (warp == 0) {
        uint64_t w_lo = (lane < (DET127_THREADS / 32)) ? s_lo[lane] : 0ULL;
        uint64_t w_hi = (lane < (DET127_THREADS / 32)) ? s_hi[lane] : 0ULL;
        uint32_t w_ov = (lane < (DET127_THREADS / 32)) ? s_ov[lane] : 0U;
        det127_warp_reduce_checked(w_lo, w_hi, w_ov);
        if (lane == 0) {
            block_partials[blockIdx.x].lo = w_lo;
            block_partials[blockIdx.x].hi = (int64_t)w_hi;
            block_ov[blockIdx.x] = w_ov;
        }
    }
}

__global__ void det127_reduce_stage2_kernel(
    const det127_t *__restrict__ partials,
    const uint32_t *__restrict__ partial_ov,
    int num_blocks,
    det127_t *__restrict__ out,
    uint32_t *__restrict__ out_ov
) {
    __shared__ uint64_t s_lo[DET127_THREADS / 32];
    __shared__ uint64_t s_hi[DET127_THREADS / 32];
    __shared__ uint32_t s_ov[DET127_THREADS / 32];

    int tid = threadIdx.x;
    uint64_t acc_lo = (tid < num_blocks) ? partials[tid].lo : 0ULL;
    uint64_t acc_hi = (tid < num_blocks) ? (uint64_t)partials[tid].hi : 0ULL;
    uint32_t ov = (partial_ov != NULL && tid < num_blocks) ? partial_ov[tid] : 0U;

    det127_warp_reduce_checked(acc_lo, acc_hi, ov);

    int lane = tid & 31;
    int warp = tid >> 5;
    if (lane == 0) {
        s_lo[warp] = acc_lo;
        s_hi[warp] = acc_hi;
        s_ov[warp] = ov;
    }
    __syncthreads();

    if (warp == 0) {
        uint64_t w_lo = (lane < (DET127_THREADS / 32)) ? s_lo[lane] : 0ULL;
        uint64_t w_hi = (lane < (DET127_THREADS / 32)) ? s_hi[lane] : 0ULL;
        uint32_t w_ov = (lane < (DET127_THREADS / 32)) ? s_ov[lane] : 0U;
        det127_warp_reduce_checked(w_lo, w_hi, w_ov);
        if (lane == 0) {
            int64_t final_hi = (int64_t)w_hi;
            if (final_hi < DET127_HI_MIN || final_hi > DET127_HI_MAX) {
                w_ov = 1U;
            }
            out->lo = w_lo;
            out->hi = final_hi;
            *out_ov = w_ov;
        }
    }
}

extern "C" int det127_cuda_available(void) {
    int count = 0;
    cudaError_t err = cudaGetDeviceCount(&count);
    if (err != cudaSuccess || count <= 0) {
        return 0;
    }
    return 1;
}

extern "C" int det127_reduce_i64_cuda(
    const int64_t *host_vals,
    size_t n,
    det127_t *out,
    double *kernel_ms_out,
    double *e2e_ms_out,
    int warmup_iters,
    int bench_iters
) {
    if (host_vals == NULL || out == NULL) {
        return DET127_ERR_NULL_PTR;
    }
    if (n == 0U) {
        return DET127_ERR_ZERO_LEN;
    }
    if (n > (SIZE_MAX / sizeof(int64_t))) {
        return DET127_ERR_OVERFLOW;
    }
    if (((uintptr_t)host_vals % alignof(int64_t)) != 0U) {
        return DET127_ERR_MISALIGNED;
    }
    if (warmup_iters < 0 || bench_iters < 1) {
        return DET127_ERR_BAD_SCALE;
    }
    if (!det127_cuda_available()) {
        return DET127_ERR_CUDA_UNAVAIL;
    }

    int64_t *d_vals = NULL;
    det127_t *d_partials = NULL;
    det127_t *d_out = NULL;
    uint32_t *d_ov = NULL;
    cudaEvent_t ev_e2e_start = NULL, ev_e2e_stop = NULL;
    cudaEvent_t ev_k_start = NULL, ev_k_stop = NULL;
    det127_t h_out = { 0ULL, 0LL };
    uint32_t h_ov = 0U;
    int status = DET127_OK;

    size_t bytes = n * sizeof(int64_t);
    int grid = (int)((n + (size_t)DET127_THREADS - 1U) / (size_t)DET127_THREADS);
    if (grid > DET127_MAX_BLOCKS) {
        grid = DET127_MAX_BLOCKS;
    }
    if (grid < 1) {
        grid = 1;
    }

    if (cudaMalloc((void **)&d_vals, bytes) != cudaSuccess ||
        cudaMalloc((void **)&d_partials, (size_t)grid * sizeof(det127_t)) != cudaSuccess ||
        cudaMalloc((void **)&d_out, sizeof(det127_t)) != cudaSuccess ||
        cudaMalloc((void **)&d_ov, sizeof(uint32_t)) != cudaSuccess ||
        cudaEventCreate(&ev_e2e_start) != cudaSuccess ||
        cudaEventCreate(&ev_e2e_stop) != cudaSuccess ||
        cudaEventCreate(&ev_k_start) != cudaSuccess ||
        cudaEventCreate(&ev_k_stop) != cudaSuccess) {
        status = DET127_ERR_CUDA_RUNTIME;
        goto cleanup;
    }

    /* Measure single-shot end-to-end H2D + kernel + D2H honestly */
    if (cudaEventRecord(ev_e2e_start) != cudaSuccess ||
        cudaMemcpy(d_vals, host_vals, bytes, cudaMemcpyHostToDevice) != cudaSuccess) {
        status = DET127_ERR_CUDA_RUNTIME;
        goto cleanup;
    }
    det127_reduce_i64_stage1_kernel<<<grid, DET127_THREADS>>>(d_vals, n, d_partials);
    det127_reduce_stage2_kernel<<<1, DET127_THREADS>>>(d_partials, NULL, grid, d_out, d_ov);

    if (cudaMemcpy(&h_out, d_out, sizeof(det127_t), cudaMemcpyDeviceToHost) != cudaSuccess ||
        cudaMemcpy(&h_ov, d_ov, sizeof(uint32_t), cudaMemcpyDeviceToHost) != cudaSuccess ||
        cudaEventRecord(ev_e2e_stop) != cudaSuccess ||
        cudaEventSynchronize(ev_e2e_stop) != cudaSuccess) {
        status = DET127_ERR_CUDA_RUNTIME;
        goto cleanup;
    }
    if (e2e_ms_out != NULL) {
        float ms = 0.0f;
        cudaEventElapsedTime(&ms, ev_e2e_start, ev_e2e_stop);
        *e2e_ms_out = (double)ms;
    }

    /* Warmup + averaged resident kernel timing */
    for (int w = 0; w < warmup_iters; ++w) {
        det127_reduce_i64_stage1_kernel<<<grid, DET127_THREADS>>>(d_vals, n, d_partials);
        det127_reduce_stage2_kernel<<<1, DET127_THREADS>>>(d_partials, NULL, grid, d_out, d_ov);
    }
    if (cudaDeviceSynchronize() != cudaSuccess) {
        status = DET127_ERR_CUDA_RUNTIME;
        goto cleanup;
    }

    if (cudaEventRecord(ev_k_start) != cudaSuccess) {
        status = DET127_ERR_CUDA_RUNTIME;
        goto cleanup;
    }
    for (int b = 0; b < bench_iters; ++b) {
        det127_reduce_i64_stage1_kernel<<<grid, DET127_THREADS>>>(d_vals, n, d_partials);
        det127_reduce_stage2_kernel<<<1, DET127_THREADS>>>(d_partials, NULL, grid, d_out, d_ov);
    }
    if (cudaEventRecord(ev_k_stop) != cudaSuccess ||
        cudaEventSynchronize(ev_k_stop) != cudaSuccess ||
        cudaMemcpy(&h_out, d_out, sizeof(det127_t), cudaMemcpyDeviceToHost) != cudaSuccess ||
        cudaMemcpy(&h_ov, d_ov, sizeof(uint32_t), cudaMemcpyDeviceToHost) != cudaSuccess) {
        status = DET127_ERR_CUDA_RUNTIME;
        goto cleanup;
    }
    if (kernel_ms_out != NULL) {
        float ms = 0.0f;
        cudaEventElapsedTime(&ms, ev_k_start, ev_k_stop);
        *kernel_ms_out = (double)ms / (double)bench_iters;
    }

    if (h_ov != 0U) {
        status = DET127_ERR_OVERFLOW;
        goto cleanup;
    }
    *out = h_out;

cleanup:
    if (ev_k_stop) cudaEventDestroy(ev_k_stop);
    if (ev_k_start) cudaEventDestroy(ev_k_start);
    if (ev_e2e_stop) cudaEventDestroy(ev_e2e_stop);
    if (ev_e2e_start) cudaEventDestroy(ev_e2e_start);
    if (d_ov) cudaFree(d_ov);
    if (d_out) cudaFree(d_out);
    if (d_partials) cudaFree(d_partials);
    if (d_vals) cudaFree(d_vals);
    return status;
}

extern "C" int det127_reduce_pair_cuda(
    const det127_t *host_vals,
    size_t n,
    det127_t *out,
    double *kernel_ms_out,
    double *e2e_ms_out
) {
    if (host_vals == NULL || out == NULL) {
        return DET127_ERR_NULL_PTR;
    }
    if (n == 0U) {
        return DET127_ERR_ZERO_LEN;
    }
    if (n > (SIZE_MAX / sizeof(det127_t))) {
        return DET127_ERR_OVERFLOW;
    }
    if (((uintptr_t)host_vals % alignof(det127_t)) != 0U) {
        return DET127_ERR_MISALIGNED;
    }
    if (!det127_cuda_available()) {
        return DET127_ERR_CUDA_UNAVAIL;
    }

    det127_t *d_vals = NULL;
    det127_t *d_partials = NULL;
    uint32_t *d_block_ov = NULL;
    det127_t *d_out = NULL;
    uint32_t *d_ov = NULL;
    cudaEvent_t ev0 = NULL, ev1 = NULL, ev2 = NULL;
    det127_t h_out = { 0ULL, 0LL };
    uint32_t h_ov = 0U;
    int status = DET127_OK;

    size_t bytes = n * sizeof(det127_t);
    int grid = (int)((n + (size_t)DET127_THREADS - 1U) / (size_t)DET127_THREADS);
    if (grid > DET127_MAX_BLOCKS) {
        grid = DET127_MAX_BLOCKS;
    }
    if (grid < 1) {
        grid = 1;
    }

    if (cudaMalloc((void **)&d_vals, bytes) != cudaSuccess ||
        cudaMalloc((void **)&d_partials, (size_t)grid * sizeof(det127_t)) != cudaSuccess ||
        cudaMalloc((void **)&d_block_ov, (size_t)grid * sizeof(uint32_t)) != cudaSuccess ||
        cudaMalloc((void **)&d_out, sizeof(det127_t)) != cudaSuccess ||
        cudaMalloc((void **)&d_ov, sizeof(uint32_t)) != cudaSuccess ||
        cudaEventCreate(&ev0) != cudaSuccess ||
        cudaEventCreate(&ev1) != cudaSuccess ||
        cudaEventCreate(&ev2) != cudaSuccess) {
        status = DET127_ERR_CUDA_RUNTIME;
        goto cleanup;
    }

    if (cudaEventRecord(ev0) != cudaSuccess ||
        cudaMemcpy(d_vals, host_vals, bytes, cudaMemcpyHostToDevice) != cudaSuccess ||
        cudaEventRecord(ev1) != cudaSuccess) {
        status = DET127_ERR_CUDA_RUNTIME;
        goto cleanup;
    }
    det127_reduce_pair_stage1_kernel<<<grid, DET127_THREADS>>>(d_vals, n, d_partials, d_block_ov);
    det127_reduce_stage2_kernel<<<1, DET127_THREADS>>>(d_partials, d_block_ov, grid, d_out, d_ov);

    if (cudaEventRecord(ev2) != cudaSuccess ||
        cudaMemcpy(&h_out, d_out, sizeof(det127_t), cudaMemcpyDeviceToHost) != cudaSuccess ||
        cudaMemcpy(&h_ov, d_ov, sizeof(uint32_t), cudaMemcpyDeviceToHost) != cudaSuccess ||
        cudaEventSynchronize(ev2) != cudaSuccess) {
        status = DET127_ERR_CUDA_RUNTIME;
        goto cleanup;
    }
    if (kernel_ms_out != NULL) {
        float kms = 0.0f;
        cudaEventElapsedTime(&kms, ev1, ev2);
        *kernel_ms_out = (double)kms;
    }
    if (e2e_ms_out != NULL) {
        float ems = 0.0f;
        cudaEventElapsedTime(&ems, ev0, ev2);
        *e2e_ms_out = (double)ems;
    }

    if (h_ov != 0U) {
        status = DET127_ERR_OVERFLOW;
        goto cleanup;
    }
    *out = h_out;

cleanup:
    if (ev2) cudaEventDestroy(ev2);
    if (ev1) cudaEventDestroy(ev1);
    if (ev0) cudaEventDestroy(ev0);
    if (d_ov) cudaFree(d_ov);
    if (d_out) cudaFree(d_out);
    if (d_block_ov) cudaFree(d_block_ov);
    if (d_partials) cudaFree(d_partials);
    if (d_vals) cudaFree(d_vals);
    return status;
}
