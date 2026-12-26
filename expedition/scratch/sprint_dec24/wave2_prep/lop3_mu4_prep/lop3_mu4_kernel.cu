#include <cuda_bf16.h>
#include <cuda_fp16.h>
#include <cuda_runtime.h>
#include <cstddef>
#include <cstdint>

struct PhasePlanes {
    uint32_t pulses, a, b, observed, expected;
};

struct Quad4 {
    int32_t n0, n1, n2, n3, i, q, total, power, missing, unexpected;
};

struct ByteQuad {
    uint8_t n0, n1, n2, n3, power;
};

__device__ __constant__ unsigned short squares[33] = {
    0, 1, 4, 9, 16, 25, 36, 49, 64, 81, 100, 121, 144, 169, 196, 225,
    256, 289, 324, 361, 400, 441, 484, 529, 576, 625, 676, 729, 784, 841,
    900, 961, 1024
};

template <unsigned Lut>
__device__ __forceinline__ uint32_t lop3(uint32_t mask, uint32_t a, uint32_t b) {
    uint32_t result;
    asm("lop3.b32 %0, %1, %2, %3, %4;"
        : "=r"(result) : "r"(mask), "r"(a), "r"(b), "n"(Lut));
    return result;
}

extern "C" __global__ void lop3_mu4_planes(
    const PhasePlanes* in, Quad4* out, size_t count
) {
    for (size_t idx = size_t(blockIdx.x) * blockDim.x + threadIdx.x;
         idx < count; idx += size_t(gridDim.x) * blockDim.x) {
        const PhasePlanes w = in[idx];
        const uint32_t mask = w.pulses & w.observed & w.expected;
        const int n0 = __popc(lop3<0x10>(mask, w.a, w.b));
        const int n1 = __popc(lop3<0x20>(mask, w.a, w.b));
        const int n2 = __popc(lop3<0x80>(mask, w.a, w.b));
        const int n3 = __popc(lop3<0x40>(mask, w.a, w.b));
        const int i = n0 - n2;
        const int q = n1 - n3;
        const bool missing = (w.expected & ~w.observed) != 0;
        const bool unexpected = (((w.observed | w.pulses) & ~w.expected) |
                                 (w.pulses & ~w.observed)) != 0;
        out[idx] = {n0, n1, n2, n3, i, q, n0 + n1 + n2 + n3,
                    squares[abs(i)] + squares[abs(q)], missing, unexpected};
    }
}

// TBR-8 complete bytes only, low bit first and phase zero at bit zero.
// table[256] is initialized before use from the independent CPU byte reference.
extern "C" __global__ void lop3_mu4_bytes(
    const uint8_t* in, const ByteQuad* table, Quad4* out, size_t count
) {
    for (size_t idx = size_t(blockIdx.x) * blockDim.x + threadIdx.x;
         idx < count; idx += size_t(gridDim.x) * blockDim.x) {
        const ByteQuad r = table[in[idx]];
        out[idx] = {r.n0, r.n1, r.n2, r.n3, int(r.n0) - r.n2, int(r.n1) - r.n3,
                    r.n0 + r.n1 + r.n2 + r.n3, r.power, 0, 0};
    }
}

__device__ __forceinline__ float relu2_value(
    const __nv_bfloat16* up, int row, int k, int K, bool square
) {
    const float x = __bfloat162float(up[size_t(row) * K + k]);
    return square ? (x > 0.0f ? __fmul_rn(x, x) : 0.0f) : x;
}

// Launch count and scatter with the same grid and a 32-aligned block size.
// Block grid must cover K, and all launched warps have a slot in counts.
extern "C" __global__ void relu2_count_warps_bf16(
    const __nv_bfloat16* up, int32_t* counts, int M, int K, bool square
) {
    const int k = int(blockIdx.x * blockDim.x + threadIdx.x);
    bool active = false;
    if (k < K) {
        for (int row = 0; row < M; ++row) {
            active |= (relu2_value(up, row, k, K, square) != 0.0f);
        }
    }
    const unsigned mask = __ballot_sync(0xffffffffu, active);
    if ((threadIdx.x & 31) == 0) {
        counts[k / 32] = __popc(mask);
    }
}

// One thread suffices for the draft. A parallel exclusive scan can replace it.
extern "C" __global__ void relu2_prefix_warps(
    const int32_t* counts, int32_t* offsets, int32_t* nnz, int warps
) {
    if (blockIdx.x == 0 && threadIdx.x == 0) {
        int sum = 0;
        for (int warp = 0; warp < warps; ++warp) {
            offsets[warp] = sum;
            sum += counts[warp];
        }
        *nnz = sum;
    }
}

// active_vals is [K, stride], where stride >= M (BM in the PR #43 ABI).
extern "C" __global__ void relu2_scatter_bf16(
    const __nv_bfloat16* up, const int32_t* offsets, int32_t* active_idx,
    float* active_vals, int M, int K, int stride, bool square
) {
    const int k = int(blockIdx.x * blockDim.x + threadIdx.x);
    const int lane = threadIdx.x & 31;
    bool active = false;
    if (k < K) {
        for (int row = 0; row < M; ++row) {
            active |= (relu2_value(up, row, k, K, square) != 0.0f);
        }
    }
    const unsigned mask = __ballot_sync(0xffffffffu, active);
    if (active) {
        const int dst = offsets[k / 32] + __popc(mask & ((1u << lane) - 1u));
        active_idx[dst] = k;
        for (int row = 0; row < M; ++row) {
            active_vals[size_t(dst) * stride + row] = relu2_value(up, row, k, K, square);
        }
    }
}

// One thread per output, ascending original k, skip per-row zero entries.
// PR #43 layout: W8 [K,N] signed, W4 [K,N/2] zp=8 (N even), FP16 scales
// [ceil(K/128),N]. Finite inputs with finite FP32 intermediates are required.
// The single RNE BF16 store follows the FP32 FMA chain. No inter-warp ordering.
extern "C" __global__ void relu2_down_fixed_bf16(
    const int32_t* active_idx, const float* active_vals, const int32_t* nnz,
    const void* qweight_col, const __half* scales, __nv_bfloat16* out,
    int M, int N, int stride, bool w8
) {
    for (size_t idx = size_t(blockIdx.x) * blockDim.x + threadIdx.x;
         idx < size_t(M) * N; idx += size_t(gridDim.x) * blockDim.x) {
        const int row = int(idx / N);
        const int col = int(idx % N);
        float acc = 0.0f;
        for (int c = 0; c < *nnz; ++c) {
            const float x = active_vals[size_t(c) * stride + row];
            if (x == 0.0f) continue;
            const int k = active_idx[c];
            int code;
            if (w8) {
                code = static_cast<const int8_t*>(qweight_col)[size_t(k) * N + col];
            } else {
                const uint8_t pair = static_cast<const uint8_t*>(qweight_col)[size_t(k) * (N / 2) + col / 2];
                code = int((pair >> (4 * (col & 1))) & 15u) - 8;
            }
            const float weight = __fmul_rn(float(code), __half2float(scales[size_t(k / 128) * N + col]));
            acc = __fmaf_rn(weight, x, acc);
        }
        out[idx] = __float2bfloat16_rn(acc);
    }
}

#ifdef WAVE2_SMOKE
#include <array>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

static void check_cuda(cudaError_t status) {
    if (status != cudaSuccess) throw std::runtime_error(cudaGetErrorString(status));
}

// The standalone smoke process owns these buffers for its full lifetime.
template <typename T>
class DeviceBuffer {
public:
    explicit DeviceBuffer(size_t count) {
        check_cuda(cudaMalloc(&ptr, count * sizeof(T)));
    }
    ~DeviceBuffer() { cudaFree(ptr); }
    DeviceBuffer(const DeviceBuffer&) = delete;
    DeviceBuffer& operator=(const DeviceBuffer&) = delete;
    void upload(const T* src, size_t count) {
        check_cuda(cudaMemcpy(ptr, src, count * sizeof(T), cudaMemcpyHostToDevice));
    }
    void download(T* dst, size_t count) {
        check_cuda(cudaMemcpy(dst, ptr, count * sizeof(T), cudaMemcpyDeviceToHost));
    }
    T* ptr = nullptr;
};

static void read_quad(std::istream& file, std::array<int, 10>& r) {
    for (int& value : r) file >> value;
}

static void compare_quad(const Quad4& r, const std::array<int, 10>& expected, size_t index) {
    const std::array<int, 10> actual = {r.n0, r.n1, r.n2, r.n3, r.i, r.q,
                                        r.total, r.power, r.missing, r.unexpected};
    if (actual != expected) throw std::runtime_error("quadrature mismatch at " + std::to_string(index));
}

static void smoke_relu2(const std::array<unsigned, 4>& gold) {
    constexpr int M = 2, K = 159, N = 2, stride = 4, threads = 64, blocks = 3;
    constexpr int warps = threads * blocks / 32;
    std::array<__nv_bfloat16, M * K> up;
    for (auto& x : up) x = __float2bfloat16_rn(0.0f);
    up[0] = up[64] = __float2bfloat16_rn(8192.0f);
    up[32] = __float2bfloat16_rn(1.0f);
    up[K + 1] = __float2bfloat16_rn(3.0f);
    up[K + 35] = __float2bfloat16_rn(-2.0f);
    up[2 * K - 1] = __float2bfloat16_rn(2.0f);
    std::array<int8_t, K * N> w8{};
    w8[0] = w8[32 * N] = 1;
    w8[64 * N] = -1;
    w8[N] = -2;
    w8[N + 1] = w8[(K - 1) * N + 1] = 1;
    std::array<uint8_t, K> w4;
    for (int k = 0; k < K; ++k) w4[k] = uint8_t((w8[k*N] + 8) | ((w8[k*N+1] + 8) << 4));
    const std::array<__half, 4> scales = {
        __float2half(1.0f), __float2half(1.0f), __float2half(1.0f), __float2half(0.5f)
    };

    DeviceBuffer<__nv_bfloat16> d_up(M*K), d_out(M*N);
    DeviceBuffer<int8_t> d_w8(K*N);
    DeviceBuffer<uint8_t> d_w4(K);
    DeviceBuffer<__half> d_scales(scales.size());
    DeviceBuffer<int32_t> counts(warps), offsets(warps), active_idx(K), nnz(1);
    DeviceBuffer<float> vals(K*stride);
    d_up.upload(up.data(), up.size());
    d_w4.upload(w4.data(), w4.size());
    d_w8.upload(w8.data(), w8.size());
    d_scales.upload(scales.data(), scales.size());
    for (int repeat = 0; repeat < 20; ++repeat) {
        relu2_count_warps_bf16<<<blocks, threads>>>(d_up.ptr, counts.ptr, M, K, true);
        relu2_prefix_warps<<<1, 1>>>(counts.ptr, offsets.ptr, nnz.ptr, warps);
        relu2_scatter_bf16<<<blocks, threads>>>(d_up.ptr, offsets.ptr, active_idx.ptr, vals.ptr, M, K, stride, true);
        check_cuda(cudaGetLastError());
        int32_t count = 0;
        std::array<int32_t, 5> idx;
        nnz.download(&count, 1);
        active_idx.download(idx.data(), idx.size());
        if (count != int(idx.size()) || idx != std::array<int32_t, 5>{0, 1, 32, 64, K - 1}) {
            throw std::runtime_error("relu2 compaction mismatch");
        }
        for (bool use_w8 : {false, true}) {
            const void* weights = use_w8 ? static_cast<const void*>(d_w8.ptr) : d_w4.ptr;
            relu2_down_fixed_bf16<<<1, 32>>>(active_idx.ptr, vals.ptr, nnz.ptr, weights,
                                            d_scales.ptr, d_out.ptr, M, N, stride, use_w8);
            check_cuda(cudaGetLastError());
            std::array<__nv_bfloat16, M*N> output;
            d_out.download(output.data(), output.size());
            for (size_t j = 0; j < output.size(); ++j) {
                if (__bfloat16_as_ushort(output[j]) != gold[j]) {
                    throw std::runtime_error("relu2 BF16 mismatch at " + std::to_string(j));
                }
            }
        }
    }
}

int main(int argc, char** argv) {
    try {
        if (argc != 2) throw std::runtime_error("usage: wave2_smoke fixture.txt");
        std::ifstream file(argv[1]);
        size_t count = 0;
        file >> count;
        if (!file || !count || count > 1000000) throw std::runtime_error("invalid fixture length");
        std::vector<PhasePlanes> in(count);
        std::vector<std::array<int, 10>> expected(count), bytes_expected(256);
        std::vector<Quad4> result(count > 256 ? count : 256);
        for (size_t idx = 0; idx < count; ++idx) {
            auto& w = in[idx];
            file >> w.pulses >> w.a >> w.b >> w.observed >> w.expected;
            read_quad(file, expected[idx]);
        }
        std::array<uint8_t, 256> bytes;
        std::array<ByteQuad, 256> table;
        for (size_t b = 0; b < bytes.size(); ++b) {
            bytes[b] = uint8_t(b);
            auto& x = bytes_expected[b];
            read_quad(file, x);
            table[b] = {uint8_t(x[0]), uint8_t(x[1]), uint8_t(x[2]), uint8_t(x[3]), uint8_t(x[7])};
        }
        std::array<unsigned, 4> gold;
        for (auto& value : gold) file >> value;
        if (!file) throw std::runtime_error("incomplete or malformed fixture");

        DeviceBuffer<PhasePlanes> planes(count);
        DeviceBuffer<Quad4> out(result.size());
        DeviceBuffer<ByteQuad> d_table(table.size());
        DeviceBuffer<uint8_t> d_bytes(bytes.size());
        planes.upload(in.data(), count);
        lop3_mu4_planes<<<unsigned((count + 127) / 128), 128>>>(planes.ptr, out.ptr, count);
        check_cuda(cudaGetLastError());
        out.download(result.data(), count);
        for (size_t idx = 0; idx < count; ++idx) compare_quad(result[idx], expected[idx], idx);
        d_bytes.upload(bytes.data(), bytes.size());
        d_table.upload(table.data(), table.size());
        lop3_mu4_bytes<<<2, 128>>>(d_bytes.ptr, d_table.ptr, out.ptr, bytes.size());
        check_cuda(cudaGetLastError());
        out.download(result.data(), bytes.size());
        for (size_t b = 0; b < bytes.size(); ++b) compare_quad(result[b], bytes_expected[b], b);
        smoke_relu2(gold);
        std::cout << "PASS " << count << " planes, 256 bytes, W4/W8 ReLU2 x20\n";
        return 0;
    } catch (const std::exception& err) {
        std::cerr << err.what() << '\n';
        return 1;
    }
}
#endif
