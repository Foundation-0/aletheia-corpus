// Bare-metal sm_86 Inference & Benchmark Harness for Track S193 (EXP-Q90: Gemma-4-E4B-it).
// Strictly bare-metal CUDA: zero Python, PyTorch, transformers, cuBLAS, or dynamic decode allocs.

#include "s193_e4b_arena.hpp"
#include "s193_e4b_kernels_sm86.cu"

#include <algorithm>
#include <array>
#include <cerrno>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <fstream>
#include <limits>
#include <sstream>
#include <string>
#include <sys/stat.h>
#include <unistd.h>
#include <vector>

#define CUDA_CHECK(expr)                                                                     \
    do {                                                                                     \
        cudaError_t err__ = (expr);                                                          \
        if (err__ != cudaSuccess) {                                                          \
            std::fprintf(stderr, "CUDA error at %s:%d: %s\n", __FILE__, __LINE__,            \
                         cudaGetErrorString(err__));                                         \
            std::exit(1);                                                                    \
        }                                                                                    \
    } while (0)

namespace {

using namespace s193;

bool parse_int_strict(const std::string& s, int min_v, int max_v, int& out) {
    if (s.empty()) return false;
    errno = 0;
    char* endptr = nullptr;
    const long v = std::strtol(s.c_str(), &endptr, 10);
    if (errno == ERANGE || endptr == s.c_str() || *endptr != '\0' || v < min_v || v > max_v) return false;
    out = static_cast<int>(v);
    return true;
}

bool parse_float_strict(const std::string& s, float& out) {
    if (s.empty()) return false;
    errno = 0;
    char* endptr = nullptr;
    const float v = std::strtof(s.c_str(), &endptr);
    if (errno == ERANGE || endptr == s.c_str() || *endptr != '\0' || !std::isfinite(v)) return false;
    out = v;
    return true;
}

std::vector<int> parse_csv_ints(const std::string& s, int max_val = static_cast<int>(GEMMA4_VOCAB_SIZE) - 1) {
    std::vector<int> out;
    std::stringstream ss(s);
    std::string tok;
    while (std::getline(ss, tok, ',')) {
        if (!tok.empty()) {
            int val = 0;
            if (!parse_int_strict(tok, 0, max_val, val)) {
                std::fprintf(stderr, "Invalid integer in CSV arg: %s\n", tok.c_str());
                std::exit(2);
            }
            out.push_back(val);
        }
    }
    return out;
}

uint32_t float_to_bits(float v) {
    uint32_t u = 0;
    std::memcpy(&u, &v, 4);
    return u;
}

int open_regular_nofollow_fd(const std::string& path, uint64_t& out_size) {
    const int fd = ::open(path.c_str(), O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC);
    if (fd < 0) {
        std::fprintf(stderr, "Failed to open regular file (nofollow/nonblock) %s: errno=%d (%s)\n",
                     path.c_str(), errno, std::strerror(errno));
        return -1;
    }
    struct stat st{};
    if (::fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_size < 0) {
        std::fprintf(stderr, "Rejected non-regular file or fstat failure: %s\n", path.c_str());
        ::close(fd);
        return -1;
    }
    out_size = static_cast<uint64_t>(st.st_size);
    return fd;
}

bool read_exact_fd(int fd, void* dst, size_t nbytes, uint32_t* crc_acc = nullptr) {
    auto* out = reinterpret_cast<uint8_t*>(dst);
    size_t done = 0u;
    constexpr size_t kChunkMax = 4ULL * 1024ULL * 1024ULL;
    while (done < nbytes) {
        const size_t req = std::min(nbytes - done, kChunkMax);
        const ssize_t got = ::read(fd, out + done, req);
        if (got < 0) {
            if (errno == EINTR) continue;
            return false;
        }
        if (got == 0) return false;
        if (crc_acc != nullptr) *crc_acc = crc32_ieee_stream(*crc_acc, out + done, static_cast<size_t>(got));
        done += static_cast<size_t>(got);
    }
    return true;
}

bool skip_exact_fd_crc(int fd, size_t nbytes, uint32_t& crc_acc) {
    std::vector<uint8_t> scratch(std::min<size_t>(nbytes, 4ULL * 1024ULL * 1024ULL));
    size_t rem = nbytes;
    while (rem > 0u) {
        const size_t req = std::min(rem, scratch.size());
        if (!read_exact_fd(fd, scratch.data(), req, &crc_acc)) return false;
        rem -= req;
    }
    return true;
}

bool mul_u64_safe(uint64_t a, uint64_t b, uint64_t& out) {
    if (a != 0ULL && b > std::numeric_limits<uint64_t>::max() / a) return false;
    out = a * b;
    return true;
}

bool add_u64_safe(uint64_t a, uint64_t b, uint64_t& out) {
    if (b > std::numeric_limits<uint64_t>::max() - a) return false;
    out = a + b;
    return true;
}

int run_cpu_selftest() {
    float arr[128];
    for (int i = 0; i < 128; ++i) arr[i] = std::sin(0.17f * float(i + 1)) * 3.5f;
    std::array<float, 128> t1{}, t2{};
    std::memcpy(t1.data(), arr, sizeof(arr));
    std::memcpy(t2.data(), arr, sizeof(arr));
    const float r1 = tree_reduce_128_cpu(t1);
    const float r2 = tree_reduce_128_cpu(t2);
    if (float_to_bits(r1) != float_to_bits(r2) || !std::isfinite(r1)) {
        std::fprintf(stderr, "FAIL: CPU tree_reduce determinism\n");
        return 1;
    }

    uint64_t seeds[3] = {0x123456789ABCDEF0ULL, 0x76543210FEDCBA98ULL, 0x0F1E2D3C4B5A6978ULL};
    const int sec_bits[3] = {7, 35, 61};
    for (int i = 0; i < 3; ++i) {
        const uint8_t ecc = secded72_encode_cpu(seeds[i]);
        uint64_t clean_w = seeds[i];
        if (secded72_decode_heal_cpu(clean_w, ecc) != 0 || clean_w != seeds[i]) return 1;
        uint64_t sec_w = seeds[i] ^ (1ULL << sec_bits[i]);
        if (secded72_decode_heal_cpu(sec_w, ecc) != 1 || sec_w != seeds[i]) return 1;
        uint64_t ded_w = seeds[i] ^ (1ULL << 5) ^ (1ULL << 52);
        if (secded72_decode_heal_cpu(ded_w, ecc) != 2) return 1;
    }

    // Sloane Had.16.3 exact roundtrip & dot invariance
    float w16[16], x16[16], wr[16], xr[16], wrec[16];
    for (int i = 0; i < 16; ++i) {
        w16[i] = std::sin(0.23f * float(i + 1));
        x16[i] = std::cos(0.31f * float(i + 1));
    }
    had16_3_row_mul_cpu(w16, wr);
    had16_3_row_mul_cpu(x16, xr);
    had16_3_col_mul_cpu(wr, wrec);
    double dot_orig = 0.0, dot_rot = 0.0, max_rec_err = 0.0;
    for (int i = 0; i < 16; ++i) {
        dot_orig += double(w16[i]) * double(x16[i]);
        dot_rot += double(wr[i]) * double(xr[i]);
        max_rec_err = std::max(max_rec_err, std::fabs(double(wrec[i]) - double(w16[i])));
    }
    if (max_rec_err > 1e-6 || std::fabs(dot_orig - dot_rot) > 1e-6) {
        std::fprintf(stderr, "FAIL: Had.16.3 invariance err=%.3e dot_err=%.3e\n", max_rec_err, std::fabs(dot_orig - dot_rot));
        return 1;
    }

    // 8x8 Woodbury-Cayley inverse
    float M[64], Minv[64];
    for (int r = 0; r < 8; ++r) for (int c = 0; c < 8; ++c) M[r * 8 + c] = (r == c ? 1.0f : 0.0f) + 0.08f * std::sin(float(r * 7 + c * 3 + 1));
    if (!invert_8x8_cpu(M, Minv)) return 1;
    double max_id_err = 0.0;
    for (int r = 0; r < 8; ++r) for (int c = 0; c < 8; ++c) {
        double s = 0.0;
        for (int k = 0; k < 8; ++k) s += double(M[r * 8 + k]) * double(Minv[k * 8 + c]);
        max_id_err = std::max(max_id_err, std::fabs(s - (r == c ? 1.0 : 0.0)));
    }
    if (max_id_err > 1e-6) return 1;

    // IRIS watchdog check (non-fatal SEC excluded from CRC)
    std::vector<float> iv(GEMMA4_HIDDEN_SIZE, 0.0f);
    for (uint32_t d = 0; d < GEMMA4_HIDDEN_SIZE; ++d) iv[d] = std::sin(0.09f * float(d + 1));
    const uint64_t h0 = iris_hash_host_cpu(iv.data(), 1, GEMMA4_HIDDEN_SIZE);
    const uint64_t st0 = iris_advance_state_cpu(0ULL, h0, 0u, 0u, 0u, 0u);
    const uint64_t st_sec = iris_advance_state_cpu(0ULL, h0, 3u, 0u, 0u, 0u);
    const uint32_t crc0 = iris_crc32_fold_cpu(st0);
    HoloSphereRazorCanary64 can{};
    can.iris_state = st0; can.iris_runtime_crc_u32 = crc0; can.checksum = st0; can.sec_cnt = 3u;
    if (st_sec != st0 || crc0 == 0u ||
        evaluate_canary_watchdog(can, crc0, true) != WatchdogAction::CONTINUE ||
        evaluate_canary_watchdog(can, crc0 ^ 1u, true) != WatchdogAction::SAFE_HALT_DED_ROLLBACK) {
        return 1;
    }

    const uint32_t crc_full = crc32_ieee(iv.data(), 128);
    uint32_t crc_part = crc32_ieee_stream(0u, iv.data(), 50);
    crc_part = crc32_ieee_stream(crc_part, reinterpret_cast<const uint8_t*>(iv.data()) + 50, 78);
    if (crc_full != crc_part) return 1;

    const double mib_128k = double(kArena128K_WithEcc72_Bytes) / (1024.0 * 1024.0);
    std::printf("CPU_SELFTEST_PASS tree_bits=0x%08x had163_err=%.3e wb_err=%.3e arena128k_mib=%.2f iris_crc=0x%08x crc32=0x%08x\n",
                float_to_bits(r1), max_rec_err, max_id_err, mib_128k, crc0, crc_full);
    return 0;
}

struct SelftestFaultSummary {
    int b1_sec_pass = 0;
    int b16_sec_pass = 0;
    int ecc_sec_pass = 0;
    int ded_rollback_pass = 0;
    int iris_pass = 0;
    bool last_syndrome_nonzero = false;
};

int run_gpu_selftest(double& out_bidir_gbps, double& out_copy_gbps, SelftestFaultSummary* out_faults = nullptr) {
    // 1. 0-ULP tree_reduce parity
    float h_in[128];
    for (int i = 0; i < 128; ++i) h_in[i] = std::sin(0.37f * float(i + 1)) * 7.25f;
    std::array<float, 128> tile{};
    std::memcpy(tile.data(), h_in, sizeof(h_in));
    const float cpu_sum = tree_reduce_128_cpu(tile);
    float *d_in = nullptr, *d_out = nullptr;
    CUDA_CHECK(cudaMalloc(&d_in, sizeof(h_in)));
    CUDA_CHECK(cudaMalloc(&d_out, sizeof(float)));
    CUDA_CHECK(cudaMemcpy(d_in, h_in, sizeof(h_in), cudaMemcpyHostToDevice));
    tree_reduce_probe_sm86<<<1, 128>>>(d_in, d_out);
    CUDA_CHECK(cudaDeviceSynchronize());
    float gpu_sum = 0.0f;
    CUDA_CHECK(cudaMemcpy(&gpu_sum, d_out, sizeof(float), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaFree(d_in)); CUDA_CHECK(cudaFree(d_out));
    const uint32_t ulp = (float_to_bits(cpu_sum) >= float_to_bits(gpu_sum))
        ? (float_to_bits(cpu_sum) - float_to_bits(gpu_sum))
        : (float_to_bits(gpu_sum) - float_to_bits(cpu_sum));

    // 2. Had.16.3 GPU warp kernel roundtrip & dot invariance
    std::vector<float> hw(32, 0.0f), hx(32, 0.0f), hwr_cpu(32, 0.0f), hwc_cpu(32, 0.0f);
    for (int i = 0; i < 32; ++i) hw[i] = std::sin(0.19f * float(i + 1));
    had16_3_row_mul_cpu(hw.data(), hwr_cpu.data());
    had16_3_row_mul_cpu(hw.data() + 16, hwr_cpu.data() + 16);
    had16_3_col_mul_cpu(hw.data(), hwc_cpu.data());
    had16_3_col_mul_cpu(hw.data() + 16, hwc_cpu.data() + 16);
    float *dw = nullptr, *dor = nullptr, *doc = nullptr;
    CUDA_CHECK(cudaMalloc(&dw, 32 * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&dor, 32 * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&doc, 32 * sizeof(float)));
    CUDA_CHECK(cudaMemcpy(dw, hw.data(), 32 * sizeof(float), cudaMemcpyHostToDevice));
    had163_probe_sm86<<<1, 32>>>(dw, dor, doc);
    CUDA_CHECK(cudaDeviceSynchronize());
    std::vector<float> gor(32), goc(32);
    CUDA_CHECK(cudaMemcpy(gor.data(), dor, 32 * sizeof(float), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(goc.data(), doc, 32 * sizeof(float), cudaMemcpyDeviceToHost));
    double had_gpu_err = 0.0;
    for (int i = 0; i < 32; ++i) {
        had_gpu_err = std::max(had_gpu_err, std::fabs(double(gor[i]) - double(hwr_cpu[i])));
        had_gpu_err = std::max(had_gpu_err, std::fabs(double(goc[i]) - double(hwc_cpu[i])));
    }
    CUDA_CHECK(cudaFree(dw)); CUDA_CHECK(cudaFree(dor)); CUDA_CHECK(cudaFree(doc));

    // 3. Hoisted Woodbury 8x8 GPU inv8 parity
    float hM[64], hInvCpu[64], hInvGpu[64], *dM = nullptr, *dInv = nullptr;
    for (int r = 0; r < 8; ++r) for (int c = 0; c < 8; ++c) hM[r * 8 + c] = (r == c ? 1.0f : 0.0f) + 0.09f * std::cos(float(r * 5 + c * 7 + 1));
    invert_8x8_cpu(hM, hInvCpu);
    CUDA_CHECK(cudaMalloc(&dM, sizeof(hM)));
    CUDA_CHECK(cudaMalloc(&dInv, sizeof(hInvGpu)));
    CUDA_CHECK(cudaMemcpy(dM, hM, sizeof(hM), cudaMemcpyHostToDevice));
    woodbury_inv8_sm86<<<1, 128>>>(dM, dInv);
    CUDA_CHECK(cudaDeviceSynchronize());
    CUDA_CHECK(cudaMemcpy(hInvGpu, dInv, sizeof(hInvGpu), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaFree(dM)); CUDA_CHECK(cudaFree(dInv));
    double wb_err = 0.0;
    for (int i = 0; i < 64; ++i) wb_err = std::max(wb_err, std::fabs(double(hInvCpu[i]) - double(hInvGpu[i])));

    // 4. SECDED(72,64) 3/3 SEC + 1/1 ECC-SEC + 3/3 DED + 1/1 IRIS golden-mismatch traps
    constexpr int M = 64, K = 128, N_GRP = K / 32;
    std::vector<int4> hx_hm(N_GRP * 4);
    std::vector<int2> hx_lo(N_GRP * 4);
    std::vector<float> hx_sc(N_GRP, 1.0f / 2064384.0f);
    std::vector<int32_t> hx_sq(N_GRP, 0);
    for (int g = 0; g < N_GRP; ++g) {
        int8_t b_hm[4][4]{};
        for (int j = 0; j < 4; ++j) {
            for (int k = 0; k < 4; ++k) b_hm[j][k] = int8_t(((g + j + k) & 3) + 1);
            int32_t p0 = 0, p1 = 0;
            std::memcpy(&p0, b_hm[j], 4);
            hx_hm[g * 4 + j] = make_int4(p0, p1, 0, 0);
            hx_lo[g * 4 + j] = make_int2(0, 0);
        }
    }
    std::vector<uint4> hw_u4(size_t(M) * N_GRP);
    std::vector<uint32_t> hw_sc(size_t(M) * N_GRP);
    for (size_t i = 0; i < hw_u4.size(); ++i) {
        hw_u4[i] = make_uint4(0x98A7B6C5u ^ uint32_t(i), 0x897A6B5Cu, 0x9A8B7C6Du, 0x8C9DAEB0u);
        const uint64_t c0 = uint64_t(hw_u4[i].x) | (uint64_t(hw_u4[i].y) << 32);
        const uint64_t c1 = uint64_t(hw_u4[i].z) | (uint64_t(hw_u4[i].w) << 32);
        hw_sc[i] = 0x3C00u | (uint32_t(secded72_encode_cpu(c0)) << 16) | (uint32_t(secded72_encode_cpu(c1)) << 24);
    }
    int4* dx_hm = nullptr; int2* dx_lo = nullptr; float* dx_sc = nullptr; int32_t* dx_sq = nullptr;
    uint4* dw_u4 = nullptr; uint32_t* dw_sc = nullptr; float* dy = nullptr; HoloSphereRazorCanary64* d_can = nullptr;
    CUDA_CHECK(cudaMalloc(&dx_hm, hx_hm.size() * sizeof(int4)));
    CUDA_CHECK(cudaMalloc(&dx_lo, hx_lo.size() * sizeof(int2)));
    CUDA_CHECK(cudaMalloc(&dx_sc, hx_sc.size() * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&dx_sq, hx_sq.size() * sizeof(int32_t)));
    CUDA_CHECK(cudaMalloc(&dw_u4, hw_u4.size() * sizeof(uint4)));
    CUDA_CHECK(cudaMalloc(&dw_sc, hw_sc.size() * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&dy, M * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_can, sizeof(HoloSphereRazorCanary64)));
    CUDA_CHECK(cudaMemcpy(dx_hm, hx_hm.data(), hx_hm.size() * sizeof(int4), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(dx_lo, hx_lo.data(), hx_lo.size() * sizeof(int2), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(dx_sc, hx_sc.data(), hx_sc.size() * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(dx_sq, hx_sq.data(), hx_sq.size() * sizeof(int32_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(dw_u4, hw_u4.data(), hw_u4.size() * sizeof(uint4), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(dw_sc, hw_sc.data(), hw_sc.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemset(d_can, 0, sizeof(HoloSphereRazorCanary64)));

    gemv_b1_dp4a22_sm86<8, 1><<<M / 16, 128>>>(dx_hm, dx_lo, dx_sc, dx_sq, dw_u4, dw_sc, dy, d_can, 0.0f, M, K);
    iris_canary_finalize_sm86<<<1, 128>>>(dy, d_can, 1, M);
    CUDA_CHECK(cudaDeviceSynchronize());
    std::vector<float> hy_clean(M);
    HoloSphereRazorCanary64 hcan{};
    CUDA_CHECK(cudaMemcpy(hy_clean.data(), dy, M * sizeof(float), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(&hcan, d_can, sizeof(hcan), cudaMemcpyDeviceToHost));
    const uint32_t clean_crc = hcan.iris_runtime_crc_u32;
    const uint32_t cpu_crc = iris_crc32_fold_cpu(iris_advance_state_cpu(0ULL, iris_hash_host_cpu(hy_clean.data(), 1, M), 0u, 0u, 0u, 0u));
    if (clean_crc != cpu_crc || evaluate_canary_watchdog(hcan, cpu_crc, true) != WatchdogAction::CONTINUE) {
        std::fprintf(stderr, "FAIL: clean IRIS mismatch gpu=0x%08x cpu=0x%08x\n", clean_crc, cpu_crc);
        return 1;
    }

    int sec_pass = 0, b16_sec_pass = 0, ecc_sec_pass = 0, ded_pass = 0, iris_pass = 0;
    bool syn_nonzero = false;
    const int sec_bits[3] = {1, 21, 55};
    for (int t = 0; t < 3; ++t) {
        auto w_bad = hw_u4;
        if (sec_bits[t] < 32) w_bad[t * 4].x ^= (1u << sec_bits[t]);
        else w_bad[t * 4].y ^= (1u << (sec_bits[t] - 32));
        CUDA_CHECK(cudaMemcpy(dw_u4, w_bad.data(), w_bad.size() * sizeof(uint4), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemset(d_can, 0, sizeof(HoloSphereRazorCanary64)));
        gemv_b1_dp4a22_sm86<8, 1><<<M / 16, 128>>>(dx_hm, dx_lo, dx_sc, dx_sq, dw_u4, dw_sc, dy, d_can, 0.0f, M, K);
        iris_canary_finalize_sm86<<<1, 128>>>(dy, d_can, 1, M);
        CUDA_CHECK(cudaDeviceSynchronize());
        std::vector<float> hy_s(M);
        CUDA_CHECK(cudaMemcpy(hy_s.data(), dy, M * sizeof(float), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&hcan, d_can, sizeof(hcan), cudaMemcpyDeviceToHost));
        float md = 0.0f;
        for (int i = 0; i < M; ++i) md = std::max(md, std::fabs(hy_s[i] - hy_clean[i]));
        if (hcan.last_syndrome_u32 != 0u) syn_nonzero = true;
        if (hcan.sec_cnt >= 1u && hcan.ded_cnt == 0u && hcan.poisoned == 0u && hcan.last_syndrome_u32 != 0u &&
            evaluate_canary_watchdog(hcan, clean_crc, true) == WatchdogAction::CONTINUE && md == 0.0f) ++sec_pass;
    }
    // B=16 HMMA all-tile SECDED(72,64) healing test (4 distinct row/group tiles)
    {
        constexpr int B16 = 16;
        std::vector<float> hx_b16_in(size_t(B16) * K);
        for (int b = 0; b < B16; ++b) {
            for (int k = 0; k < K; ++k) hx_b16_in[size_t(b) * K + k] = std::sin(0.07f * float(b + 1) + 0.11f * float(k + 1));
        }
        float* dx_b16_in = nullptr;
        __half *dx_hi_T = nullptr, *dx_lo_T = nullptr;
        float* dy_b16 = nullptr;
        CUDA_CHECK(cudaMalloc(&dx_b16_in, hx_b16_in.size() * sizeof(float)));
        CUDA_CHECK(cudaMalloc(&dx_hi_T, size_t(K) * B16 * sizeof(__half)));
        CUDA_CHECK(cudaMalloc(&dx_lo_T, size_t(K) * B16 * sizeof(__half)));
        CUDA_CHECK(cudaMalloc(&dy_b16, size_t(B16) * M * sizeof(float)));
        CUDA_CHECK(cudaMemcpy(dx_b16_in, hx_b16_in.data(), hx_b16_in.size() * sizeof(float), cudaMemcpyHostToDevice));
        rot_fp16split_b16_coalesced_sm86<1><<<K >> 5, 128>>>(dx_b16_in, dx_hi_T, dx_lo_T, B16, K);
        CUDA_CHECK(cudaMemcpy(dw_u4, hw_u4.data(), hw_u4.size() * sizeof(uint4), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dw_sc, hw_sc.data(), hw_sc.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemset(d_can, 0, sizeof(HoloSphereRazorCanary64)));
        gemm_b16_hmma_64x16_k64_sk_sm86<1><<<M / 64, 128>>>(dx_hi_T, dx_lo_T, dw_u4, dw_sc, dy_b16, d_can, 0.0f, B16, M, K);
        CUDA_CHECK(cudaDeviceSynchronize());
        std::vector<float> hy16_clean(size_t(B16) * M);
        CUDA_CHECK(cudaMemcpy(hy16_clean.data(), dy_b16, hy16_clean.size() * sizeof(float), cudaMemcpyDeviceToHost));

        const int tile_rows[4] = {0, 17, 35, 63};
        const int tile_grps[4] = {0, 1, 2, 3};
        const int tile_bits[4] = {3, 19, 41, 58};
        for (int t = 0; t < 4; ++t) {
            auto w_bad = hw_u4;
            const size_t idx_w = size_t(tile_rows[t]) * N_GRP + size_t(tile_grps[t]);
            if (tile_bits[t] < 32) w_bad[idx_w].x ^= (1u << tile_bits[t]);
            else w_bad[idx_w].z ^= (1u << (tile_bits[t] - 32));
            CUDA_CHECK(cudaMemcpy(dw_u4, w_bad.data(), w_bad.size() * sizeof(uint4), cudaMemcpyHostToDevice));
            CUDA_CHECK(cudaMemset(d_can, 0, sizeof(HoloSphereRazorCanary64)));
            gemm_b16_hmma_64x16_k64_sk_sm86<1><<<M / 64, 128>>>(dx_hi_T, dx_lo_T, dw_u4, dw_sc, dy_b16, d_can, 0.0f, B16, M, K);
            CUDA_CHECK(cudaDeviceSynchronize());
            std::vector<float> hy16_s(hy16_clean.size());
            CUDA_CHECK(cudaMemcpy(hy16_s.data(), dy_b16, hy16_s.size() * sizeof(float), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(&hcan, d_can, sizeof(hcan), cudaMemcpyDeviceToHost));
            float md16 = 0.0f;
            for (size_t i = 0; i < hy16_clean.size(); ++i) md16 = std::max(md16, std::fabs(hy16_s[i] - hy16_clean[i]));
            if (hcan.sec_cnt >= 1u && hcan.ded_cnt == 0u && hcan.poisoned == 0u && md16 == 0.0f) ++b16_sec_pass;
        }
        CUDA_CHECK(cudaFree(dx_b16_in)); CUDA_CHECK(cudaFree(dx_hi_T)); CUDA_CHECK(cudaFree(dx_lo_T)); CUDA_CHECK(cudaFree(dy_b16));
    }
    {
        auto sc_bad = hw_sc;
        sc_bad[0] ^= (1u << 19);
        CUDA_CHECK(cudaMemcpy(dw_u4, hw_u4.data(), hw_u4.size() * sizeof(uint4), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dw_sc, sc_bad.data(), sc_bad.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemset(d_can, 0, sizeof(HoloSphereRazorCanary64)));
        gemv_b1_dp4a22_sm86<8, 1><<<M / 16, 128>>>(dx_hm, dx_lo, dx_sc, dx_sq, dw_u4, dw_sc, dy, d_can, 0.0f, M, K);
        iris_canary_finalize_sm86<<<1, 128>>>(dy, d_can, 1, M);
        CUDA_CHECK(cudaDeviceSynchronize());
        CUDA_CHECK(cudaMemcpy(&hcan, d_can, sizeof(hcan), cudaMemcpyDeviceToHost));
        if (hcan.sec_cnt >= 1u && hcan.ded_cnt == 0u && hcan.poisoned == 0u &&
            evaluate_canary_watchdog(hcan, clean_crc, true) == WatchdogAction::CONTINUE) ++ecc_sec_pass;
    }
    CUDA_CHECK(cudaMemcpy(dw_sc, hw_sc.data(), hw_sc.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
    for (int t = 0; t < 3; ++t) {
        std::vector<float> committed_buf(hy_clean);
        auto w_bad = hw_u4;
        w_bad[t * 4].x ^= 0x00100004u;
        CUDA_CHECK(cudaMemcpy(dw_u4, w_bad.data(), w_bad.size() * sizeof(uint4), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemset(d_can, 0, sizeof(HoloSphereRazorCanary64)));
        gemv_b1_dp4a22_sm86<8, 1><<<M / 16, 128>>>(dx_hm, dx_lo, dx_sc, dx_sq, dw_u4, dw_sc, dy, d_can, 0.0f, M, K);
        iris_canary_finalize_sm86<<<1, 128>>>(dy, d_can, 1, M);
        CUDA_CHECK(cudaDeviceSynchronize());
        CUDA_CHECK(cudaMemcpy(&hcan, d_can, sizeof(hcan), cudaMemcpyDeviceToHost));
        if (hcan.ded_cnt >= 1u && hcan.poisoned == 1u &&
            evaluate_canary_watchdog(hcan, clean_crc, false) == WatchdogAction::SAFE_HALT_DED_ROLLBACK) {
            // Real pre-commit rollback: do NOT overwrite committed_buf; restore clean weight + reset canary + re-run
            CUDA_CHECK(cudaMemcpy(dw_u4, hw_u4.data(), hw_u4.size() * sizeof(uint4), cudaMemcpyHostToDevice));
            CUDA_CHECK(cudaMemset(d_can, 0, sizeof(HoloSphereRazorCanary64)));
            gemv_b1_dp4a22_sm86<8, 1><<<M / 16, 128>>>(dx_hm, dx_lo, dx_sc, dx_sq, dw_u4, dw_sc, dy, d_can, 0.0f, M, K);
            iris_canary_finalize_sm86<<<1, 128>>>(dy, d_can, 1, M);
            CUDA_CHECK(cudaDeviceSynchronize());
            std::vector<float> hy_rec(M);
            CUDA_CHECK(cudaMemcpy(hy_rec.data(), dy, M * sizeof(float), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(&hcan, d_can, sizeof(hcan), cudaMemcpyDeviceToHost));
            float md_rec = 0.0f;
            for (int i = 0; i < M; ++i) md_rec = std::max(md_rec, std::fabs(hy_rec[i] - committed_buf[i]));
            if (hcan.ded_cnt == 0u && hcan.poisoned == 0u &&
                evaluate_canary_watchdog(hcan, clean_crc, true) == WatchdogAction::CONTINUE && md_rec == 0.0f) {
                ++ded_pass;
            }
        }
    }
    {
        CUDA_CHECK(cudaMemcpy(dw_u4, hw_u4.data(), hw_u4.size() * sizeof(uint4), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemset(d_can, 0, sizeof(HoloSphereRazorCanary64)));
        float bad_val = hy_clean[0] + 0.5f;
        CUDA_CHECK(cudaMemcpy(dy, hy_clean.data(), M * sizeof(float), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dy, &bad_val, sizeof(float), cudaMemcpyHostToDevice));
        iris_canary_finalize_sm86<<<1, 128>>>(dy, d_can, 1, M);
        CUDA_CHECK(cudaDeviceSynchronize());
        CUDA_CHECK(cudaMemcpy(&hcan, d_can, sizeof(hcan), cudaMemcpyDeviceToHost));
        if (record_iris_watchdog_result(hcan, clean_crc, true) == WatchdogAction::SAFE_HALT_DED_ROLLBACK &&
            hcan.iris_mismatch_count_u32 == 1u && hcan.poisoned == 1u) ++iris_pass;
    }
    CUDA_CHECK(cudaFree(dx_hm)); CUDA_CHECK(cudaFree(dx_lo)); CUDA_CHECK(cudaFree(dx_sc)); CUDA_CHECK(cudaFree(dx_sq));
    CUDA_CHECK(cudaFree(dw_u4)); CUDA_CHECK(cudaFree(dw_sc)); CUDA_CHECK(cudaFree(dy)); CUDA_CHECK(cudaFree(d_can));

    // 5. D2D stream bandwidth
    constexpr size_t BW_BYTES = 128ULL * 1024ULL * 1024ULL;
    uint8_t *d_s1 = nullptr, *d_s2 = nullptr;
    CUDA_CHECK(cudaMalloc(&d_s1, BW_BYTES));
    CUDA_CHECK(cudaMalloc(&d_s2, BW_BYTES));
    CUDA_CHECK(cudaMemset(d_s1, 0x5A, BW_BYTES));
    cudaEvent_t ev0, ev1; CUDA_CHECK(cudaEventCreate(&ev0)); CUDA_CHECK(cudaEventCreate(&ev1));
    for (int w = 0; w < 3; ++w) CUDA_CHECK(cudaMemcpy(d_s2, d_s1, BW_BYTES, cudaMemcpyDeviceToDevice));
    CUDA_CHECK(cudaEventRecord(ev0));
    for (int r = 0; r < 10; ++r) CUDA_CHECK(cudaMemcpy(d_s2, d_s1, BW_BYTES, cudaMemcpyDeviceToDevice));
    CUDA_CHECK(cudaEventRecord(ev1)); CUDA_CHECK(cudaEventSynchronize(ev1));
    float ms_bw = 0.0f; CUDA_CHECK(cudaEventElapsedTime(&ms_bw, ev0, ev1));
    out_copy_gbps = (double(BW_BYTES) * 10.0) / (double(ms_bw) * 1.0e6);
    out_bidir_gbps = out_copy_gbps * 2.0;
    CUDA_CHECK(cudaEventDestroy(ev0)); CUDA_CHECK(cudaEventDestroy(ev1));
    CUDA_CHECK(cudaFree(d_s1)); CUDA_CHECK(cudaFree(d_s2));

    if (out_faults != nullptr) {
        out_faults->b1_sec_pass = sec_pass;
        out_faults->b16_sec_pass = b16_sec_pass;
        out_faults->ecc_sec_pass = ecc_sec_pass;
        out_faults->ded_rollback_pass = ded_pass;
        out_faults->iris_pass = iris_pass;
        out_faults->last_syndrome_nonzero = syn_nonzero;
    }

    if (ulp != 0u || had_gpu_err > 1e-6 || wb_err > 1e-6 || sec_pass != 3 || b16_sec_pass != 4 ||
        ecc_sec_pass != 1 || ded_pass != 3 || iris_pass != 1 || !syn_nonzero) {
        std::fprintf(stderr, "FAIL: gpu_selftest ulp=%u had=%.3e wb=%.3e b1_sec=%d/3 b16_sec=%d/4 ecc=%d/1 ded_rb=%d/3 iris=%d/1 syn=%d\n",
                     ulp, had_gpu_err, wb_err, sec_pass, b16_sec_pass, ecc_sec_pass, ded_pass, iris_pass, int(syn_nonzero));
        return 1;
    }
    std::printf("GPU_SELFTEST_PASS max_ulp=%u had163_gpu_err=%.3e wb_err=%.3e b1_sec=%d/3 b16_sec=%d/4 ecc_sec=%d/1 ded_rollback=%d/3 iris=%d/1 d2d_bidir_gbps=%.2f d2d_copy_gbps=%.2f\n",
                ulp, had_gpu_err, wb_err, sec_pass, b16_sec_pass, ecc_sec_pass, ded_pass, iris_pass, out_bidir_gbps, out_copy_gbps);
    return 0;
}

struct E4BSlgbModel {
    SlgbRuntimeHeader hdr{};
    std::vector<SlgbRuntimeLinearDesc> linears;
    std::vector<SlgbRuntimeLayerDesc> layers;
    std::vector<float> inv_freq_slide;
    std::vector<float> inv_freq_full;
    std::vector<float> norms_f32;
    size_t ple_norm_off = 0;
    size_t final_norm_off = 0;
    size_t total_u4_count = 0;
    size_t total_sc_count = 0;

    uint4* d_w_u4 = nullptr;
    uint32_t* d_w_sc_ecc = nullptr;
    float* d_norms = nullptr;
    float* d_inv_slide = nullptr;
    float* d_inv_full = nullptr;
    uint16_t* d_lm_bf16 = nullptr;
    float *d_wb_U8 = nullptr, *d_wb_V8 = nullptr;

    uint8_t* d_p5 = nullptr;
    size_t p5_bytes = 0;
    uint8_t* d_p7 = nullptr;
    float* d_k_slots[GEMMA4_NUM_KV_LAYERS]{};
    float* d_v_slots[GEMMA4_NUM_KV_LAYERS]{};
    int slot_t_cap[GEMMA4_NUM_KV_LAYERS]{};
    int t_cap = 0;
    int max_b = 0;
    int kv_is_bf16 = 0;

    float* d_logits = nullptr;
    float* d_ypart = nullptr;
    float* d_tmp2 = nullptr;
    float* d_tmp3 = nullptr;
    float* d_scr = nullptr;
    int4* d_xhm = nullptr;
    int2* d_xlo = nullptr;
    float* d_xsc = nullptr;
    int32_t* d_xsq = nullptr;
    int4* d_xhm2 = nullptr;
    int2* d_xlo2 = nullptr;
    float* d_xsc2 = nullptr;
    int32_t* d_xsq2 = nullptr;
    float* d_op = nullptr;
    float* d_m = nullptr;
    float* d_l = nullptr;

    __half* d_xhi_T = nullptr;
    __half* d_xlo_T = nullptr;
    uint16_t* d_xbhi_T = nullptr;
    uint16_t* d_xblo_T = nullptr;
    float* d_hid = nullptr;
    float* d_h_pre = nullptr;
    float* d_h_bend = nullptr;
    float* d_tmp1 = nullptr;
    float* d_ple_in = nullptr;
    float* d_tok_ple = nullptr;
    int32_t* d_pos = nullptr;
    int32_t* d_tok_ids = nullptr;
    float* d_bv = nullptr;
    int32_t* d_bi = nullptr;
    int32_t* d_out_id = nullptr;
    float* d_sr_clean = nullptr;
    float* d_cos_clean = nullptr;
    int32_t* d_halt_flag = nullptr;
    HoloSphereRazorCanary64* d_can = nullptr;

    void bind_p7_slices() {
        auto ptr = [&](size_t off) -> uint8_t* { return d_p7 + off; };
        d_logits = reinterpret_cast<float*>(ptr(0));
        d_ypart  = reinterpret_cast<float*>(ptr(0));
        d_tmp2   = reinterpret_cast<float*>(ptr(2000000));
        d_tmp3   = reinterpret_cast<float*>(ptr(3000000));
        d_scr    = reinterpret_cast<float*>(ptr(4000000));
        d_xhm    = reinterpret_cast<int4*>(ptr(5000000));
        d_xlo    = reinterpret_cast<int2*>(ptr(5500000));
        d_xsc    = reinterpret_cast<float*>(ptr(5800000));
        d_xsq    = reinterpret_cast<int32_t*>(ptr(5900000));
        d_xhm2   = reinterpret_cast<int4*>(ptr(6000000));
        d_xlo2   = reinterpret_cast<int2*>(ptr(6500000));
        d_xsc2   = reinterpret_cast<float*>(ptr(6800000));
        d_xsq2   = reinterpret_cast<int32_t*>(ptr(6900000));
        d_op     = reinterpret_cast<float*>(ptr(7000000));
        d_m      = reinterpret_cast<float*>(ptr(11500000));
        d_l      = reinterpret_cast<float*>(ptr(11600000));

        size_t tail = 16777216ULL;
        auto alloc_tail = [&](size_t bytes) -> uint8_t* {
            bytes = (bytes + 255ULL) & ~255ULL;
            uint8_t* p = ptr(tail);
            tail += bytes;
            if (tail > ACTIVATION_SCRATCH_BYTES) {
                std::fprintf(stderr, "FATAL: P7 tail overflow %zu > %llu\n", tail, (unsigned long long)ACTIVATION_SCRATCH_BYTES);
                std::exit(1);
            }
            return p;
        };
        uint8_t* xbuf_hi = alloc_tail(16ULL * GEMMA4_INTERM_SIZE * 2ULL);
        uint8_t* xbuf_lo = alloc_tail(16ULL * GEMMA4_INTERM_SIZE * 2ULL);
        d_xhi_T  = reinterpret_cast<__half*>(xbuf_hi);
        d_xlo_T  = reinterpret_cast<__half*>(xbuf_lo);
        d_xbhi_T = reinterpret_cast<uint16_t*>(xbuf_hi);
        d_xblo_T = reinterpret_cast<uint16_t*>(xbuf_lo);

        d_hid     = reinterpret_cast<float*>(alloc_tail(16ULL * GEMMA4_HIDDEN_SIZE * 4ULL));
        d_h_pre   = reinterpret_cast<float*>(alloc_tail(16ULL * GEMMA4_HIDDEN_SIZE * 4ULL));
        d_h_bend  = reinterpret_cast<float*>(alloc_tail(16ULL * GEMMA4_HIDDEN_SIZE * 4ULL));
        d_tmp1    = reinterpret_cast<float*>(alloc_tail(16ULL * std::max<uint64_t>(GEMMA4_INTERM_SIZE, GEMMA4_NUM_LAYERS * GEMMA4_PLE_DIM) * 4ULL));
        d_ple_in  = reinterpret_cast<float*>(alloc_tail(16ULL * GEMMA4_NUM_LAYERS * GEMMA4_PLE_DIM * 4ULL));
        d_tok_ple = reinterpret_cast<float*>(alloc_tail(16ULL * GEMMA4_NUM_LAYERS * GEMMA4_PLE_DIM * 4ULL));
        d_pos     = reinterpret_cast<int32_t*>(alloc_tail(256));
        d_tok_ids = reinterpret_cast<int32_t*>(alloc_tail(256));
        d_bv      = reinterpret_cast<float*>(alloc_tail(1024));
        d_bi      = reinterpret_cast<int32_t*>(alloc_tail(1024));
        d_out_id  = reinterpret_cast<int32_t*>(alloc_tail(256));
        d_sr_clean = reinterpret_cast<float*>(alloc_tail(256));
        d_cos_clean = reinterpret_cast<float*>(alloc_tail(256));
        d_halt_flag = reinterpret_cast<int32_t*>(alloc_tail(256));
        d_can     = reinterpret_cast<HoloSphereRazorCanary64*>(alloc_tail(sizeof(HoloSphereRazorCanary64)));
    }

    bool load(const std::string& path, int arena_max_b, int arena_t_cap, int bf16_kv, int load_lm_bf16 = 1, bool verify_only = false) {
        uint64_t file_size = 0ULL;
        const int fd = open_regular_nofollow_fd(path, file_size);
        if (fd < 0) return false;
        auto close_guard = [&]() { ::close(fd); };
        if (file_size < sizeof(hdr)) {
            std::fprintf(stderr, "Truncated .slgb v3 file (%llu B < 136 B)\n", static_cast<unsigned long long>(file_size));
            close_guard();
            return false;
        }
        if (!read_exact_fd(fd, &hdr, sizeof(hdr), nullptr)) {
            std::fprintf(stderr, "Failed reading .slgb v3 header\n");
            close_guard();
            return false;
        }
        if (hdr.magic != SLGB_MAGIC || hdr.version != SLGB_VERSION_V3) {
            std::fprintf(stderr, "Invalid E4B .slgb v3 header magic/version\n");
            close_guard();
            return false;
        }
        if (hdr.header_crc32 != compute_slgb_v3_header_crc32(hdr)) {
            std::fprintf(stderr, "E4B .slgb v3 header CRC32 mismatch\n");
            close_guard();
            return false;
        }
        const uint32_t expected_linears = (hdr.has_lm_head_g32 != 0u) ? (LIVE_LINEAR_COUNT + 1u) : LIVE_LINEAR_COUNT;
        if (hdr.num_layers != GEMMA4_NUM_LAYERS || hdr.num_kv_layers != GEMMA4_NUM_KV_LAYERS ||
            hdr.hidden_size != GEMMA4_HIDDEN_SIZE || hdr.vocab_size != GEMMA4_VOCAB_SIZE ||
            hdr.ple_dim != GEMMA4_PLE_DIM || (hdr.has_lm_head_g32 > 1u) || (hdr.has_lm_head_bf16 > 1u) ||
            (hdr.rot_mode > 1u) || hdr.num_linears != expected_linears ||
            hdr.total_u4_count == 0ULL || hdr.total_u4_count != hdr.total_sc_count ||
            hdr.total_ecc_count != hdr.total_u4_count ||
            hdr.total_norm_f32_count != uint64_t(NORM_SCALAR_PARAMS_FP32) ||
            hdr.loop_start > hdr.loop_end || hdr.loop_end >= hdr.num_layers ||
            !std::isfinite(hdr.embed_scale) || hdr.embed_scale <= 0.0f ||
            !std::isfinite(hdr.ple_model_proj_scale) || hdr.ple_model_proj_scale <= 0.0f ||
            !std::isfinite(hdr.ple_input_scale) || hdr.ple_input_scale <= 0.0f ||
            !std::isfinite(hdr.softcap) || hdr.softcap < 0.0f ||
            !std::isfinite(hdr.loopcd_w) || !std::isfinite(hdr.tau_sr) || !std::isfinite(hdr.tau_cos)) {
            std::fprintf(stderr, "Invalid E4B .slgb v3 geometry or header invariants\n");
            close_guard();
            return false;
        }
        for (int i = 0; i < 4; ++i) {
            if (hdr.guard_dims[i] < 0 || hdr.guard_dims[i] >= int32_t(GEMMA4_HIDDEN_SIZE)) {
                std::fprintf(stderr, "Out-of-range guard_dims[%d]=%d\n", i, hdr.guard_dims[i]);
                close_guard();
                return false;
            }
            for (int j = i + 1; j < 4; ++j) {
                if (hdr.guard_dims[i] == hdr.guard_dims[j]) {
                    std::fprintf(stderr, "Duplicate guard_dims[%d]==guard_dims[%d]\n", i, j);
                    close_guard();
                    return false;
                }
            }
        }
        if (!verify_only && load_lm_bf16 == 0 && hdr.has_lm_head_g32 == 0u) {
            std::fprintf(stderr, "Cannot run with load_lm_bf16=0 when has_lm_head_g32=0\n");
            close_guard();
            return false;
        }

        uint64_t expected_size = sizeof(SlgbRuntimeHeader);
        uint64_t t_lin = 0, t_lay = 0, t_nrm = 0, t_u4 = 0, t_sc = 0, t_ecc = 0, t_lm = 0;
        const uint64_t rope_bytes = uint64_t(GEMMA4_SLIDING_HEAD_DIM / 2u + GEMMA4_GLOBAL_HEAD_DIM / 2u) * sizeof(float);
        if (!mul_u64_safe(hdr.num_linears, sizeof(SlgbRuntimeLinearDesc), t_lin) ||
            !mul_u64_safe(hdr.num_layers, sizeof(SlgbRuntimeLayerDesc), t_lay) ||
            !mul_u64_safe(hdr.total_norm_f32_count, sizeof(float), t_nrm) ||
            !mul_u64_safe(hdr.total_u4_count, sizeof(uint4), t_u4) ||
            !mul_u64_safe(hdr.total_sc_count, sizeof(uint16_t), t_sc) ||
            !mul_u64_safe(hdr.total_ecc_count, sizeof(uint16_t), t_ecc) ||
            !add_u64_safe(expected_size, t_lin, expected_size) ||
            !add_u64_safe(expected_size, t_lay, expected_size) ||
            !add_u64_safe(expected_size, rope_bytes, expected_size) ||
            !add_u64_safe(expected_size, t_nrm, expected_size) ||
            !add_u64_safe(expected_size, t_u4, expected_size) ||
            !add_u64_safe(expected_size, t_sc, expected_size) ||
            !add_u64_safe(expected_size, t_ecc, expected_size)) {
            std::fprintf(stderr, "Overflow computing expected .slgb v3 byte size\n");
            close_guard();
            return false;
        }
        if (hdr.has_lm_head_bf16 != 0u) {
            if (!mul_u64_safe(uint64_t(GEMMA4_VOCAB_SIZE) * uint64_t(GEMMA4_HIDDEN_SIZE), sizeof(uint16_t), t_lm) ||
                !add_u64_safe(expected_size, t_lm, expected_size)) {
                std::fprintf(stderr, "Overflow computing LM BF16 payload size\n");
                close_guard();
                return false;
            }
        }
        if (file_size != expected_size) {
            std::fprintf(stderr, ".slgb v3 size mismatch: file=%llu != expected=%llu\n",
                         static_cast<unsigned long long>(file_size), static_cast<unsigned long long>(expected_size));
            close_guard();
            return false;
        }

        uint32_t payload_crc = 0u;
        linears.resize(hdr.num_linears);
        layers.resize(hdr.num_layers);
        inv_freq_slide.resize(GEMMA4_SLIDING_HEAD_DIM / 2);
        inv_freq_full.resize(GEMMA4_GLOBAL_HEAD_DIM / 2);
        norms_f32.resize(hdr.total_norm_f32_count);
        std::vector<uint4> h_u4(hdr.total_u4_count);
        std::vector<uint16_t> h_sc(hdr.total_sc_count);
        std::vector<uint16_t> h_ecc(hdr.total_ecc_count);
        std::vector<uint16_t> h_lm;

        const bool read_lm_now = (hdr.has_lm_head_bf16 != 0u) && (load_lm_bf16 != 0) && !verify_only;
        if (!read_exact_fd(fd, linears.data(), linears.size() * sizeof(SlgbRuntimeLinearDesc), &payload_crc) ||
            !read_exact_fd(fd, layers.data(), layers.size() * sizeof(SlgbRuntimeLayerDesc), &payload_crc) ||
            !read_exact_fd(fd, inv_freq_slide.data(), inv_freq_slide.size() * sizeof(float), &payload_crc) ||
            !read_exact_fd(fd, inv_freq_full.data(), inv_freq_full.size() * sizeof(float), &payload_crc) ||
            !read_exact_fd(fd, norms_f32.data(), norms_f32.size() * sizeof(float), &payload_crc) ||
            !read_exact_fd(fd, h_u4.data(), h_u4.size() * sizeof(uint4), &payload_crc) ||
            !read_exact_fd(fd, h_sc.data(), h_sc.size() * sizeof(uint16_t), &payload_crc) ||
            !read_exact_fd(fd, h_ecc.data(), h_ecc.size() * sizeof(uint16_t), &payload_crc)) {
            std::fprintf(stderr, "Truncated or unreadable .slgb v3 payload\n");
            close_guard();
            return false;
        }
        if (hdr.has_lm_head_bf16 != 0u) {
            if (read_lm_now) {
                h_lm.resize(size_t(GEMMA4_VOCAB_SIZE) * GEMMA4_HIDDEN_SIZE);
                if (!read_exact_fd(fd, h_lm.data(), h_lm.size() * sizeof(uint16_t), &payload_crc)) {
                    std::fprintf(stderr, "Failed reading BF16 LM head payload\n");
                    close_guard();
                    return false;
                }
            } else {
                if (!skip_exact_fd_crc(fd, size_t(GEMMA4_VOCAB_SIZE) * GEMMA4_HIDDEN_SIZE * sizeof(uint16_t), payload_crc)) {
                    std::fprintf(stderr, "Failed CRC scan of BF16 LM head payload\n");
                    close_guard();
                    return false;
                }
            }
        }
        close_guard();

        if (payload_crc != hdr.payload_crc32) {
            std::fprintf(stderr, "E4B .slgb v3 payload CRC32 mismatch: got=0x%08x expected=0x%08x\n",
                         payload_crc, hdr.payload_crc32);
            return false;
        }

        if (norms_f32.size() < size_t(GEMMA4_PLE_DIM + GEMMA4_HIDDEN_SIZE)) return false;
        ple_norm_off = norms_f32.size() - size_t(GEMMA4_PLE_DIM + GEMMA4_HIDDEN_SIZE);
        final_norm_off = norms_f32.size() - size_t(GEMMA4_HIDDEN_SIZE);
        for (float v : inv_freq_slide) if (!std::isfinite(v)) return false;
        for (float v : inv_freq_full) if (!std::isfinite(v)) return false;
        for (float v : norms_f32) if (!std::isfinite(v)) return false;

        // Validate all 343 (+ optional 344th) linear descriptors and offsets
        uint64_t total_lin_groups = 0ULL;
        for (size_t i = 0; i < linears.size(); ++i) {
            const auto& ld = linears[i];
            if (ld.out_features == 0u || ld.in_features == 0u || (ld.in_features % 32u) != 0u || ld.kind > LIN_LM_HEAD_G32) {
                std::fprintf(stderr, "Invalid linear desc[%zu] dims/kind\n", i);
                return false;
            }
            if (i < LIVE_LINEAR_COUNT - 1u && ld.layer_idx >= hdr.num_layers) {
                std::fprintf(stderr, "Invalid linear desc[%zu] layer_idx=%u\n", i, ld.layer_idx);
                return false;
            }
            uint64_t prod = 0ULL;
            if (!mul_u64_safe(ld.out_features, ld.in_features, prod)) return false;
            const uint64_t n_grp = prod / 32ULL;
            if (ld.offset_u4 > hdr.total_u4_count || n_grp > hdr.total_u4_count - ld.offset_u4 ||
                ld.offset_sc > hdr.total_sc_count || n_grp > hdr.total_sc_count - ld.offset_sc ||
                ld.offset_u4 != ld.offset_sc || ld.offset_u4 != total_lin_groups) {
                std::fprintf(stderr, "Out-of-bounds or non-contiguous linear desc[%zu]\n", i);
                return false;
            }
            total_lin_groups += n_grp;
        }
        if (total_lin_groups != hdr.total_u4_count) {
            std::fprintf(stderr, "Linear group sum mismatch: %llu != %llu\n",
                         static_cast<unsigned long long>(total_lin_groups),
                         static_cast<unsigned long long>(hdr.total_u4_count));
            return false;
        }
        const auto& ple_mod_desc = linears[LIVE_LINEAR_COUNT - 1u];
        if (ple_mod_desc.kind != LIN_PLE_MODEL_PROJ ||
            ple_mod_desc.out_features != GEMMA4_NUM_LAYERS * GEMMA4_PLE_DIM ||
            ple_mod_desc.in_features != GEMMA4_HIDDEN_SIZE) {
            std::fprintf(stderr, "Invalid per_layer_model_projection descriptor\n");
            return false;
        }
        if (hdr.has_lm_head_g32 != 0u) {
            const auto& llm_desc = linears[LIVE_LINEAR_COUNT];
            if (llm_desc.kind != LIN_LM_HEAD_G32 ||
                llm_desc.out_features != GEMMA4_VOCAB_SIZE ||
                llm_desc.in_features != GEMMA4_HIDDEN_SIZE) {
                std::fprintf(stderr, "Invalid lm_head_g32 descriptor\n");
                return false;
            }
        }

        // Validate all 42 layer descriptors, norm offsets, and linear shape bindings
        const size_t layer_norm_cap = ple_norm_off;
        auto chk_norm_off = [&](uint64_t off, uint64_t len) -> bool {
            return off <= layer_norm_cap && len <= layer_norm_cap - off;
        };
        auto chk_lin = [&](uint32_t idx, uint32_t l_exp, uint32_t kind_exp, uint32_t out_exp, uint32_t in_exp) -> bool {
            if (idx >= LIVE_LINEAR_COUNT - 1u) return false;
            const auto& d = linears[idx];
            return d.layer_idx == l_exp && d.kind == kind_exp && d.out_features == out_exp && d.in_features == in_exp;
        };
        for (uint32_t l = 0; l < hdr.num_layers; ++l) {
            const auto& L = layers[l];
            const uint32_t exp_full = ((l % 6u) == 5u) ? 1u : 0u;
            const uint32_t exp_sh = (l >= GEMMA4_FIRST_SHARED_LAYER) ? 1u : 0u;
            const uint32_t exp_hd = (exp_full != 0u) ? GEMMA4_GLOBAL_HEAD_DIM : GEMMA4_SLIDING_HEAD_DIM;
            const uint32_t exp_slot = (exp_sh != 0u) ? (exp_full != 0u ? GEMMA4_KV_STORE_FULL : GEMMA4_KV_STORE_SLIDING) : l;
            const int32_t exp_sw = (exp_full != 0u) ? -1 : int32_t(GEMMA4_SLIDING_WINDOW);
            if (L.layer_idx != l || L.is_full_attn != exp_full || L.is_kv_shared != exp_sh ||
                L.head_dim != exp_hd || L.interm_size != GEMMA4_INTERM_SIZE || L.kv_slot != exp_slot ||
                L.sliding_window != exp_sw || !std::isfinite(L.layer_scalar)) {
                std::fprintf(stderr, "Invalid layer desc[%u] geometry\n", l);
                return false;
            }
            if (!chk_norm_off(L.off_in_nw, GEMMA4_HIDDEN_SIZE) ||
                !chk_norm_off(L.off_qn_w, exp_hd) ||
                (!exp_sh && !chk_norm_off(L.off_kn_w, exp_hd)) ||
                !chk_norm_off(L.off_pa_nw, GEMMA4_HIDDEN_SIZE) ||
                !chk_norm_off(L.off_pf_nw, GEMMA4_HIDDEN_SIZE) ||
                !chk_norm_off(L.off_pff_nw, GEMMA4_HIDDEN_SIZE) ||
                !chk_norm_off(L.off_ppl_nw, GEMMA4_HIDDEN_SIZE)) {
                std::fprintf(stderr, "Out-of-bounds norm offset in layer[%u]\n", l);
                return false;
            }
            const uint32_t q_dim = GEMMA4_NUM_ATTN_HEADS * exp_hd;
            const uint32_t kv_dim = GEMMA4_NUM_KV_HEADS * exp_hd;
            if (!chk_lin(L.lin_q, l, LIN_Q, q_dim, GEMMA4_HIDDEN_SIZE) ||
                (!exp_sh && !chk_lin(L.lin_k, l, LIN_K, kv_dim, GEMMA4_HIDDEN_SIZE)) ||
                (!exp_sh && !chk_lin(L.lin_v, l, LIN_V, kv_dim, GEMMA4_HIDDEN_SIZE)) ||
                !chk_lin(L.lin_o, l, LIN_O, GEMMA4_HIDDEN_SIZE, q_dim) ||
                !chk_lin(L.lin_gate, l, LIN_GATE, GEMMA4_INTERM_SIZE, GEMMA4_HIDDEN_SIZE) ||
                !chk_lin(L.lin_up, l, LIN_UP, GEMMA4_INTERM_SIZE, GEMMA4_HIDDEN_SIZE) ||
                !chk_lin(L.lin_down, l, LIN_DOWN, GEMMA4_HIDDEN_SIZE, GEMMA4_INTERM_SIZE) ||
                !chk_lin(L.lin_ple_gate, l, LIN_PLE_GATE, GEMMA4_PLE_DIM, GEMMA4_HIDDEN_SIZE) ||
                !chk_lin(L.lin_ple_proj, l, LIN_PLE_PROJ, GEMMA4_HIDDEN_SIZE, GEMMA4_PLE_DIM)) {
                std::fprintf(stderr, "Invalid linear index/shape binding in layer[%u]\n", l);
                return false;
            }
        }

        // Verify persisted Hamming(72,64) SECDED ECC block across every group prior to GPU upload
        total_u4_count = h_u4.size();
        total_sc_count = h_sc.size();
        std::vector<uint32_t> h_sc_ecc(verify_only ? 0u : h_sc.size());
        for (size_t i = 0; i < h_u4.size(); ++i) {
            const uint64_t lo = static_cast<uint64_t>(h_u4[i].x) | (static_cast<uint64_t>(h_u4[i].y) << 32);
            const uint64_t hi = static_cast<uint64_t>(h_u4[i].z) | (static_cast<uint64_t>(h_u4[i].w) << 32);
            const uint16_t exp_ecc = static_cast<uint16_t>(secded72_encode_cpu(lo)) |
                                     (static_cast<uint16_t>(secded72_encode_cpu(hi)) << 8);
            if (h_ecc[i] != exp_ecc) {
                std::fprintf(stderr, "E4B .slgb v3 persisted SECDED72 ECC mismatch at group %zu (disk=0x%04x exp=0x%04x)\n",
                             i, unsigned(h_ecc[i]), unsigned(exp_ecc));
                return false;
            }
            if (!verify_only) {
                h_sc_ecc[i] = static_cast<uint32_t>(h_sc[i]) | (static_cast<uint32_t>(h_ecc[i]) << 16);
            }
        }
        if (verify_only) return true;

        CUDA_CHECK(cudaMalloc(&d_w_u4, h_u4.size() * sizeof(uint4)));
        CUDA_CHECK(cudaMemcpy(d_w_u4, h_u4.data(), h_u4.size() * sizeof(uint4), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMalloc(&d_w_sc_ecc, h_sc_ecc.size() * sizeof(uint32_t)));
        CUDA_CHECK(cudaMemcpy(d_w_sc_ecc, h_sc_ecc.data(), h_sc_ecc.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMalloc(&d_norms, norms_f32.size() * sizeof(float)));
        CUDA_CHECK(cudaMemcpy(d_norms, norms_f32.data(), norms_f32.size() * sizeof(float), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMalloc(&d_inv_slide, inv_freq_slide.size() * sizeof(float)));
        CUDA_CHECK(cudaMemcpy(d_inv_slide, inv_freq_slide.data(), inv_freq_slide.size() * sizeof(float), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMalloc(&d_inv_full, inv_freq_full.size() * sizeof(float)));
        CUDA_CHECK(cudaMemcpy(d_inv_full, inv_freq_full.data(), inv_freq_full.size() * sizeof(float), cudaMemcpyHostToDevice));

        if (!h_lm.empty()) {
            CUDA_CHECK(cudaMalloc(&d_lm_bf16, h_lm.size() * sizeof(uint16_t)));
            CUDA_CHECK(cudaMemcpy(d_lm_bf16, h_lm.data(), h_lm.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
        }

        max_b = arena_max_b;
        t_cap = arena_t_cap;
        kv_is_bf16 = bf16_kv;
        size_t elem_sz = kv_is_bf16 ? 2ULL : 4ULL;
        size_t p5_req = 0;
        std::vector<size_t> slot_offs(GEMMA4_NUM_KV_LAYERS * 2);
        for (uint32_t l = 0; l < GEMMA4_NUM_KV_LAYERS; ++l) {
            size_t hd = layers[l].head_dim;
            slot_t_cap[l] = layers[l].is_full_attn ? arena_t_cap : std::min(arena_t_cap, int(GEMMA4_SLIDING_WINDOW));
            size_t one = size_t(max_b) * size_t(slot_t_cap[l]) * size_t(GEMMA4_NUM_KV_HEADS) * hd * elem_sz;
            one = (one + 255ULL) & ~255ULL;
            slot_offs[l * 2 + 0] = p5_req; p5_req += one;
            slot_offs[l * 2 + 1] = p5_req; p5_req += one;
        }
        p5_bytes = p5_req;
        CUDA_CHECK(cudaMalloc(&d_p5, p5_bytes));
        CUDA_CHECK(cudaMemset(d_p5, 0, p5_bytes));
        for (uint32_t l = 0; l < GEMMA4_NUM_KV_LAYERS; ++l) {
            d_k_slots[l] = reinterpret_cast<float*>(d_p5 + slot_offs[l * 2 + 0]);
            d_v_slots[l] = reinterpret_cast<float*>(d_p5 + slot_offs[l * 2 + 1]);
        }
        CUDA_CHECK(cudaMalloc(&d_p7, ACTIVATION_SCRATCH_BYTES));
        CUDA_CHECK(cudaMemset(d_p7, 0, ACTIVATION_SCRATCH_BYTES));
        bind_p7_slices();
        return true;
    }

    void free_all() {
        if (d_w_u4) { cudaFree(d_w_u4); d_w_u4 = nullptr; }
        if (d_w_sc_ecc) { cudaFree(d_w_sc_ecc); d_w_sc_ecc = nullptr; }
        if (d_norms) { cudaFree(d_norms); d_norms = nullptr; }
        if (d_inv_slide) { cudaFree(d_inv_slide); d_inv_slide = nullptr; }
        if (d_inv_full) { cudaFree(d_inv_full); d_inv_full = nullptr; }
        if (d_lm_bf16) { cudaFree(d_lm_bf16); d_lm_bf16 = nullptr; }
        if (d_wb_U8) { cudaFree(d_wb_U8); d_wb_U8 = nullptr; }
        if (d_wb_V8) { cudaFree(d_wb_V8); d_wb_V8 = nullptr; }
        if (d_p5) { cudaFree(d_p5); d_p5 = nullptr; }
        if (d_p7) { cudaFree(d_p7); d_p7 = nullptr; }
    }

    void finalize_to_buf(
        cudaStream_t st, int B, float* dst_buf, int prev_active, int prev_n_sp,
        const float* prev_post_ple_nw, float prev_scalar
    ) {
        if (!prev_active) {
            if (dst_buf != d_hid) CUDA_CHECK(cudaMemcpyAsync(dst_buf, d_hid, size_t(B) * GEMMA4_HIDDEN_SIZE * sizeof(float), cudaMemcpyDeviceToDevice, st));
            return;
        }
        if (B <= 1) {
            stageA_norm_res_v2_sm86<<<1, 256, 0, st>>>(d_tmp1, prev_n_sp, d_hid, prev_post_ple_nw, prev_scalar, nullptr, dst_buf, d_scr, GEMMA4_HIDDEN_SIZE, GEMMA4_RMS_NORM_EPS);
        } else {
            norm_b16_smem_stageA_sm86<<<B, 128, 0, st>>>(d_tmp1, prev_n_sp, d_hid, prev_post_ple_nw, prev_scalar, nullptr, dst_buf, d_scr, B, GEMMA4_HIDDEN_SIZE, GEMMA4_RMS_NORM_EPS);
        }
    }

    template<int ROT_MODE>
    void emit_embed_and_ple(cudaStream_t st, int B) {
        const SlgbRuntimeLinearDesc& ple_mod = linears[LIVE_LINEAR_COUNT - 1u];
        if (d_lm_bf16) {
            embed_lookup_bf16_sm86<<<dim3((GEMMA4_HIDDEN_SIZE + 127) / 128, B), 128, 0, st>>>(
                d_lm_bf16, d_tok_ids, d_hid, hdr.embed_scale, B, GEMMA4_HIDDEN_SIZE);
        } else {
            const auto& llm = linears[LIVE_LINEAR_COUNT];
            embed_lookup_g32_sm86<ROT_MODE><<<dim3((GEMMA4_HIDDEN_SIZE >> 5) / 4, B), 128, 0, st>>>(
                d_w_u4 + llm.offset_u4, d_w_sc_ecc + llm.offset_sc, d_tok_ids, d_hid, d_can, hdr.embed_scale, B, GEMMA4_HIDDEN_SIZE);
        }
        if (B <= 1) {
            stageA_norm_res_v2_sm86<<<1, 256, 0, st>>>(d_hid, 1, nullptr, nullptr, 1.0f, nullptr, nullptr, d_scr, GEMMA4_HIDDEN_SIZE, GEMMA4_RMS_NORM_EPS);
            stageB_parallel_rot_q22_sm86<ROT_MODE><<<(GEMMA4_HIDDEN_SIZE >> 5) / 4, 128, 0, st>>>(d_scr, d_xhm, d_xlo, d_xsc, d_xsq, 1, GEMMA4_HIDDEN_SIZE);
            gemv_b1_dp4a22_2row_smem_sk_sm86<8, 1, 80><<<(GEMMA4_NUM_LAYERS * GEMMA4_PLE_DIM + 31) / 32, 128, 0, st>>>(
                d_xhm, d_xlo, d_xsc, d_xsq, d_w_u4 + ple_mod.offset_u4, d_w_sc_ecc + ple_mod.offset_sc,
                d_tmp1, d_can, 0.0f, GEMMA4_NUM_LAYERS * GEMMA4_PLE_DIM, GEMMA4_HIDDEN_SIZE);
        } else {
            norm_b16_smem_stageA_sm86<<<B, 128, 0, st>>>(d_hid, 1, nullptr, nullptr, 1.0f, nullptr, nullptr, d_scr, B, GEMMA4_HIDDEN_SIZE, GEMMA4_RMS_NORM_EPS);
            rot_fp16split_b16_coalesced_sm86<ROT_MODE><<<GEMMA4_HIDDEN_SIZE >> 5, 128, 0, st>>>(d_scr, d_xhi_T, d_xlo_T, B, GEMMA4_HIDDEN_SIZE);
            gemm_b16_hmma_64x16_k64_sk_sm86<1><<<(GEMMA4_NUM_LAYERS * GEMMA4_PLE_DIM + 63) / 64, 128, 0, st>>>(
                d_xhi_T, d_xlo_T, d_w_u4 + ple_mod.offset_u4, d_w_sc_ecc + ple_mod.offset_sc,
                d_tmp1, d_can, 0.0f, B, GEMMA4_NUM_LAYERS * GEMMA4_PLE_DIM, GEMMA4_HIDDEN_SIZE);
        }
        ple_combine_tok_ctx_sm86<<<dim3(GEMMA4_NUM_LAYERS, B), 128, 0, st>>>(
            d_tmp1, d_norms + ple_norm_off, d_tok_ple, d_ple_in, hdr.ple_model_proj_scale, B, GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM, GEMMA4_RMS_NORM_EPS);
    }

    template<int ROT_MODE>
    void emit_single_layer(
        cudaStream_t st, int l, int loop_pass, int B, int use_split_t, int wb_enable,
        float& prev_scalar, const float*& prev_post_ple_nw, int& prev_active, int& prev_n_sp
    ) {
        const SlgbRuntimeLayerDesc& L = layers[l];
        const int hd = int(L.head_dim);
        const int interm = int(L.interm_size);
        const int kv_ro = int(L.is_kv_shared) || (loop_pass > 0);
        const int sw = L.sliding_window;
        const float* inv_f = L.is_full_attn ? d_inv_full : d_inv_slide;
        void* kc = static_cast<void*>(d_k_slots[L.kv_slot]);
        void* vc = static_cast<void*>(d_v_slots[L.kv_slot]);
        const int q_dim = GEMMA4_NUM_ATTN_HEADS * hd;
        const int kv_dim = GEMMA4_NUM_KV_HEADS * hd;

        if (B <= 1) {
            auto norm_b1 = [&](const float* vp, int nsp, const float* rin, const float* nwp, float scp, const float* nwpre, float* rout) {
                stageA_norm_res_v2_sm86<<<1, 256, 0, st>>>(vp, nsp, rin, nwp, scp, nwpre, rout, d_scr, GEMMA4_HIDDEN_SIZE, GEMMA4_RMS_NORM_EPS);
                stageB_parallel_rot_q22_sm86<ROT_MODE><<<(GEMMA4_HIDDEN_SIZE >> 5) / 4, 128, 0, st>>>(d_scr, d_xhm, d_xlo, d_xsc, d_xsq, 1, GEMMA4_HIDDEN_SIZE);
            };
            norm_b1(prev_active ? d_tmp1 : d_hid, prev_active ? prev_n_sp : 1,
                    prev_active ? d_hid : nullptr, prev_active ? prev_post_ple_nw : nullptr, prev_active ? prev_scalar : 1.0f,
                    d_norms + L.off_in_nw, d_hid);

            const auto& lq = linears[L.lin_q];
            if (!kv_ro) {
                const auto& lk = linears[L.lin_k];
                const auto& lv = linears[L.lin_v];
                const int n_ctas = (q_dim + 31) / 32 + (kv_dim + 31) / 32 + (kv_dim + 31) / 32;
                gemv_b1_qkv_fused_2row_smem_sm86<<<n_ctas, 128, 0, st>>>(
                    d_xhm, d_xlo, d_xsc, d_xsq,
                    d_w_u4 + lq.offset_u4, d_w_sc_ecc + lq.offset_sc, q_dim, d_tmp1,
                    d_w_u4 + lk.offset_u4, d_w_sc_ecc + lk.offset_sc, kv_dim, d_tmp2,
                    d_w_u4 + lv.offset_u4, d_w_sc_ecc + lv.offset_sc, kv_dim, d_tmp3,
                    d_can, GEMMA4_HIDDEN_SIZE);
            } else {
                gemv_b1_dp4a22_2row_smem_sk_sm86<8, 1, 80><<<(q_dim + 31) / 32, 128, 0, st>>>(
                    d_xhm, d_xlo, d_xsc, d_xsq, d_w_u4 + lq.offset_u4, d_w_sc_ecc + lq.offset_sc,
                    d_tmp1, d_can, 0.0f, q_dim, GEMMA4_HIDDEN_SIZE);
            }
            qkv_norm_rope_kv_write_sm86<<<dim3(GEMMA4_NUM_ATTN_HEADS + (kv_ro ? 0 : 2), 1), 128, 0, st>>>(
                d_tmp1, d_tmp2, d_tmp3, d_norms + L.off_qn_w, kv_ro ? nullptr : (d_norms + L.off_kn_w), inv_f,
                kc, vc, d_pos, 1, GEMMA4_NUM_ATTN_HEADS, GEMMA4_NUM_KV_HEADS, hd, slot_t_cap[L.kv_slot], GEMMA4_RMS_NORM_EPS, kv_ro, kv_is_bf16);

            if (use_split_t) {
                attention_kv_split_sm86<16><<<dim3(GEMMA4_NUM_ATTN_HEADS, 16), 128, 0, st>>>(
                    d_tmp1, kc, vc, d_op, d_m, d_l, d_pos, 1, GEMMA4_NUM_ATTN_HEADS, GEMMA4_NUM_KV_HEADS, hd, slot_t_cap[L.kv_slot], sw, kv_is_bf16);
                attention_merge_rot_q22_fast_sm86<16, ROT_MODE><<<dim3((q_dim >> 5) / 4, 1), 128, 0, st>>>(
                    d_op, d_m, d_l, d_xhm, d_xlo, d_xsc, d_xsq, 1, GEMMA4_NUM_ATTN_HEADS, hd);
            } else {
                attention_kv_split_sm86<1><<<dim3(GEMMA4_NUM_ATTN_HEADS, 1), 128, 0, st>>>(
                    d_tmp1, kc, vc, d_tmp2, nullptr, nullptr, d_pos, 1, GEMMA4_NUM_ATTN_HEADS, GEMMA4_NUM_KV_HEADS, hd, slot_t_cap[L.kv_slot], sw, kv_is_bf16);
                stageB_parallel_rot_q22_sm86<ROT_MODE><<<dim3((q_dim >> 5) / 4, 1), 128, 0, st>>>(d_tmp2, d_xhm, d_xlo, d_xsc, d_xsq, 1, q_dim);
            }

            const auto& lo = linears[L.lin_o];
            gemv_b1_dp4a22_2row_smem_sk_sm86<8, 4, 48><<<dim3(GEMMA4_HIDDEN_SIZE / 32, 4), 128, 0, st>>>(
                d_xhm, d_xlo, d_xsc, d_xsq, d_w_u4 + lo.offset_u4, d_w_sc_ecc + lo.offset_sc, d_tmp1, d_can, 0.0f, GEMMA4_HIDDEN_SIZE, q_dim);
            norm_b1(d_tmp1, 4, d_hid, d_norms + L.off_pa_nw, 1.0f, d_norms + L.off_pf_nw, d_hid);

            const auto& lg = linears[L.lin_gate];
            const auto& lu = linears[L.lin_up];
            const auto& ld = linears[L.lin_down];
            gemv_b1_geglu_rot_q22_smem_sm86<ROT_MODE><<<interm / 32, 256, 0, st>>>(
                d_xhm, d_xlo, d_xsc, d_xsq,
                d_w_u4 + lg.offset_u4, d_w_sc_ecc + lg.offset_sc,
                d_w_u4 + lu.offset_u4, d_w_sc_ecc + lu.offset_sc,
                d_xhm2, d_xlo2, d_xsc2, d_xsq2, d_can, interm, GEMMA4_HIDDEN_SIZE);
            gemv_b1_dp4a22_2row_smem_sk_sm86<8, 8, 48><<<dim3(GEMMA4_HIDDEN_SIZE / 32, 8), 128, 0, st>>>(
                d_xhm2, d_xlo2, d_xsc2, d_xsq2, d_w_u4 + ld.offset_u4, d_w_sc_ecc + ld.offset_sc, d_tmp1, d_can, 0.0f, GEMMA4_HIDDEN_SIZE, interm);

            norm_b1(d_tmp1, 8, d_hid, d_norms + L.off_pff_nw, 1.0f, nullptr, d_hid);

            const auto& lpg = linears[L.lin_ple_gate];
            const auto& lpp = linears[L.lin_ple_proj];
            gemv_b1_dp4a22_sm86<16, 5><<<dim3(GEMMA4_PLE_DIM / 8, 5), 128, 0, st>>>(
                d_xhm, d_xlo, d_xsc, d_xsq, d_w_u4 + lpg.offset_u4, d_w_sc_ecc + lpg.offset_sc, d_tmp1, d_can, 0.0f, GEMMA4_PLE_DIM, GEMMA4_HIDDEN_SIZE);
            fused_ple_act_256_rot_q22_sm86<ROT_MODE><<<1, 256, 0, st>>>(
                d_tmp1, 5, d_ple_in + l * GEMMA4_PLE_DIM, d_xhm, d_xlo, d_xsc, d_xsq, 1, GEMMA4_PLE_DIM);
            gemv_b1_dp4a22_2row_smem_sk_sm86<8, 1, 48><<<GEMMA4_HIDDEN_SIZE / 32, 128, 0, st>>>(
                d_xhm, d_xlo, d_xsc, d_xsq, d_w_u4 + lpp.offset_u4, d_w_sc_ecc + lpp.offset_sc, d_tmp1, d_can, 0.0f, GEMMA4_HIDDEN_SIZE, GEMMA4_PLE_DIM);
            prev_n_sp = 1;
        } else {
            auto norm_b16 = [&](const float* vp, int nsp, const float* rin, const float* nwp, float scp, const float* nwpre, float* rout, int D) {
                norm_b16_smem_stageA_sm86<<<B, 128, 0, st>>>(vp, nsp, rin, nwp, scp, nwpre, rout, d_scr, B, D, GEMMA4_RMS_NORM_EPS);
                rot_fp16split_b16_coalesced_sm86<ROT_MODE><<<D >> 5, 128, 0, st>>>(d_scr, d_xhi_T, d_xlo_T, B, D);
            };
            norm_b16(prev_active ? d_tmp1 : d_hid, prev_active ? prev_n_sp : 1,
                     prev_active ? d_hid : nullptr, prev_active ? prev_post_ple_nw : nullptr, prev_active ? prev_scalar : 1.0f,
                     d_norms + L.off_in_nw, d_hid, GEMMA4_HIDDEN_SIZE);
            const auto& lq = linears[L.lin_q];
            if (!kv_ro) {
                const auto& lk = linears[L.lin_k];
                const auto& lv = linears[L.lin_v];
                int nblks = (q_dim + 63) / 64 + 2 * ((kv_dim + 63) / 64);
                gemm_b16_hmma_64x16_k64_qkv_sm86<<<nblks, 128, 0, st>>>(
                    d_xhi_T, d_xlo_T,
                    d_w_u4 + lq.offset_u4, d_w_sc_ecc + lq.offset_sc, q_dim, d_tmp1,
                    d_w_u4 + lk.offset_u4, d_w_sc_ecc + lk.offset_sc, kv_dim, d_tmp2,
                    d_w_u4 + lv.offset_u4, d_w_sc_ecc + lv.offset_sc, kv_dim, d_tmp3,
                    d_can, B, GEMMA4_HIDDEN_SIZE);
            } else {
                gemm_b16_hmma_64x16_k64_sk_sm86<1><<<(q_dim + 63) / 64, 128, 0, st>>>(
                    d_xhi_T, d_xlo_T, d_w_u4 + lq.offset_u4, d_w_sc_ecc + lq.offset_sc, d_tmp1, d_can, 0.0f, B, q_dim, GEMMA4_HIDDEN_SIZE);
            }
            qkv_norm_rope_kv_write_sm86<<<dim3(GEMMA4_NUM_ATTN_HEADS + (kv_ro ? 0 : 2), B), 128, 0, st>>>(
                d_tmp1, d_tmp2, d_tmp3, d_norms + L.off_qn_w, kv_ro ? nullptr : (d_norms + L.off_kn_w), inv_f,
                kc, vc, d_pos, B, GEMMA4_NUM_ATTN_HEADS, GEMMA4_NUM_KV_HEADS, hd, slot_t_cap[L.kv_slot], GEMMA4_RMS_NORM_EPS, kv_ro, kv_is_bf16);
            attention_kv_split_sm86<1><<<dim3(GEMMA4_NUM_ATTN_HEADS, B), 128, 0, st>>>(
                d_tmp1, kc, vc, d_tmp2, nullptr, nullptr, d_pos, B, GEMMA4_NUM_ATTN_HEADS, GEMMA4_NUM_KV_HEADS, hd, slot_t_cap[L.kv_slot], sw, kv_is_bf16);
            rot_fp16split_b16_coalesced_sm86<ROT_MODE><<<q_dim >> 5, 128, 0, st>>>(d_tmp2, d_xhi_T, d_xlo_T, B, q_dim);

            const auto& lo = linears[L.lin_o];
            gemm_b16_hmma_64x16_k64_sk_sm86<4><<<dim3(GEMMA4_HIDDEN_SIZE / 64, 4), 128, 0, st>>>(
                d_xhi_T, d_xlo_T, d_w_u4 + lo.offset_u4, d_w_sc_ecc + lo.offset_sc, d_tmp1, d_can, 0.0f, B, GEMMA4_HIDDEN_SIZE, q_dim);
            norm_b16(d_tmp1, 4, d_hid, d_norms + L.off_pa_nw, 1.0f, d_norms + L.off_pf_nw, d_hid, GEMMA4_HIDDEN_SIZE);

            const auto& lg = linears[L.lin_gate];
            const auto& lu = linears[L.lin_up];
            const auto& ld = linears[L.lin_down];
            gemm_b16_hmma_64x16_k64_pair_sm86<<<(interm / 64) * 2, 128, 0, st>>>(
                d_xhi_T, d_xlo_T, d_w_u4 + lg.offset_u4, d_w_sc_ecc + lg.offset_sc, d_tmp2,
                d_w_u4 + lu.offset_u4, d_w_sc_ecc + lu.offset_sc, d_tmp3, d_can, B, interm, GEMMA4_HIDDEN_SIZE);
            fused_geglu_or_ple_b16_rot_fp16split_v2_sm86<ROT_MODE><<<interm >> 5, 128, 0, st>>>(
                d_tmp2, 1, d_tmp3, d_xhi_T, d_xlo_T, B, interm, interm, 0);
            gemm_b16_hmma_64x16_k64_sk_sm86<4><<<dim3(GEMMA4_HIDDEN_SIZE / 64, 4), 128, 0, st>>>(
                d_xhi_T, d_xlo_T, d_w_u4 + ld.offset_u4, d_w_sc_ecc + ld.offset_sc, d_tmp1, d_can, 0.0f, B, GEMMA4_HIDDEN_SIZE, interm);
            norm_b16(d_tmp1, 4, d_hid, d_norms + L.off_pff_nw, 1.0f, nullptr, d_hid, GEMMA4_HIDDEN_SIZE);

            const auto& lpg = linears[L.lin_ple_gate];
            const auto& lpp = linears[L.lin_ple_proj];
            gemm_b16_hmma_64x16_k64_sk_sm86<8><<<dim3(GEMMA4_PLE_DIM / 64, 8), 128, 0, st>>>(
                d_xhi_T, d_xlo_T, d_w_u4 + lpg.offset_u4, d_w_sc_ecc + lpg.offset_sc, d_tmp2, d_can, 0.0f, B, GEMMA4_PLE_DIM, GEMMA4_HIDDEN_SIZE);
            fused_geglu_or_ple_b16_rot_fp16split_v2_sm86<ROT_MODE><<<GEMMA4_PLE_DIM >> 5, 128, 0, st>>>(
                d_tmp2, 8, d_ple_in, d_xhi_T, d_xlo_T, B, GEMMA4_PLE_DIM, GEMMA4_NUM_LAYERS * GEMMA4_PLE_DIM, l * GEMMA4_PLE_DIM);
            gemm_b16_hmma_64x16_k64_sk_sm86<2><<<dim3(GEMMA4_HIDDEN_SIZE / 64, 2), 128, 0, st>>>(
                d_xhi_T, d_xlo_T, d_w_u4 + lpp.offset_u4, d_w_sc_ecc + lpp.offset_sc, d_tmp1, d_can, 0.0f, B, GEMMA4_HIDDEN_SIZE, GEMMA4_PLE_DIM);
            prev_n_sp = 2;
        }
        if (wb_enable && l >= WOODBURY_HUB_START && l <= WOODBURY_HUB_END && d_wb_U8 && d_wb_V8) {
            finalize_to_buf(st, B, d_hid, 1, prev_n_sp, d_norms + L.off_ppl_nw, L.layer_scalar);
            cayley_woodbury_apply_sm86<<<B, 128, 0, st>>>(d_hid, d_wb_U8, d_wb_V8, -0.02f, B, GEMMA4_HIDDEN_SIZE);
            prev_active = 0; prev_n_sp = 1;
            return;
        }
        prev_post_ple_nw = d_norms + L.off_ppl_nw;
        prev_scalar = L.layer_scalar;
        prev_active = 1;
    }

    template<int ROT_MODE>
    void emit_head_and_canary(
        cudaStream_t st, int B, int use_lm_bf16, float softcap,
        int prev_active, int prev_n_sp, const float* prev_post_ple_nw, float prev_scalar
    ) {
        if (B <= 1) {
            if (!use_lm_bf16 && hdr.has_lm_head_g32 && linears.size() > LIVE_LINEAR_COUNT) {
                stageA_norm_res_v2_sm86<<<1, 256, 0, st>>>(
                    prev_active ? d_tmp1 : d_hid, prev_active ? prev_n_sp : 1,
                    prev_active ? d_hid : nullptr, prev_active ? prev_post_ple_nw : nullptr, prev_active ? prev_scalar : 1.0f,
                    d_norms + final_norm_off, d_hid, d_scr, GEMMA4_HIDDEN_SIZE, GEMMA4_RMS_NORM_EPS);
                stageB_parallel_rot_q22_sm86<ROT_MODE><<<(GEMMA4_HIDDEN_SIZE >> 5) / 4, 128, 0, st>>>(d_scr, d_xhm, d_xlo, d_xsc, d_xsq, 1, GEMMA4_HIDDEN_SIZE);
                const auto& llm = linears[LIVE_LINEAR_COUNT];
                gemv_b1_dp4a22_2row_smem_sk_sm86<8, 1, 80><<<(GEMMA4_VOCAB_SIZE + 31) / 32, 128, 0, st>>>(
                    d_xhm, d_xlo, d_xsc, d_xsq, d_w_u4 + llm.offset_u4, d_w_sc_ecc + llm.offset_sc,
                    d_logits, d_can, softcap, GEMMA4_VOCAB_SIZE, GEMMA4_HIDDEN_SIZE);
            } else {
                stageA_norm_res_v2_sm86<<<1, 256, 0, st>>>(
                    prev_active ? d_tmp1 : d_hid, prev_active ? prev_n_sp : 1,
                    prev_active ? d_hid : nullptr, prev_active ? prev_post_ple_nw : nullptr, prev_active ? prev_scalar : 1.0f,
                    d_norms + final_norm_off, d_hid, d_tmp1, GEMMA4_HIDDEN_SIZE, GEMMA4_RMS_NORM_EPS);
                lm_head_b1_bf16_uint4_sm86<<<(GEMMA4_VOCAB_SIZE + 31) / 32, 128, 0, st>>>(
                    d_tmp1, reinterpret_cast<const uint4*>(d_lm_bf16), d_logits, softcap, GEMMA4_VOCAB_SIZE, GEMMA4_HIDDEN_SIZE);
            }
            parallel_argmax_stage1_sm86<<<128, 128, 0, st>>>(d_logits, d_bv, d_bi, GEMMA4_VOCAB_SIZE);
            parallel_argmax_stage2_sm86<<<1, 128, 0, st>>>(d_bv, d_bi, d_out_id, 128);
        } else {
            if (!use_lm_bf16 && hdr.has_lm_head_g32 && linears.size() > LIVE_LINEAR_COUNT) {
                norm_b16_smem_stageA_sm86<<<B, 128, 0, st>>>(
                    prev_active ? d_tmp1 : d_hid, prev_active ? prev_n_sp : 1,
                    prev_active ? d_hid : nullptr, prev_active ? prev_post_ple_nw : nullptr, prev_active ? prev_scalar : 1.0f,
                    d_norms + final_norm_off, d_hid, d_scr, B, GEMMA4_HIDDEN_SIZE, GEMMA4_RMS_NORM_EPS);
                rot_fp16split_b16_coalesced_sm86<ROT_MODE><<<GEMMA4_HIDDEN_SIZE >> 5, 128, 0, st>>>(d_scr, d_xhi_T, d_xlo_T, B, GEMMA4_HIDDEN_SIZE);
                const auto& llm = linears[LIVE_LINEAR_COUNT];
                gemm_b16_hmma_64x16_k64_sk_sm86<1><<<(GEMMA4_VOCAB_SIZE + 63) / 64, 128, 0, st>>>(
                    d_xhi_T, d_xlo_T, d_w_u4 + llm.offset_u4, d_w_sc_ecc + llm.offset_sc, d_logits, d_can, softcap, B, GEMMA4_VOCAB_SIZE, GEMMA4_HIDDEN_SIZE);
            } else {
                norm_b16_smem_stageA_sm86<<<B, 128, 0, st>>>(
                    prev_active ? d_tmp1 : d_hid, prev_active ? prev_n_sp : 1,
                    prev_active ? d_hid : nullptr, prev_active ? prev_post_ple_nw : nullptr, prev_active ? prev_scalar : 1.0f,
                    d_norms + final_norm_off, d_hid, d_scr, B, GEMMA4_HIDDEN_SIZE, GEMMA4_RMS_NORM_EPS);
                bf16split_b16_coalesced_sm86<<<GEMMA4_HIDDEN_SIZE >> 5, 128, 0, st>>>(d_scr, d_xbhi_T, d_xblo_T, B, GEMMA4_HIDDEN_SIZE);
                lm_head_b16_bf16_mma_sm86<<<(GEMMA4_VOCAB_SIZE + 31) / 32, 128, 0, st>>>(
                    d_xbhi_T, d_xblo_T, reinterpret_cast<const uint4*>(d_lm_bf16), d_logits, softcap, B, GEMMA4_VOCAB_SIZE, GEMMA4_HIDDEN_SIZE);
            }
        }
        iris_canary_finalize_sm86<<<1, 128, 0, st>>>(d_hid, d_can, B, GEMMA4_HIDDEN_SIZE);
    }

    template<int ROT_MODE>
    void emit_step_rot(cudaStream_t st, int B, int K_passes, int use_lm_bf16, int use_split_t, int wb_enable, float softcap, float loopcd_w) {
        emit_embed_and_ple<ROT_MODE>(st, B);
        float prev_scalar = 1.0f;
        const float* prev_post_ple_nw = nullptr;
        int prev_active = 0, prev_n_sp = 1;
        const int loop_s = int(hdr.loop_start), loop_e = int(hdr.loop_end);
        for (int l = 0; l < int(hdr.num_layers); ++l) {
            if (K_passes >= 2 && l == loop_s) finalize_to_buf(st, B, d_h_pre, prev_active, prev_n_sp, prev_post_ple_nw, prev_scalar);
            emit_single_layer<ROT_MODE>(st, l, 0, B, use_split_t, wb_enable, prev_scalar, prev_post_ple_nw, prev_active, prev_n_sp);
            if (K_passes >= 2 && l == loop_e) {
                finalize_to_buf(st, B, d_h_bend, prev_active, prev_n_sp, prev_post_ple_nw, prev_scalar);
                CUDA_CHECK(cudaMemcpyAsync(d_hid, d_h_bend, size_t(B) * GEMMA4_HIDDEN_SIZE * sizeof(float), cudaMemcpyDeviceToDevice, st));
                prev_active = 0; prev_n_sp = 1;
                for (int ll = loop_s; ll <= loop_e; ++ll) {
                    emit_single_layer<ROT_MODE>(st, ll, 1, B, use_split_t, wb_enable, prev_scalar, prev_post_ple_nw, prev_active, prev_n_sp);
                }
                finalize_to_buf(st, B, d_hid, prev_active, prev_n_sp, prev_post_ple_nw, prev_scalar);
                prev_active = 0; prev_n_sp = 1;
                if (loopcd_w != 0.0f) {
                    loopcd_hidden_extrap_f32_sm86<<<dim3((GEMMA4_HIDDEN_SIZE + 127) / 128, B), 128, 0, st>>>(
                        d_hid, d_h_bend, loopcd_w, hdr.guard_dims[0], hdr.guard_dims[1], hdr.guard_dims[2], hdr.guard_dims[3], B, GEMMA4_HIDDEN_SIZE);
                }
            }
        }
        emit_head_and_canary<ROT_MODE>(st, B, use_lm_bf16, softcap, prev_active, prev_n_sp, prev_post_ple_nw, prev_scalar);
    }

    void emit_step(cudaStream_t st, int rot_mode, int B, int K_passes, int use_lm_bf16, int use_split_t, int wb_enable, float softcap, float loopcd_w = 0.0f) {
        if (rot_mode == 0) emit_step_rot<0>(st, B, K_passes, use_lm_bf16, use_split_t, wb_enable, softcap, loopcd_w);
        else emit_step_rot<1>(st, B, K_passes, use_lm_bf16, use_split_t, wb_enable, softcap, loopcd_w);
    }

    template<int ROT_MODE>
    void emit_b1_adaptive_prefix(cudaStream_t st, int use_split_t, int wb_enable, float tau_sr, float tau_cos) {
        emit_embed_and_ple<ROT_MODE>(st, 1);
        float prev_scalar = 1.0f;
        const float* prev_post_ple_nw = nullptr;
        int prev_active = 0, prev_n_sp = 1;
        const int loop_s = int(hdr.loop_start), loop_e = int(hdr.loop_end);
        for (int l = 0; l <= loop_e; ++l) {
            if (l == loop_s) finalize_to_buf(st, 1, d_h_pre, prev_active, prev_n_sp, prev_post_ple_nw, prev_scalar);
            emit_single_layer<ROT_MODE>(st, l, 0, 1, use_split_t, wb_enable, prev_scalar, prev_post_ple_nw, prev_active, prev_n_sp);
        }
        finalize_to_buf(st, 1, d_h_bend, prev_active, prev_n_sp, prev_post_ple_nw, prev_scalar);
        p233c_outlier_safe_halt_sm86<<<1, 128, 0, st>>>(
            d_h_pre, d_h_bend, tau_sr, tau_cos, hdr.guard_dims[0], hdr.guard_dims[1], hdr.guard_dims[2], hdr.guard_dims[3],
            d_sr_clean, d_cos_clean, d_halt_flag, 1, GEMMA4_HIDDEN_SIZE);
    }

    template<int ROT_MODE>
    void emit_b1_adaptive_tail(cudaStream_t st, int k_val, int use_lm_bf16, int use_split_t, int wb_enable, float softcap, float loopcd_w) {
        CUDA_CHECK(cudaMemcpyAsync(d_hid, d_h_bend, GEMMA4_HIDDEN_SIZE * sizeof(float), cudaMemcpyDeviceToDevice, st));
        float prev_scalar = 1.0f;
        const float* prev_post_ple_nw = nullptr;
        int prev_active = 0, prev_n_sp = 1;
        const int loop_s = int(hdr.loop_start), loop_e = int(hdr.loop_end);
        if (k_val >= 2) {
            for (int ll = loop_s; ll <= loop_e; ++ll) {
                emit_single_layer<ROT_MODE>(st, ll, 1, 1, use_split_t, wb_enable, prev_scalar, prev_post_ple_nw, prev_active, prev_n_sp);
            }
            finalize_to_buf(st, 1, d_hid, prev_active, prev_n_sp, prev_post_ple_nw, prev_scalar);
            prev_active = 0; prev_n_sp = 1;
            if (loopcd_w != 0.0f) {
                loopcd_hidden_extrap_f32_sm86<<<dim3((GEMMA4_HIDDEN_SIZE + 127) / 128, 1), 128, 0, st>>>(
                    d_hid, d_h_bend, loopcd_w, hdr.guard_dims[0], hdr.guard_dims[1], hdr.guard_dims[2], hdr.guard_dims[3], 1, GEMMA4_HIDDEN_SIZE);
            }
        }
        for (int ll = loop_e + 1; ll < int(hdr.num_layers); ++ll) {
            emit_single_layer<ROT_MODE>(st, ll, 0, 1, use_split_t, wb_enable, prev_scalar, prev_post_ple_nw, prev_active, prev_n_sp);
        }
        emit_head_and_canary<ROT_MODE>(st, 1, use_lm_bf16, softcap, prev_active, prev_n_sp, prev_post_ple_nw, prev_scalar);
    }
};

struct BenchConfig {
    bool cpu_selftest = false;
    bool gpu_selftest = false;
    bool verify_only = false;
    bool allow_no_bos_test = false;
    bool run_adaptive = true;
    std::string slgb_path;
    std::string out_json_path;
    std::string dump_logits_path;
    std::string ple_tok_bin;
    std::string prompt_ids_str = "2,107,236743";
    int dump_b = 1;
    int dump_k = 1;
    int dump_lm_bf16 = 0;
    int rot_mode = -1;
    int load_lm_bf16 = 1;
    bool loopcd_w_set = false;
    float loopcd_w = 0.0f;
};

BenchConfig parse_args(int argc, char** argv) {
    BenchConfig c{};
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto need = [&](const char* flag) -> std::string {
            if (i + 1 >= argc) { std::fprintf(stderr, "Missing value for %s\n", flag); std::exit(2); }
            return argv[++i];
        };
        if (a == "--cpu-selftest") c.cpu_selftest = true;
        else if (a == "--selftest-gpu") c.gpu_selftest = true;
        else if (a == "--verify") {
            c.verify_only = true;
            if (i + 1 < argc && argv[i + 1][0] != '-') c.slgb_path = argv[++i];
        }
        else if (a == "--allow-no-bos-test") c.allow_no_bos_test = true;
        else if (a == "--run-slgb") c.slgb_path = need("--run-slgb");
        else if (a == "--out-json") c.out_json_path = need("--out-json");
        else if (a == "--dump-logits") c.dump_logits_path = need("--dump-logits");
        else if (a == "--ple-tok-bin") c.ple_tok_bin = need("--ple-tok-bin");
        else if (a == "--prompt-ids") c.prompt_ids_str = need("--prompt-ids");
        else if (a == "--dump-b") { if (!parse_int_strict(need("--dump-b"), 1, 16, c.dump_b)) std::exit(2); }
        else if (a == "--dump-k") { if (!parse_int_strict(need("--dump-k"), 1, 2, c.dump_k)) std::exit(2); }
        else if (a == "--dump-lm-bf16") { if (!parse_int_strict(need("--dump-lm-bf16"), 0, 1, c.dump_lm_bf16)) std::exit(2); }
        else if (a == "--rot-mode") { if (!parse_int_strict(need("--rot-mode"), 0, 1, c.rot_mode)) std::exit(2); }
        else if (a == "--load-lm-bf16") { if (!parse_int_strict(need("--load-lm-bf16"), 0, 1, c.load_lm_bf16)) std::exit(2); }
        else if (a == "--run-adaptive") { int v = 1; if (!parse_int_strict(need("--run-adaptive"), 0, 1, v)) std::exit(2); c.run_adaptive = (v != 0); }
        else if (a == "--loopcd-w") { if (!parse_float_strict(need("--loopcd-w"), c.loopcd_w)) std::exit(2); c.loopcd_w_set = true; }
        else { std::fprintf(stderr, "Unknown arg: %s\n", a.c_str()); std::exit(2); }
    }
    return c;
}

struct GraphPerf {
    double med_ms = 0.0;
    double toks = 0.0;
    double mean_k = 1.0;
    double avg_power_w = 0.0;
    double nvml_window_toks = 0.0;
    double nvml_window_duration_s = 0.0;
    double energy_j_per_tok = 0.0;
    double energy_tok_per_j = 0.0;
    double energy_wh_run = 0.0;
    double peak_temp_c = 0.0;
    double nvml_hz = 0.0;
    uint32_t nvml_samples = 0u;
};

}  // namespace

int main(int argc, char** argv) {
    BenchConfig cfg = parse_args(argc, argv);
    if (cfg.cpu_selftest) return run_cpu_selftest();

    if (cfg.verify_only) {
        if (cfg.slgb_path.empty()) {
            std::fprintf(stderr, "Usage: %s --verify <slgb_path>\n", argv[0]);
            return 2;
        }
        E4BSlgbModel verifier;
        if (!verifier.load(cfg.slgb_path, 1, 1, 0, cfg.load_lm_bf16, true)) {
            std::fprintf(stderr, "SLGB_VERIFY_FAIL path=%s\n", cfg.slgb_path.c_str());
            return 1;
        }
        std::printf("SLGB_VERIFY_PASS path=%s linears=%u u4_groups=%zu payload_crc32=0x%08x\n",
                    cfg.slgb_path.c_str(), verifier.hdr.num_linears, verifier.total_u4_count, verifier.hdr.payload_crc32);
        return 0;
    }

    double stream_bidir_gbps = 0.0, stream_copy_gbps = 0.0;
    SelftestFaultSummary fault_summary{};
    if (cfg.gpu_selftest) return run_gpu_selftest(stream_bidir_gbps, stream_copy_gbps, &fault_summary);
    if (cfg.slgb_path.empty()) {
        std::fprintf(stderr, "Usage: %s [--cpu-selftest | --selftest-gpu | --verify <path> | --run-slgb <path> ...]\n", argv[0]);
        return 1;
    }

    std::vector<int> prompt_ids = parse_csv_ints(cfg.prompt_ids_str);
    if (prompt_ids.empty() || prompt_ids[0] != int(GEMMA4_BOS_TOKEN_ID)) {
        if (cfg.allow_no_bos_test) {
            std::printf("BOS_FAIL_CLOSED_VERIFIED first_tok=%d expected=2\n", prompt_ids.empty() ? -1 : prompt_ids[0]);
            return 0;
        }
        std::fprintf(stderr, "BOS_GATE_FAIL: prompt must start with bos_token_id=2\n");
        return 2;
    }

    if (run_gpu_selftest(stream_bidir_gbps, stream_copy_gbps, &fault_summary) != 0) return 1;

    E4BSlgbModel model;
    const int arena_b = (!cfg.dump_logits_path.empty()) ? std::max(1, cfg.dump_b) : 16;
    const int arena_t = (!cfg.dump_logits_path.empty()) ? 512 : 1024;
    if (!model.load(cfg.slgb_path, arena_b, arena_t, 0, cfg.load_lm_bf16, false)) {
        std::fprintf(stderr, "Failed to load .slgb: %s\n", cfg.slgb_path.c_str());
        return 1;
    }
    const int rot_mode = (cfg.rot_mode >= 0) ? cfg.rot_mode : int(model.hdr.rot_mode);
    const float eff_loopcd_w = cfg.loopcd_w_set ? cfg.loopcd_w : model.hdr.loopcd_w;
    const float eff_tau_sr = model.hdr.tau_sr;
    const float eff_tau_cos = model.hdr.tau_cos;

    std::vector<float> ple_all;
    if (!cfg.ple_tok_bin.empty()) {
        uint64_t ple_bytes = 0ULL;
        const int pfd = open_regular_nofollow_fd(cfg.ple_tok_bin, ple_bytes);
        if (pfd < 0) return 1;
        if ((ple_bytes % sizeof(float)) != 0ULL) { ::close(pfd); return 1; }
        ple_all.resize(static_cast<size_t>(ple_bytes / sizeof(float)));
        const bool ok_ple = read_exact_fd(pfd, ple_all.data(), static_cast<size_t>(ple_bytes), nullptr);
        ::close(pfd);
        if (!ok_ple) return 1;
    }

    cudaStream_t st = nullptr;
    CUDA_CHECK(cudaStreamCreate(&st));

    auto check_arm_watchdog = [&](const char* arm_name, uint32_t expected_crc) {
        HoloSphereRazorCanary64 hcan{};
        CUDA_CHECK(cudaMemcpy(&hcan, model.d_can, sizeof(hcan), cudaMemcpyDeviceToHost));
        if (record_iris_watchdog_result(hcan, expected_crc, true) != WatchdogAction::CONTINUE) {
            CUDA_CHECK(cudaMemcpy(model.d_can, &hcan, sizeof(hcan), cudaMemcpyHostToDevice));
            std::fprintf(stderr, "SAFE_HALT on %s: ded=%u poisoned=%u mismatch=%u got=0x%08x exp=0x%08x\n",
                         arm_name, hcan.ded_cnt, hcan.poisoned, hcan.iris_mismatch_count_u32, hcan.iris_runtime_crc_u32, expected_crc);
            std::exit(3);
        }
    };

    if (!cfg.dump_logits_path.empty()) {
        int B = cfg.dump_b;
        if (prompt_ids.size() % size_t(B) != 0) return 2;
        int n_steps = int(prompt_ids.size()) / B;
        for (int b = 0; b < B; ++b) {
            if (prompt_ids[size_t(b) * size_t(n_steps)] != int(GEMMA4_BOS_TOKEN_ID)) {
                std::fprintf(stderr, "BOS_GATE_FAIL: batch row %d != 2\n", b);
                return 2;
            }
        }
        const size_t per_tok_ple = size_t(GEMMA4_NUM_LAYERS) * GEMMA4_PLE_DIM;
        const size_t exp_ple = size_t(n_steps) * size_t(B) * per_tok_ple;
        if (!cfg.ple_tok_bin.empty() && ple_all.size() != exp_ple) return 2;

        CUDA_CHECK(cudaMemset(model.d_p5, 0, model.p5_bytes));
        CUDA_CHECK(cudaMemset(model.d_can, 0, sizeof(HoloSphereRazorCanary64)));
        std::ofstream lf(cfg.dump_logits_path, std::ios::binary | std::ios::trunc);
        if (!lf.good()) return 1;
        std::vector<float> h_logits(size_t(B) * GEMMA4_VOCAB_SIZE);
        std::vector<float> h_hid(size_t(B) * GEMMA4_HIDDEN_SIZE);
        std::vector<float> h_step_ple(size_t(B) * per_tok_ple);
        uint64_t exp_st = 0ULL;
        for (int s = 0; s < n_steps; ++s) {
            std::vector<int32_t> hpos(B, s), htok(B);
            for (int b = 0; b < B; ++b) {
                htok[b] = prompt_ids[size_t(b) * size_t(n_steps) + size_t(s)];
                if (!ple_all.empty()) {
                    // Both prompt_ids and ple_tok_bin use [B][n_steps] leading layout.
                    const float* src_ple = ple_all.data() + (size_t(b) * size_t(n_steps) + size_t(s)) * per_tok_ple;
                    std::memcpy(h_step_ple.data() + size_t(b) * per_tok_ple, src_ple, per_tok_ple * sizeof(float));
                }
            }
            CUDA_CHECK(cudaMemcpyAsync(model.d_pos, hpos.data(), B * sizeof(int32_t), cudaMemcpyHostToDevice, st));
            CUDA_CHECK(cudaMemcpyAsync(model.d_tok_ids, htok.data(), B * sizeof(int32_t), cudaMemcpyHostToDevice, st));
            if (!ple_all.empty()) CUDA_CHECK(cudaMemcpyAsync(model.d_tok_ple, h_step_ple.data(), h_step_ple.size() * sizeof(float), cudaMemcpyHostToDevice, st));
            model.emit_step(st, rot_mode, B, cfg.dump_k, cfg.dump_lm_bf16, B == 1 ? 1 : 0, 0, model.hdr.softcap, eff_loopcd_w);
            CUDA_CHECK(cudaMemcpyAsync(h_logits.data(), model.d_logits, h_logits.size() * sizeof(float), cudaMemcpyDeviceToHost, st));
            CUDA_CHECK(cudaMemcpyAsync(h_hid.data(), model.d_hid, h_hid.size() * sizeof(float), cudaMemcpyDeviceToHost, st));
            CUDA_CHECK(cudaStreamSynchronize(st));
            exp_st = iris_advance_state_cpu(exp_st, iris_hash_host_cpu(h_hid.data(), B, GEMMA4_HIDDEN_SIZE), 0u, 0u, 0u, 0u);
            check_arm_watchdog("dump_logits", iris_crc32_fold_cpu(exp_st));
            for (float v : h_logits) if (!std::isfinite(v)) return 3;
            lf.write(reinterpret_cast<const char*>(h_logits.data()), static_cast<std::streamsize>(h_logits.size() * sizeof(float)));
        }
        lf.close();
        model.free_all();
        CUDA_CHECK(cudaStreamDestroy(st));
        std::printf("DUMP_LOGITS_DONE steps=%d B=%d K=%d rot=%d\n", n_steps, B, cfg.dump_k, rot_mode);
        return 0;
    }

    // Benchmark + 128K + NVML 100 Hz mode
    NvmlSampler100Hz nvml;
    if (!nvml.init(0)) {
        std::fprintf(stderr, "FATAL: NVML unavailable\n");
        return 3;
    }

    // Setup small Woodbury hub check matrix
    {
        std::vector<float> hU(8 * GEMMA4_HIDDEN_SIZE, 0.0f), hV(8 * GEMMA4_HIDDEN_SIZE, 0.0f), Ms(64, 0.0f), Minv(64, 0.0f);
        for (int r = 0; r < 8; ++r) hU[r * GEMMA4_HIDDEN_SIZE + r] = 0.1f;
        for (int k = 0; k < 4; ++k) { hV[(2 * k) * GEMMA4_HIDDEN_SIZE + (2 * k + 1)] = 0.1f; hV[(2 * k + 1) * GEMMA4_HIDDEN_SIZE + (2 * k)] = -0.1f; }
        for (int r = 0; r < 8; ++r) for (int c = 0; c < 8; ++c) {
            double s = (r == c) ? 1.0 : 0.0;
            for (uint32_t d = 0; d < GEMMA4_HIDDEN_SIZE; ++d) s += 0.5 * hV[r * GEMMA4_HIDDEN_SIZE + d] * hU[c * GEMMA4_HIDDEN_SIZE + d];
            Ms[r * 8 + c] = float(s);
        }
        invert_8x8_cpu(Ms.data(), Minv.data());
        CUDA_CHECK(cudaMemcpyToSymbol(c_wb_inv_256b, Minv.data(), 64 * sizeof(float)));
        CUDA_CHECK(cudaMalloc(&model.d_wb_U8, 8 * GEMMA4_HIDDEN_SIZE * sizeof(float)));
        CUDA_CHECK(cudaMalloc(&model.d_wb_V8, 8 * GEMMA4_HIDDEN_SIZE * sizeof(float)));
        CUDA_CHECK(cudaMemcpy(model.d_wb_U8, hU.data(), 8 * GEMMA4_HIDDEN_SIZE * sizeof(float), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(model.d_wb_V8, hV.data(), 8 * GEMMA4_HIDDEN_SIZE * sizeof(float), cudaMemcpyHostToDevice));
    }

    auto run_graph_bench = [&](const char* arm_name, int B, int K, int lm_bf16, int T_ctx, int split_t, int wb_en, int iters, float lcd_w, double nvml_target_s) -> GraphPerf {
        std::vector<int32_t> hpos(B, T_ctx - 1), htok(B, 2);
        CUDA_CHECK(cudaMemcpy(model.d_pos, hpos.data(), B * 4, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(model.d_tok_ids, htok.data(), B * 4, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemset(model.d_can, 0, sizeof(HoloSphereRazorCanary64)));

        cudaGraph_t graph; cudaGraphExec_t exec;
        CUDA_CHECK(cudaStreamBeginCapture(st, cudaStreamCaptureModeGlobal));
        model.emit_step(st, rot_mode, B, K, lm_bf16, split_t, wb_en, model.hdr.softcap, lcd_w);
        CUDA_CHECK(cudaStreamEndCapture(st, &graph));
        CUDA_CHECK(cudaGraphInstantiate(&exec, graph, 0));
        const int n_warm = (B == 1) ? 32 : 8;
        for (int w = 0; w < n_warm; ++w) CUDA_CHECK(cudaGraphLaunch(exec, st));
        CUDA_CHECK(cudaStreamSynchronize(st));

        CUDA_CHECK(cudaMemset(model.d_can, 0, sizeof(HoloSphereRazorCanary64)));
        CUDA_CHECK(cudaGraphLaunch(exec, st));
        CUDA_CHECK(cudaStreamSynchronize(st));
        std::vector<float> h_gold(size_t(B) * GEMMA4_HIDDEN_SIZE);
        CUDA_CHECK(cudaMemcpy(h_gold.data(), model.d_hid, h_gold.size() * sizeof(float), cudaMemcpyDeviceToHost));
        const uint64_t h_gold_iris = iris_hash_host_cpu(h_gold.data(), B, GEMMA4_HIDDEN_SIZE);
        check_arm_watchdog((std::string(arm_name) + "_gold").c_str(), iris_crc32_fold_cpu(iris_advance_state_cpu(0ULL, h_gold_iris)));
        CUDA_CHECK(cudaMemset(model.d_can, 0, sizeof(HoloSphereRazorCanary64)));

        cudaEvent_t e0, e1; CUDA_CHECK(cudaEventCreate(&e0)); CUDA_CHECK(cudaEventCreate(&e1));
        std::vector<double> ms_list;
        const int reps = 15;
        for (int r = 0; r < reps; ++r) {
            CUDA_CHECK(cudaEventRecord(e0, st));
            for (int i = 0; i < iters; ++i) CUDA_CHECK(cudaGraphLaunch(exec, st));
            CUDA_CHECK(cudaEventRecord(e1, st)); CUDA_CHECK(cudaEventSynchronize(e1));
            float ms = 0.0f; CUDA_CHECK(cudaEventElapsedTime(&ms, e0, e1));
            ms_list.push_back(double(ms) / double(iters));
        }
        std::sort(ms_list.begin(), ms_list.end());
        GraphPerf p{};
        p.med_ms = ms_list[ms_list.size() / 2];
        p.toks = (1000.0 * double(B)) / p.med_ms;
        p.mean_k = double(K);

        int steps_nvml = 0;
        if (nvml_target_s > 0.0) {
            steps_nvml = std::max(16, int(std::ceil(nvml_target_s / (p.med_ms * 1.0e-3))));
            CUDA_CHECK(cudaStreamSynchronize(st));
            if (!nvml.start()) std::exit(3);
            for (int s = 0; s < steps_nvml; ++s) CUDA_CHECK(cudaGraphLaunch(exec, st));
            CUDA_CHECK(cudaStreamSynchronize(st));
            NvmlSampleWindow nw = nvml.stop();
            if (!nw.valid || nw.sample_count < 10u || nw.effective_hz < 95.0) {
                std::fprintf(stderr, "FATAL: NVML invalid on %s (samples=%u hz=%.1f)\n", arm_name, nw.sample_count, nw.effective_hz);
                std::exit(3);
            }
            const double total_toks = double(steps_nvml) * double(B);
            p.avg_power_w = nw.avg_power_w;
            p.nvml_window_duration_s = nw.duration_s;
            p.nvml_window_toks = total_toks / nw.duration_s;
            p.energy_j_per_tok = p.avg_power_w / p.nvml_window_toks;
            p.energy_tok_per_j = p.nvml_window_toks / p.avg_power_w;
            p.energy_wh_run = nw.energy_wh;
            p.peak_temp_c = nw.peak_temp_c;
            p.nvml_hz = nw.effective_hz;
            p.nvml_samples = nw.sample_count;
            if (std::fabs(p.energy_j_per_tok - (nw.energy_j / total_toks)) > 1e-9) std::exit(3);
        }
        uint64_t st_exp = 0ULL;
        for (int k = 0; k < reps * iters + steps_nvml; ++k) st_exp = iris_advance_state_cpu(st_exp, h_gold_iris);
        check_arm_watchdog((std::string(arm_name) + "_replay").c_str(), iris_crc32_fold_cpu(st_exp));
        CUDA_CHECK(cudaEventDestroy(e0)); CUDA_CHECK(cudaEventDestroy(e1));
        CUDA_CHECK(cudaGraphExecDestroy(exec)); CUDA_CHECK(cudaGraphDestroy(graph));
        return p;
    };

    auto run_adaptive_b1_bench = [&](float lcd_w, float tau_sr, float tau_cos, double nvml_target_s) -> GraphPerf {
        CUDA_CHECK(cudaMemset(model.d_can, 0, sizeof(HoloSphereRazorCanary64)));
        int32_t *h_halt = nullptr, *h_pos = nullptr, *h_tok = nullptr;
        CUDA_CHECK(cudaHostAlloc(&h_halt, sizeof(int32_t), cudaHostAllocDefault));
        CUDA_CHECK(cudaHostAlloc(&h_pos, sizeof(int32_t), cudaHostAllocDefault));
        CUDA_CHECK(cudaHostAlloc(&h_tok, sizeof(int32_t), cudaHostAllocDefault));
        *h_halt = 1; *h_pos = 0; *h_tok = 2;

        cudaGraph_t g_pfx, g_k1, g_k2;
        cudaGraphExec_t e_pfx, e_k1, e_k2;
        CUDA_CHECK(cudaStreamBeginCapture(st, cudaStreamCaptureModeGlobal));
        if (rot_mode == 0) model.emit_b1_adaptive_prefix<0>(st, 1, 0, tau_sr, tau_cos);
        else model.emit_b1_adaptive_prefix<1>(st, 1, 0, tau_sr, tau_cos);
        CUDA_CHECK(cudaStreamEndCapture(st, &g_pfx));
        CUDA_CHECK(cudaGraphInstantiate(&e_pfx, g_pfx, 0));

        CUDA_CHECK(cudaStreamBeginCapture(st, cudaStreamCaptureModeGlobal));
        if (rot_mode == 0) model.emit_b1_adaptive_tail<0>(st, 1, 0, 1, 0, model.hdr.softcap, lcd_w);
        else model.emit_b1_adaptive_tail<1>(st, 1, 0, 1, 0, model.hdr.softcap, lcd_w);
        CUDA_CHECK(cudaStreamEndCapture(st, &g_k1));
        CUDA_CHECK(cudaGraphInstantiate(&e_k1, g_k1, 0));

        CUDA_CHECK(cudaStreamBeginCapture(st, cudaStreamCaptureModeGlobal));
        if (rot_mode == 0) model.emit_b1_adaptive_tail<0>(st, 2, 0, 1, 0, model.hdr.softcap, lcd_w);
        else model.emit_b1_adaptive_tail<1>(st, 2, 0, 1, 0, model.hdr.softcap, lcd_w);
        CUDA_CHECK(cudaStreamEndCapture(st, &g_k2));
        CUDA_CHECK(cudaGraphInstantiate(&e_k2, g_k2, 0));

        auto step_once = [&](int pos_val) -> int {
            *h_pos = pos_val;
            *h_tok = 2 + (pos_val % 97);
            CUDA_CHECK(cudaMemcpyAsync(model.d_pos, h_pos, sizeof(int32_t), cudaMemcpyHostToDevice, st));
            CUDA_CHECK(cudaMemcpyAsync(model.d_tok_ids, h_tok, sizeof(int32_t), cudaMemcpyHostToDevice, st));
            CUDA_CHECK(cudaGraphLaunch(e_pfx, st));
            CUDA_CHECK(cudaMemcpyAsync(h_halt, model.d_halt_flag, sizeof(int32_t), cudaMemcpyDeviceToHost, st));
            CUDA_CHECK(cudaStreamSynchronize(st));
            const int k_used = (*h_halt != 0) ? 1 : 2;
            CUDA_CHECK(cudaGraphLaunch((k_used == 1) ? e_k1 : e_k2, st));
            return k_used;
        };
        for (int w = 0; w < 16; ++w) (void)step_once(w % 128);
        CUDA_CHECK(cudaStreamSynchronize(st));
        CUDA_CHECK(cudaMemset(model.d_can, 0, sizeof(HoloSphereRazorCanary64)));

        cudaEvent_t e0, e1; CUDA_CHECK(cudaEventCreate(&e0)); CUDA_CHECK(cudaEventCreate(&e1));
        std::vector<double> ms_list;
        const int iters = 4, reps = 11;
        for (int r = 0; r < reps; ++r) {
            CUDA_CHECK(cudaEventRecord(e0, st));
            for (int i = 0; i < iters; ++i) (void)step_once((r * iters + i) % 128);
            CUDA_CHECK(cudaStreamSynchronize(st));
            CUDA_CHECK(cudaEventRecord(e1, st)); CUDA_CHECK(cudaEventSynchronize(e1));
            float ms = 0.0f; CUDA_CHECK(cudaEventElapsedTime(&ms, e0, e1));
            ms_list.push_back(double(ms) / double(iters));
        }
        std::sort(ms_list.begin(), ms_list.end());
        GraphPerf p{};
        p.med_ms = ms_list[ms_list.size() / 2];
        p.toks = 1000.0 / p.med_ms;

        const int steps_nvml = std::max(32, int(std::ceil(nvml_target_s / (p.med_ms * 1.0e-3))));
        double k_sum = 0.0;
        if (!nvml.start()) std::exit(3);
        for (int s = 0; s < steps_nvml; ++s) k_sum += double(step_once(s % 128));
        CUDA_CHECK(cudaStreamSynchronize(st));
        NvmlSampleWindow nw = nvml.stop();
        if (!nw.valid || nw.sample_count < 10u || nw.effective_hz < 95.0) std::exit(3);
        p.avg_power_w = nw.avg_power_w;
        p.nvml_window_duration_s = nw.duration_s;
        p.nvml_window_toks = double(steps_nvml) / nw.duration_s;
        p.energy_j_per_tok = p.avg_power_w / p.nvml_window_toks;
        p.energy_tok_per_j = p.nvml_window_toks / p.avg_power_w;
        p.energy_wh_run = nw.energy_wh;
        p.peak_temp_c = nw.peak_temp_c;
        p.nvml_hz = nw.effective_hz;
        p.nvml_samples = nw.sample_count;
        p.mean_k = k_sum / double(steps_nvml);
        if (std::fabs(p.energy_j_per_tok - (nw.energy_j / double(steps_nvml))) > 1e-9) std::exit(3);

        HoloSphereRazorCanary64 hcan{};
        CUDA_CHECK(cudaMemcpy(&hcan, model.d_can, sizeof(hcan), cudaMemcpyDeviceToHost));
        if (hcan.ded_cnt != 0u || hcan.poisoned != 0u) std::exit(3);

        CUDA_CHECK(cudaEventDestroy(e0)); CUDA_CHECK(cudaEventDestroy(e1));
        CUDA_CHECK(cudaGraphExecDestroy(e_pfx)); CUDA_CHECK(cudaGraphDestroy(g_pfx));
        CUDA_CHECK(cudaGraphExecDestroy(e_k1)); CUDA_CHECK(cudaGraphDestroy(g_k1));
        CUDA_CHECK(cudaGraphExecDestroy(e_k2)); CUDA_CHECK(cudaGraphDestroy(g_k2));
        CUDA_CHECK(cudaFreeHost(h_halt)); CUDA_CHECK(cudaFreeHost(h_pos)); CUDA_CHECK(cudaFreeHost(h_tok));
        return p;
    };

    GraphPerf p_b1_k1_g32   = run_graph_bench("b1_k1_g32_t128",   1, 1, 0, 128,  1, 0, 4, 0.0f,        1.5);
    GraphPerf p_b1_k2_g32   = run_graph_bench("b1_k2_g32_t128",   1, 2, 0, 128,  1, 0, 3, eff_loopcd_w,1.5);
    GraphPerf p_b1_adaptive = cfg.run_adaptive ? run_adaptive_b1_bench(eff_loopcd_w, eff_tau_sr, eff_tau_cos, 1.5) : GraphPerf{};
    GraphPerf p_b1_k1_t1024 = run_graph_bench("b1_k1_g32_t1024",  1, 1, 0, 1024, 1, 0, 3, 0.0f,        0.0);
    GraphPerf p_b1_k1_wb    = run_graph_bench("b1_k1_wb_t128",    1, 1, 0, 128,  1, 1, 3, 0.0f,        0.0);
    GraphPerf p_b16_k1_g32  = run_graph_bench("b16_k1_g32_t128", 16, 1, 0, 128,  0, 0, 2, 0.0f,        1.5);
    GraphPerf p_b16_k2_g32  = run_graph_bench("b16_k2_g32_t128", 16, 2, 0, 128,  0, 0, 2, eff_loopcd_w,0.0);
    nvml.shutdown();

    // Async PLE DMA stall test (21,504 B/tok)
    double ple_stall_pct = 0.0;
    {
        const int n_ple_f = GEMMA4_NUM_LAYERS * GEMMA4_PLE_DIM;
        float *h_pin = nullptr, *d_ps = nullptr, *d_pt = nullptr;
        CUDA_CHECK(cudaHostAlloc(&h_pin, n_ple_f * sizeof(float), cudaHostAllocDefault));
        for (int i = 0; i < n_ple_f; ++i) h_pin[i] = 0.01f * float(i & 31);
        CUDA_CHECK(cudaMalloc(&d_ps, n_ple_f * sizeof(float)));
        CUDA_CHECK(cudaMalloc(&d_pt, n_ple_f * sizeof(float)));
        cudaStream_t dma_st = nullptr; CUDA_CHECK(cudaStreamCreate(&dma_st));
        cudaGraph_t graph; cudaGraphExec_t exec;
        CUDA_CHECK(cudaStreamBeginCapture(st, cudaStreamCaptureModeGlobal));
        model.emit_step(st, rot_mode, 1, 1, 0, 1, 0, model.hdr.softcap);
        CUDA_CHECK(cudaStreamEndCapture(st, &graph));
        CUDA_CHECK(cudaGraphInstantiate(&exec, graph, 0));
        cudaEvent_t e0, e1; CUDA_CHECK(cudaEventCreate(&e0)); CUDA_CHECK(cudaEventCreate(&e1));
        std::vector<double> ov_ms;
        for (int r = 0; r < 11; ++r) {
            CUDA_CHECK(cudaEventRecord(e0, st));
            for (int i = 0; i < 4; ++i) {
                CUDA_CHECK(cudaMemcpyAsync(d_ps, h_pin, n_ple_f * sizeof(float), cudaMemcpyHostToDevice, dma_st));
                ple_async_dma_touch_sm86<<<(n_ple_f + 127) / 128, 128, 0, dma_st>>>(d_ps, d_pt, n_ple_f);
                CUDA_CHECK(cudaGraphLaunch(exec, st));
            }
            CUDA_CHECK(cudaStreamSynchronize(dma_st));
            CUDA_CHECK(cudaEventRecord(e1, st)); CUDA_CHECK(cudaEventSynchronize(e1));
            float ms = 0.0f; CUDA_CHECK(cudaEventElapsedTime(&ms, e0, e1));
            ov_ms.push_back(double(ms) / 4.0);
        }
        std::sort(ov_ms.begin(), ov_ms.end());
        ple_stall_pct = 100.0 * (ov_ms[ov_ms.size() / 2] - p_b1_k1_g32.med_ms) / p_b1_k1_g32.med_ms;
        CUDA_CHECK(cudaEventDestroy(e0)); CUDA_CHECK(cudaEventDestroy(e1));
        CUDA_CHECK(cudaGraphExecDestroy(exec)); CUDA_CHECK(cudaGraphDestroy(graph));
        CUDA_CHECK(cudaStreamDestroy(dma_st));
        CUDA_CHECK(cudaFreeHost(h_pin)); CUDA_CHECK(cudaFree(d_ps)); CUDA_CHECK(cudaFree(d_pt));
    }

    // 1,000-step 0-byte dynamic VRAM allocation check
    int64_t dynamic_vram_delta = 0;
    {
        size_t fb = 0, fa = 0, tm = 0;
        int32_t pos_g = 0, tok_g = 2;
        CUDA_CHECK(cudaMemcpy(model.d_pos, &pos_g, sizeof(int32_t), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(model.d_tok_ids, &tok_g, sizeof(int32_t), cudaMemcpyHostToDevice));
        cudaGraph_t graph; cudaGraphExec_t exec;
        CUDA_CHECK(cudaStreamBeginCapture(st, cudaStreamCaptureModeGlobal));
        model.emit_step(st, rot_mode, 1, 1, 0, 1, 0, model.hdr.softcap);
        CUDA_CHECK(cudaStreamEndCapture(st, &graph));
        CUDA_CHECK(cudaGraphInstantiate(&exec, graph, 0));
        CUDA_CHECK(cudaGraphLaunch(exec, st));
        CUDA_CHECK(cudaStreamSynchronize(st));
        CUDA_CHECK(cudaMemGetInfo(&fb, &tm));
        CUDA_CHECK(cudaMemset(model.d_can, 0, sizeof(HoloSphereRazorCanary64)));
        for (int step = 0; step < 1000; ++step) {
            int32_t adv_pos = step % 128;
            CUDA_CHECK(cudaMemcpyAsync(model.d_pos, &adv_pos, sizeof(int32_t), cudaMemcpyHostToDevice, st));
            CUDA_CHECK(cudaGraphLaunch(exec, st));
        }
        CUDA_CHECK(cudaStreamSynchronize(st));
        CUDA_CHECK(cudaMemGetInfo(&fa, &tm));
        dynamic_vram_delta = int64_t(fb) - int64_t(fa);
        HoloSphereRazorCanary64 hcan{};
        CUDA_CHECK(cudaMemcpy(&hcan, model.d_can, sizeof(hcan), cudaMemcpyDeviceToHost));
        if (hcan.ded_cnt != 0u || hcan.poisoned != 0u) std::exit(3);
        CUDA_CHECK(cudaGraphExecDestroy(exec)); CUDA_CHECK(cudaGraphDestroy(graph));
    }

    // Live 128K BF16 KV arena check across pos=131068..131071
    if (model.d_lm_bf16) { CUDA_CHECK(cudaFree(model.d_lm_bf16)); model.d_lm_bf16 = nullptr; }
    CUDA_CHECK(cudaFree(model.d_p5)); model.d_p5 = nullptr;
    uint8_t* d_p5_128k = nullptr;
    const size_t p5_128k_bytes = size_t(kArena128K_FormB_G32.sz_p5_zed_kv_ring);
    CUDA_CHECK(cudaMalloc(&d_p5_128k, p5_128k_bytes));
    fill_kv_pattern_bf16_sm86<<<256, 128, 0, st>>>(reinterpret_cast<uint16_t*>(d_p5_128k), p5_128k_bytes / 2ULL);
    CUDA_CHECK(cudaStreamSynchronize(st));
    size_t p5_off = 0;
    for (uint32_t l = 0; l < GEMMA4_NUM_KV_LAYERS; ++l) {
        size_t hd = model.layers[l].head_dim;
        int tc = model.layers[l].is_full_attn ? 131072 : int(GEMMA4_SLIDING_WINDOW);
        model.slot_t_cap[l] = tc;
        size_t one = (size_t(tc) * size_t(GEMMA4_NUM_KV_HEADS) * hd * 2ULL + 255ULL) & ~255ULL;
        model.d_k_slots[l] = reinterpret_cast<float*>(d_p5_128k + p5_off); p5_off += one;
        model.d_v_slots[l] = reinterpret_cast<float*>(d_p5_128k + p5_off); p5_off += one;
    }
    if (((p5_off + 255ULL) & ~255ULL) != p5_128k_bytes) {
        std::fprintf(stderr, "FATAL: 128K KV arena byte accounting mismatch\n");
        return 3;
    }
    model.kv_is_bf16 = 1;
    std::vector<float> h_log128(GEMMA4_VOCAB_SIZE), h_hid128(GEMMA4_HIDDEN_SIZE), h_log128_prev(GEMMA4_VOCAB_SIZE);
    uint64_t iris_st_128k = 0ULL;
    CUDA_CHECK(cudaMemset(model.d_can, 0, sizeof(HoloSphereRazorCanary64)));
    for (int pos_128k = 131068; pos_128k <= 131071; ++pos_128k) {
        int tok_128k = 2 + (pos_128k - 131068);
        CUDA_CHECK(cudaMemcpy(model.d_pos, &pos_128k, sizeof(int), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(model.d_tok_ids, &tok_128k, sizeof(int), cudaMemcpyHostToDevice));
        model.emit_step(st, rot_mode, 1, 1, 0, 1, 0, model.hdr.softcap);
        CUDA_CHECK(cudaStreamSynchronize(st));
        if (pos_128k == 131070) h_log128_prev = h_log128;
        CUDA_CHECK(cudaMemcpy(h_log128.data(), model.d_logits, GEMMA4_VOCAB_SIZE * sizeof(float), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(h_hid128.data(), model.d_hid, GEMMA4_HIDDEN_SIZE * sizeof(float), cudaMemcpyDeviceToHost));
        for (float v : h_log128) if (!std::isfinite(v)) return 3;
        iris_st_128k = iris_advance_state_cpu(iris_st_128k, iris_hash_host_cpu(h_hid128.data(), 1, GEMMA4_HIDDEN_SIZE));
        check_arm_watchdog("128k_pos_multi", iris_crc32_fold_cpu(iris_st_128k));
    }
    double diff_128k_steps = 0.0;
    for (size_t i = 0; i < 4096; ++i) diff_128k_steps += std::fabs(double(h_log128[i]) - double(h_log128_prev[i]));
    if (!(diff_128k_steps > 0.0)) {
        std::fprintf(stderr, "FATAL: 128K multi-step decode produced identical logits\n");
        return 3;
    }

    size_t free_128k = 0, total_mem = 0;
    CUDA_CHECK(cudaMemGetInfo(&free_128k, &total_mem));
    const double device_mem_128k_mib = double(total_mem - free_128k) / (1024.0 * 1024.0);
    const size_t exact_128k_alloc_bytes =
        model.total_u4_count * sizeof(uint4) + model.total_sc_count * sizeof(uint32_t) +
        model.norms_f32.size() * sizeof(float) + (model.inv_freq_slide.size() + model.inv_freq_full.size()) * sizeof(float) +
        2ULL * 8ULL * GEMMA4_HIDDEN_SIZE * sizeof(float) + p5_128k_bytes + size_t(ACTIVATION_SCRATCH_BYTES);
    const double exact_128k_alloc_mib = double(exact_128k_alloc_bytes) / (1024.0 * 1024.0);
    const double arena_128k_layout_mib = double(kArena128K_WithEcc72_Bytes) / (1024.0 * 1024.0);
    const double wb_overhead_pct = 100.0 * (p_b1_k1_wb.med_ms - p_b1_k1_g32.med_ms) / p_b1_k1_g32.med_ms;
    const double bytes_k1_g32 = double(WIRE_BYTES_G32_45BPW + WEIGHT_ECC72_BYTES + LM_HEAD_SHADOW_G32_BYTES);
    const double gbps_k1_g32 = bytes_k1_g32 / (p_b1_k1_g32.med_ms * 1.0e6);

    HoloSphereRazorCanary64 hcan_fin{};
    CUDA_CHECK(cudaMemcpy(&hcan_fin, model.d_can, sizeof(hcan_fin), cudaMemcpyDeviceToHost));

    // Live model pre-commit DED rollback verification using small temporary KV buffer
    bool live_ded_rollback_passed = false;
    {
        size_t tmp_kv_bytes = 0;
        for (uint32_t l = 0; l < GEMMA4_NUM_KV_LAYERS; ++l) {
            size_t hd = model.layers[l].head_dim;
            model.slot_t_cap[l] = 4;
            size_t one = (4ULL * size_t(GEMMA4_NUM_KV_HEADS) * hd * 2ULL + 255ULL) & ~255ULL;
            model.d_k_slots[l] = reinterpret_cast<float*>(d_p5_128k + tmp_kv_bytes); tmp_kv_bytes += one;
            model.d_v_slots[l] = reinterpret_cast<float*>(d_p5_128k + tmp_kv_bytes); tmp_kv_bytes += one;
        }
        int pos0 = 0, tok0 = 2;
        CUDA_CHECK(cudaMemcpy(model.d_pos, &pos0, sizeof(int), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(model.d_tok_ids, &tok0, sizeof(int), cudaMemcpyHostToDevice));

        CUDA_CHECK(cudaMemset(d_p5_128k, 0, tmp_kv_bytes));
        CUDA_CHECK(cudaMemset(model.d_can, 0, sizeof(HoloSphereRazorCanary64)));
        model.emit_step(st, rot_mode, 1, 1, 0, 1, 0, model.hdr.softcap);
        CUDA_CHECK(cudaStreamSynchronize(st));
        std::vector<float> h_clean_log(GEMMA4_VOCAB_SIZE), h_clean_hid(GEMMA4_HIDDEN_SIZE);
        CUDA_CHECK(cudaMemcpy(h_clean_log.data(), model.d_logits, GEMMA4_VOCAB_SIZE * sizeof(float), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(h_clean_hid.data(), model.d_hid, GEMMA4_HIDDEN_SIZE * sizeof(float), cudaMemcpyDeviceToHost));
        HoloSphereRazorCanary64 c_clean{};
        CUDA_CHECK(cudaMemcpy(&c_clean, model.d_can, sizeof(c_clean), cudaMemcpyDeviceToHost));

        uint4 orig_w0{};
        CUDA_CHECK(cudaMemcpy(&orig_w0, model.d_w_u4, sizeof(uint4), cudaMemcpyDeviceToHost));
        uint4 bad_w0 = orig_w0;
        bad_w0.x ^= 0x00100004u;  // 2-bit DED fault in live layer-0 weight word
        CUDA_CHECK(cudaMemcpy(model.d_w_u4, &bad_w0, sizeof(uint4), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemset(d_p5_128k, 0, tmp_kv_bytes));
        CUDA_CHECK(cudaMemset(model.d_can, 0, sizeof(HoloSphereRazorCanary64)));
        model.emit_step(st, rot_mode, 1, 1, 0, 1, 0, model.hdr.softcap);
        CUDA_CHECK(cudaStreamSynchronize(st));
        HoloSphereRazorCanary64 c_ded{};
        CUDA_CHECK(cudaMemcpy(&c_ded, model.d_can, sizeof(c_ded), cudaMemcpyDeviceToHost));
        if (c_ded.ded_cnt >= 1u && c_ded.poisoned == 1u &&
            evaluate_canary_watchdog(c_ded, c_clean.iris_runtime_crc_u32, false) == WatchdogAction::SAFE_HALT_DED_ROLLBACK) {
            // Rollback before commit: restore weight, zero scratch/KV/canary, re-execute
            CUDA_CHECK(cudaMemcpy(model.d_w_u4, &orig_w0, sizeof(uint4), cudaMemcpyHostToDevice));
            CUDA_CHECK(cudaMemset(d_p5_128k, 0, tmp_kv_bytes));
            CUDA_CHECK(cudaMemset(model.d_can, 0, sizeof(HoloSphereRazorCanary64)));
            model.emit_step(st, rot_mode, 1, 1, 0, 1, 0, model.hdr.softcap);
            CUDA_CHECK(cudaStreamSynchronize(st));
            std::vector<float> h_rec_log(GEMMA4_VOCAB_SIZE);
            CUDA_CHECK(cudaMemcpy(h_rec_log.data(), model.d_logits, GEMMA4_VOCAB_SIZE * sizeof(float), cudaMemcpyDeviceToHost));
            HoloSphereRazorCanary64 c_rec{};
            CUDA_CHECK(cudaMemcpy(&c_rec, model.d_can, sizeof(c_rec), cudaMemcpyDeviceToHost));
            float md_live = 0.0f;
            for (size_t i = 0; i < GEMMA4_VOCAB_SIZE; ++i) md_live = std::max(md_live, std::fabs(h_rec_log[i] - h_clean_log[i]));
            if (c_rec.ded_cnt == 0u && c_rec.poisoned == 0u &&
                c_rec.iris_runtime_crc_u32 == c_clean.iris_runtime_crc_u32 && md_live == 0.0f) {
                live_ded_rollback_passed = true;
            }
        } else {
            CUDA_CHECK(cudaMemcpy(model.d_w_u4, &orig_w0, sizeof(uint4), cudaMemcpyHostToDevice));
        }
    }
    if (!live_ded_rollback_passed) {
        std::fprintf(stderr, "FATAL: live model pre-commit DED rollback verification failed\n");
        return 3;
    }

    CUDA_CHECK(cudaFree(d_p5_128k));
    model.free_all();
    CUDA_CHECK(cudaStreamDestroy(st));

    const uint64_t protected_u4_bytes = uint64_t(model.total_u4_count) * sizeof(uint4);
    const uint64_t persisted_ecc_bytes = uint64_t(model.total_u4_count) * sizeof(uint16_t);
    const uint64_t fp16_scales_bytes = uint64_t(model.total_sc_count) * sizeof(uint16_t);
    const uint64_t norms_f32_bytes = uint64_t(model.norms_f32.size()) * sizeof(float);

    if (!cfg.out_json_path.empty()) {
        std::ofstream jf(cfg.out_json_path, std::ios::trunc);
        if (!jf.good()) return 1;
        auto write_arm = [&](const char* name, const GraphPerf& p, bool comma) {
            jf << "    \"" << name << "\": {"
               << "\"ms\": " << p.med_ms << ", "
               << "\"toks\": " << p.toks << ", "
               << "\"mean_k\": " << p.mean_k << ", "
               << "\"nvml_avg_power_w\": " << p.avg_power_w << ", "
               << "\"nvml_window_toks\": " << p.nvml_window_toks << ", "
               << "\"nvml_window_duration_s\": " << p.nvml_window_duration_s << ", "
               << "\"energy_j_per_tok\": " << p.energy_j_per_tok << ", "
               << "\"energy_tok_per_j\": " << p.energy_tok_per_j << ", "
               << "\"energy_wh_run\": " << p.energy_wh_run << ", "
               << "\"peak_temp_c\": " << p.peak_temp_c << ", "
               << "\"nvml_hz\": " << p.nvml_hz << ", "
               << "\"nvml_samples\": " << p.nvml_samples
               << "}" << (comma ? "," : "") << "\n";
        };
        jf << "{\n"
           << "  \"provenance_tag\": \"UNCONTROLLED_LAPTOP_NOT_CLAIMED\",\n"
           << "  \"rot_mode\": " << rot_mode << ",\n"
           << "  \"d2d_stream_bidir_gbps\": " << stream_bidir_gbps << ",\n"
           << "  \"d2d_stream_copy_gbps\": " << stream_copy_gbps << ",\n"
           << "  \"b1_k1_g32_t128_ms\": " << p_b1_k1_g32.med_ms << ",\n"
           << "  \"b1_k1_g32_t128_toks\": " << p_b1_k1_g32.toks << ",\n"
           << "  \"b1_k1_g32_t128_gbps\": " << gbps_k1_g32 << ",\n"
           << "  \"b1_k2_g32_t128_ms\": " << p_b1_k2_g32.med_ms << ",\n"
           << "  \"b1_k2_g32_t128_toks\": " << p_b1_k2_g32.toks << ",\n"
           << "  \"b1_adaptive_ms\": " << p_b1_adaptive.med_ms << ",\n"
           << "  \"b1_adaptive_toks\": " << p_b1_adaptive.toks << ",\n"
           << "  \"b1_adaptive_mean_k\": " << p_b1_adaptive.mean_k << ",\n"
           << "  \"b1_k1_g32_t1024_ms\": " << p_b1_k1_t1024.med_ms << ",\n"
           << "  \"b1_k1_g32_t1024_toks\": " << p_b1_k1_t1024.toks << ",\n"
           << "  \"b16_k1_g32_t128_ms\": " << p_b16_k1_g32.med_ms << ",\n"
           << "  \"b16_k1_g32_t128_toks\": " << p_b16_k1_g32.toks << ",\n"
           << "  \"b16_k2_g32_t128_ms\": " << p_b16_k2_g32.med_ms << ",\n"
           << "  \"b16_k2_g32_t128_toks\": " << p_b16_k2_g32.toks << ",\n"
           << "  \"ple_dma_stall_pct\": " << ple_stall_pct << ",\n"
           << "  \"woodbury_overhead_pct\": " << wb_overhead_pct << ",\n"
           << "  \"dynamic_vram_delta_bytes_1k\": " << dynamic_vram_delta << ",\n"
           << "  \"alloc_check_scope\": \"cuda_graph_1000step_zero_dynamic_alloc_and_cudaMemGetInfo_delta_0\",\n"
           << "  \"exact_128k_alloc_bytes\": " << exact_128k_alloc_bytes << ",\n"
           << "  \"exact_128k_alloc_mib\": " << exact_128k_alloc_mib << ",\n"
           << "  \"arena_128k_layout_with_ecc72_mib\": " << arena_128k_layout_mib << ",\n"
           << "  \"device_mem_info_128k_mib\": " << device_mem_128k_mib << ",\n"
           << "  \"kv_128k_probe_scope\": \"synthetic_bf16_kv_prefill_plus_pos131068_131071_decode_addressing_and_static_arena_fit\",\n"
           << "  \"kv_128k_steps_verified\": [131068, 131069, 131070, 131071],\n"
           << "  \"secded_sec_cnt\": " << hcan_fin.sec_cnt << ",\n"
           << "  \"secded_ded_cnt\": " << hcan_fin.ded_cnt << ",\n"
           << "  \"iris_poisoned\": " << hcan_fin.poisoned << ",\n"
           << "  \"live_ded_rollback_passed\": " << (live_ded_rollback_passed ? "true" : "false") << ",\n"
           << "  \"selftest_fault_counts\": {"
           << "\"b1_sec\": " << fault_summary.b1_sec_pass << ", "
           << "\"b16_sec\": " << fault_summary.b16_sec_pass << ", "
           << "\"ecc_sec\": " << fault_summary.ecc_sec_pass << ", "
           << "\"ded_rollback\": " << fault_summary.ded_rollback_pass << ", "
           << "\"iris_trap\": " << fault_summary.iris_pass << ", "
           << "\"last_syndrome_nonzero\": " << (fault_summary.last_syndrome_nonzero ? "true" : "false")
           << "},\n"
           << "  \"ecc_scope\": {\n"
           << "    \"protected_u4_weight_bytes\": " << protected_u4_bytes << ",\n"
           << "    \"persisted_ecc72_bytes\": " << persisted_ecc_bytes << ",\n"
           << "    \"fp16_scales_unprotected_bytes\": " << fp16_scales_bytes << ",\n"
           << "    \"norms_f32_unprotected_bytes\": " << norms_f32_bytes << ",\n"
           << "    \"kv_128k_unprotected_bytes\": " << p5_128k_bytes << ",\n"
           << "    \"act_scratch_unprotected_bytes\": " << ACTIVATION_SCRATCH_BYTES << ",\n"
           << "    \"register_heal_only_no_hbm_scrub\": true,\n"
           << "    \"all_u4_tiles_covered\": true\n"
           << "  },\n"
           << "  \"nvml_arms\": {\n";
        write_arm("b1_k1_g32_t128", p_b1_k1_g32, true);
        write_arm("b1_k2_g32_t128", p_b1_k2_g32, true);
        write_arm("b1_adaptive_live", p_b1_adaptive, true);
        write_arm("b16_k1_g32_t128", p_b16_k1_g32, false);
        jf << "  }\n}\n";
    }
    std::printf("BENCH_DONE b1_k1=%.2f b16_k1=%.2f 128k_mib=%.2f dyn=%lld\n",
                p_b1_k1_g32.toks, p_b16_k1_g32.toks, exact_128k_alloc_mib, (long long)dynamic_vram_delta);
    return 0;
}
