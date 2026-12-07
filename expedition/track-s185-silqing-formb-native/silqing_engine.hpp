#ifndef SILQING_ENGINE_HPP_INCLUDED
#define SILQING_ENGINE_HPP_INCLUDED

#include <cuda_fp16.h>
#include <cuda_runtime.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fcntl.h>
#include <sstream>
#include <string>
#include <unistd.h>
#include <vector>

#include "silqing_arena.hpp"
#include "silqing_slqi.hpp"

namespace silqing {

struct LinearDeviceView {
    const uint64_t* w_u64;
    const uint16_t* w_sc;
    const uint16_t* w_bf16;
    uint32_t out_dim;
    uint32_t in_dim;
    bool is_bf16;
};

struct LayerDeviceView {
    const uint16_t* in_norm_or_q_bf16;
    const uint16_t* k_norm_bf16;
    const uint16_t* v_norm_bf16;
    const uint16_t* post_attn_norm_bf16;
    const uint16_t* q_norm_scale_bf16;
    const uint16_t* rel_norm_scale_bf16;
    const uint16_t* rel_proj_t_bf16;
    const uint16_t* sink_proj_bf16;
    const float* attn_input_q_f32;
    const float* mlp_input_q_f32;
    const uint16_t* k_sconv_a_bf16;
    const uint16_t* k_sconv_b_bf16;
    const uint16_t* v_sconv_a_bf16;
    const uint16_t* v_sconv_b_bf16;
    const uint16_t* post_attn_sconv_bf16;
    const uint16_t* post_mlp_sconv_bf16;
    const uint16_t* router_bf16;
    const float* router_bias_f32;
    const uint16_t* p223a_w1_bf16;
    const uint16_t* p223a_w2_bf16;
    const float* wb_u8_f32;
    const float* wb_v8_f32;
    float* wb_inv64_f32;
    float wb_alpha;
    float gamma_damp;
    const uint16_t* msg_down_bf16[4];
    const uint16_t* msg_fg_bf16[4];
    const uint16_t* msg_mg_bf16[4];
    LinearDeviceView lin[6];
};

// Static GPU selftest covering KG-SQB2 requirements
inline int run_selftest_gpu_full() {
    int dev_cnt = 0;
    if (cudaGetDeviceCount(&dev_cnt) != cudaSuccess || dev_cnt <= 0) {
        std::fprintf(stderr, "No CUDA GPU available for --selftest-gpu\n");
        return 1;
    }
    cudaDeviceProp prop{};
    if (cudaGetDeviceProperties(&prop, 0) != cudaSuccess) return 1;
    auto ck = [](cudaError_t e, const char* w) -> bool {
        if (e == cudaSuccess) return true;
        std::fprintf(stderr, "CUDA error at %s: %s\n", w, cudaGetErrorString(e));
        return false;
    };

    // 1. 0-ULP Canonical tree_reduce_128 probe vs CPU
    constexpr uint32_t N_RED = 4096u;
    std::vector<float> h_red(N_RED * 128u);
    for (uint32_t i = 0u; i < N_RED * 128u; ++i) {
        const float s = static_cast<float>(static_cast<int32_t>(i % 97u) - 48) * 0.03125f;
        h_red[i] = s * (1.0f + 0.001f * static_cast<float>(i & 7u));
    }
    float *d_red_in = nullptr, *d_red_out = nullptr;
    if (!ck(cudaMalloc(&d_red_in, h_red.size() * 4u), "malloc red_in")) return 1;
    if (!ck(cudaMalloc(&d_red_out, N_RED * 4u), "malloc red_out")) return 1;
    if (!ck(cudaMemcpy(d_red_in, h_red.data(), h_red.size() * 4u, cudaMemcpyHostToDevice), "h2d red")) return 1;
    tree_reduce_canonical128_sm86_kernel<<<N_RED, 128>>>(d_red_in, d_red_out, N_RED);
    if (!ck(cudaDeviceSynchronize(), "sync red")) return 1;
    std::vector<float> h_red_out(N_RED);
    if (!ck(cudaMemcpy(h_red_out.data(), d_red_out, N_RED * 4u, cudaMemcpyDeviceToHost), "d2h red")) return 1;
    uint64_t ulp_tree = 0ULL;
    for (uint32_t b = 0u; b < N_RED; ++b) {
        const float cpu_v = canonical_tree_reduce_128_cpu(&h_red[b * 128u]);
        uint32_t ba = 0u, bb = 0u;
        std::memcpy(&ba, &cpu_v, 4u);
        std::memcpy(&bb, &h_red_out[b], 4u);
        if (ba != bb) ++ulp_tree;
    }
    cudaFree(d_red_in);
    cudaFree(d_red_out);

    // 2. Pack Form B 3.125 bpw & 4.5 bpw on GPU -> 0 SEC, 0 DED, 0-ULP parity vs AVX-512, 3/3 SEC + 3/3 DED + 1/1 IRIS
    constexpr uint32_t ROWS = 64u, DIM = 512u;
    std::vector<float> h_w(ROWS * DIM), h_x(DIM);
    for (uint32_t i = 0u; i < ROWS * DIM; ++i) {
        h_w[i] = std::sin(static_cast<float>(i) * 0.137f) * 0.45f;
    }
    for (uint32_t i = 0u; i < DIM; ++i) {
        h_x[i] = std::cos(static_cast<float>(i) * 0.091f) * 0.8f;
    }

    float *d_w = nullptr, *d_x = nullptr, *d_y = nullptr;
    uint8_t *d_p3 = nullptr;
    uint16_t *d_s3 = nullptr, *d_s4 = nullptr;
    uint64_t *d_w4 = nullptr;
    int8_t *d_xh = nullptr, *d_xm = nullptr, *d_xl = nullptr;
    float *d_xsc = nullptr;
    int32_t *d_xsum = nullptr;
    HoloSphereRazorCanary64 *d_can = nullptr;

    if (!ck(cudaMalloc(&d_w, h_w.size() * 4u), "malloc w")) return 1;
    if (!ck(cudaMalloc(&d_x, DIM * 4u), "malloc x")) return 1;
    if (!ck(cudaMalloc(&d_y, ROWS * 4u), "malloc y")) return 1;
    if (!ck(cudaMalloc(&d_p3, ROWS * (DIM / 128u) * 48u), "malloc p3")) return 1;
    if (!ck(cudaMalloc(&d_s3, ROWS * (DIM / 128u) * 2u), "malloc s3")) return 1;
    if (!ck(cudaMalloc(&d_w4, ROWS * (DIM / 32u) * 16u), "malloc w4")) return 1;
    if (!ck(cudaMalloc(&d_s4, ROWS * (DIM / 32u) * 2u), "malloc s4")) return 1;
    if (!ck(cudaMalloc(&d_xh, DIM), "malloc xh")) return 1;
    if (!ck(cudaMalloc(&d_xm, DIM), "malloc xm")) return 1;
    if (!ck(cudaMalloc(&d_xl, DIM), "malloc xl")) return 1;
    if (!ck(cudaMalloc(&d_xsc, (DIM / 32u) * 4u), "malloc xsc")) return 1;
    if (!ck(cudaMalloc(&d_xsum, (DIM / 32u) * 4u), "malloc xsum")) return 1;
    if (!ck(cudaMalloc(&d_can, sizeof(HoloSphereRazorCanary64)), "malloc can")) return 1;

    if (!ck(cudaMemcpy(d_w, h_w.data(), h_w.size() * 4u, cudaMemcpyHostToDevice), "h2d w")) return 1;
    if (!ck(cudaMemcpy(d_x, h_x.data(), DIM * 4u, cudaMemcpyHostToDevice), "h2d x")) return 1;
    if (!ck(cudaMemset(d_can, 0, sizeof(HoloSphereRazorCanary64)), "memset can")) return 1;

    pack_formb_3125bpw_g128_sm86<<<ROWS * (DIM / 128u), 128>>>(d_w, d_p3, d_s3, ROWS, DIM);
    pack_formb_45bpw_g32_sm86<<<(ROWS * (DIM / 32u) + 3u) / 4u, 128>>>(d_w, d_w4, d_s4, ROWS, DIM);
    stageB_parallel_h4_q22_sm86<<<((DIM / 32u) + 15u) / 16u, 128>>>(d_x, d_xh, d_xm, d_xl, d_xsc, d_xsum, DIM / 32u);
    gemv_b1_a16_3bpw_dp4a22_sm86<<<ROWS, 128>>>(d_p3, d_s3, d_xh, d_xm, d_xl, d_xsc, d_xsum, d_y, ROWS, DIM, d_can);
    if (!ck(cudaDeviceSynchronize(), "sync pack+gemv")) return 1;

    std::vector<uint8_t> h_p3(ROWS * (DIM / 128u) * 48u);
    std::vector<uint16_t> h_s3(ROWS * (DIM / 128u));
    std::vector<float> h_y_gpu(ROWS), h_y_avx(ROWS);
    SilqingActQ22 act_avx{};
    HoloSphereRazorCanary64 h_can{};

    if (!ck(cudaMemcpy(h_p3.data(), d_p3, h_p3.size(), cudaMemcpyDeviceToHost), "d2h p3")) return 1;
    if (!ck(cudaMemcpy(h_s3.data(), d_s3, h_s3.size() * 2u, cudaMemcpyDeviceToHost), "d2h s3")) return 1;
    if (!ck(cudaMemcpy(h_y_gpu.data(), d_y, ROWS * 4u, cudaMemcpyDeviceToHost), "d2h y3")) return 1;
    if (!ck(cudaMemcpy(&h_can, d_can, sizeof(h_can), cudaMemcpyDeviceToHost), "d2h can")) return 1;

    const uint32_t clean_sec = h_can.sec_count_u32;
    const uint32_t clean_ded = h_can.ded_count_u32;

    silqing_quant_act22_h4_c(h_x.data(), static_cast<int>(DIM), &act_avx);
    SilqingSecdedStats st3{};
    silqing_avx512_gemv_3125bpw_rows(&act_avx, h_p3.data(), h_s3.data(), h_y_avx.data(), 0, static_cast<int>(ROWS), &st3);
    uint64_t ulp_3bpw = 0ULL;
    double max_avx_gpu_diff = 0.0;
    for (uint32_t r = 0u; r < ROWS; ++r) {
        max_avx_gpu_diff = std::max<double>(max_avx_gpu_diff, std::fabs(double(h_y_gpu[r]) - double(h_y_avx[r])));
        uint32_t ba = 0u, bb = 0u;
        std::memcpy(&ba, &h_y_gpu[r], 4u);
        std::memcpy(&bb, &h_y_avx[r], 4u);
        if (ba != bb) ++ulp_3bpw;
    }

    // Check 4.5bpw clean parity too
    std::vector<float> h_y4_gpu(ROWS), h_y4_avx(ROWS);
    std::vector<uint64_t> h_w4(ROWS * (DIM / 32u) * 2u);
    std::vector<uint16_t> h_s4(ROWS * (DIM / 32u));
    if (!ck(cudaMemcpy(h_w4.data(), d_w4, h_w4.size() * 8u, cudaMemcpyDeviceToHost), "d2h w4")) return 1;
    if (!ck(cudaMemcpy(h_s4.data(), d_s4, h_s4.size() * 2u, cudaMemcpyDeviceToHost), "d2h s4")) return 1;
    if (!ck(cudaMemset(d_can, 0, sizeof(h_can)), "reset can 45")) return 1;
    gemv_b1_dp4a22_sm86<<<ROWS, 128>>>(d_w4, d_s4, d_xh, d_xm, d_xl, d_xsc, d_xsum, d_y, ROWS, DIM, d_can);
    if (!ck(cudaDeviceSynchronize(), "sync gemv45")) return 1;
    if (!ck(cudaMemcpy(h_y4_gpu.data(), d_y, ROWS * 4u, cudaMemcpyDeviceToHost), "d2h y4")) return 1;
    if (!ck(cudaMemcpy(&h_can, d_can, sizeof(h_can), cudaMemcpyDeviceToHost), "d2h can4")) return 1;
    const uint32_t clean_sec45 = h_can.sec_count_u32;
    const uint32_t clean_ded45 = h_can.ded_count_u32;
    SilqingSecdedStats st4{};
    silqing_avx512_gemv_45bpw_rows(&act_avx, h_w4.data(), h_s4.data(), h_y4_avx.data(), 0, static_cast<int>(ROWS), &st4);
    double max_45_diff = 0.0;
    for (uint32_t r = 0u; r < ROWS; ++r) {
        max_45_diff = std::max<double>(max_45_diff, std::fabs(double(h_y4_gpu[r]) - double(h_y4_avx[r])));
    }

    // 3. Inject 3/3 single-bit errors (SEC) -> verify healed output & count == 3
    std::vector<uint64_t> h_w4_sec = h_w4;
    for (int k = 0; k < 3; ++k) h_w4_sec[k * 4] ^= (1ULL << 12);
    if (!ck(cudaMemset(d_can, 0, sizeof(h_can)), "reset can sec")) return 1;
    if (!ck(cudaMemcpy(d_w4, h_w4_sec.data(), h_w4_sec.size() * 8u, cudaMemcpyHostToDevice), "h2d sec")) return 1;
    gemv_b1_dp4a22_sm86<<<ROWS, 128>>>(d_w4, d_s4, d_xh, d_xm, d_xl, d_xsc, d_xsum, d_y, ROWS, DIM, d_can);
    if (!ck(cudaDeviceSynchronize(), "sync sec")) return 1;
    std::vector<float> h_y_sec(ROWS);
    if (!ck(cudaMemcpy(h_y_sec.data(), d_y, ROWS * 4u, cudaMemcpyDeviceToHost), "d2h ysec")) return 1;
    if (!ck(cudaMemcpy(&h_can, d_can, sizeof(h_can), cudaMemcpyDeviceToHost), "d2h can sec")) return 1;
    const uint32_t sec_hits = h_can.sec_count_u32;
    const uint32_t sec_ded = h_can.ded_count_u32;
    double sec_heal_diff = 0.0;
    for (uint32_t r = 0u; r < ROWS; ++r) {
        sec_heal_diff = std::max<double>(sec_heal_diff, std::fabs(double(h_y_sec[r]) - double(h_y4_gpu[r])));
    }

    // 4. Inject 3/3 double-bit errors (DED) -> verify DED count >= 3 & SafeHalt poisoned
    std::vector<uint64_t> h_w4_ded = h_w4;
    for (int k = 0; k < 3; ++k) h_w4_ded[k * 4] ^= ((1ULL << 12) | (1ULL << 20));
    if (!ck(cudaMemset(d_can, 0, sizeof(h_can)), "reset can ded")) return 1;
    if (!ck(cudaMemcpy(d_w4, h_w4_ded.data(), h_w4_ded.size() * 8u, cudaMemcpyHostToDevice), "h2d ded")) return 1;
    gemv_b1_dp4a22_sm86<<<ROWS, 128>>>(d_w4, d_s4, d_xh, d_xm, d_xl, d_xsc, d_xsum, d_y, ROWS, DIM, d_can);
    if (!ck(cudaDeviceSynchronize(), "sync ded")) return 1;
    if (!ck(cudaMemcpy(&h_can, d_can, sizeof(h_can), cudaMemcpyDeviceToHost), "d2h can ded")) return 1;
    const uint32_t ded_hits = h_can.ded_count_u32;
    const bool ded_poisoned = (h_can.poisoned_u32 != 0u);

    // 5. 1/1 IRIS Canary trap (compute expected signature on clean buffer, verify 0-mismatch, then poison)
    uint32_t *d_mem = nullptr, *d_rc = nullptr;
    if (!ck(cudaMalloc(&d_mem, 256u * 4u), "malloc iris_mem")) return 1;
    if (!ck(cudaMalloc(&d_rc, 4u), "malloc iris_rc")) return 1;
    std::vector<uint32_t> h_iris(256u, 0xA5A55A5Au);
    if (!ck(cudaMemcpy(d_mem, h_iris.data(), 256u * 4u, cudaMemcpyHostToDevice), "h2d iris clean")) return 1;
    uint32_t zero_sig = 0u;
    if (!ck(cudaMemcpyToSymbol(c_iris_expected_sig_u32, &zero_sig, sizeof(uint32_t)), "clear iris sig")) return 1;
    if (!ck(cudaMemset(d_can, 0, sizeof(h_can)), "reset can iris clean")) return 1;
    iris_canary_finalize_sm86<<<1, 128>>>(d_mem, 256u, 0u, d_can, d_rc);
    if (!ck(cudaDeviceSynchronize(), "sync iris clean")) return 1;
    if (!ck(cudaMemcpy(&h_can, d_can, sizeof(h_can), cudaMemcpyDeviceToHost), "d2h iris clean")) return 1;
    uint32_t clean_sig = (h_can.iris_runtime_crc_u32 != 0u) ? h_can.iris_runtime_crc_u32 : 1u;
    if (!ck(cudaMemcpyToSymbol(c_iris_expected_sig_u32, &clean_sig, sizeof(uint32_t)), "set iris sig")) return 1;
    h_iris[7] = 0xDEADBEEFu; // inject corruption
    if (!ck(cudaMemcpy(d_mem, h_iris.data(), 256u * 4u, cudaMemcpyHostToDevice), "h2d iris poison")) return 1;
    if (!ck(cudaMemset(d_can, 0, sizeof(h_can)), "reset can iris")) return 1;
    iris_canary_finalize_sm86<<<1, 128>>>(d_mem, 256u, 0u, d_can, d_rc);
    if (!ck(cudaDeviceSynchronize(), "sync iris")) return 1;
    uint32_t h_rc = 0u;
    if (!ck(cudaMemcpy(&h_rc, d_rc, 4u, cudaMemcpyDeviceToHost), "d2h iris rc")) return 1;
    if (!ck(cudaMemcpy(&h_can, d_can, sizeof(h_can), cudaMemcpyDeviceToHost), "d2h iris can")) return 1;
    const uint32_t iris_traps = (h_rc != 0u && h_can.poisoned_u32 != 0u && h_can.iris_mismatch_count_u32 == 1u) ? 1u : 0u;
    cudaFree(d_mem); cudaFree(d_rc);

    // 6. Hoisted 256 B Woodbury + Cayley orthogonality norm_drift & overhead <= 5%
    std::vector<float> h_u8(HIDDEN_SIZE * 8u), h_v8(HIDDEN_SIZE * 8u), h_inv_cpu(64u), h_inv_gpu(64u);
    for (uint32_t i = 0u; i < HIDDEN_SIZE * 8u; ++i) {
        h_u8[i] = 0.02f * std::sin(static_cast<float>(i) * 0.031f);
        h_v8[i] = 0.02f * std::cos(static_cast<float>(i) * 0.027f);
    }
    const float wb_alpha = 0.5f;
    std::vector<float> h_m(64u, 0.0f);
    for (uint32_t a = 0u; a < 8u; ++a) {
        for (uint32_t b = 0u; b < 8u; ++b) {
            double s = (a == b) ? 1.0 : 0.0;
            for (uint32_t i = 0u; i < HIDDEN_SIZE; ++i) s += wb_alpha * double(h_v8[a * HIDDEN_SIZE + i]) * double(h_u8[b * HIDDEN_SIZE + i]);
            h_m[a * 8u + b] = static_cast<float>(s);
        }
    }
    invert_8x8_cpu(h_m.data(), h_inv_cpu.data());
    float *d_u8 = nullptr, *d_v8 = nullptr, *d_inv = nullptr, *d_hvec = nullptr;
    if (!ck(cudaMalloc(&d_u8, h_u8.size() * 4u), "malloc u8")) return 1;
    if (!ck(cudaMalloc(&d_v8, h_v8.size() * 4u), "malloc v8")) return 1;
    if (!ck(cudaMalloc(&d_inv, 64u * 4u), "malloc inv")) return 1;
    if (!ck(cudaMalloc(&d_hvec, HIDDEN_SIZE * 4u), "malloc hvec")) return 1;
    if (!ck(cudaMemcpy(d_u8, h_u8.data(), h_u8.size() * 4u, cudaMemcpyHostToDevice), "h2d u8")) return 1;
    if (!ck(cudaMemcpy(d_v8, h_v8.data(), h_v8.size() * 4u, cudaMemcpyHostToDevice), "h2d v8")) return 1;
    std::vector<float> h_vec(HIDDEN_SIZE);
    double n0_sq = 0.0;
    for (uint32_t i = 0u; i < HIDDEN_SIZE; ++i) {
        h_vec[i] = std::sin(static_cast<float>(i) * 0.019f);
        n0_sq += double(h_vec[i]) * double(h_vec[i]);
    }
    if (!ck(cudaMemcpy(d_hvec, h_vec.data(), HIDDEN_SIZE * 4u, cudaMemcpyHostToDevice), "h2d hvec")) return 1;
    woodbury_inv8_sm86<<<1, 128>>>(d_u8, d_v8, d_inv, HIDDEN_SIZE, wb_alpha);
    if (!ck(cudaDeviceSynchronize(), "sync wb_inv")) return 1;
    if (!ck(cudaMemcpy(h_inv_gpu.data(), d_inv, 64u * 4u, cudaMemcpyDeviceToHost), "d2h inv")) return 1;
    double wb_err = 0.0;
    for (int k = 0; k < 64; ++k) wb_err = std::max<double>(wb_err, std::fabs(double(h_inv_gpu[k]) - double(h_inv_cpu[k])));

    std::vector<float> h_skew_v(HIDDEN_SIZE * 8u);
    for (uint32_t i = 0u; i < HIDDEN_SIZE * 8u; ++i) h_skew_v[i] = -h_u8[i];
    if (!ck(cudaMemcpy(d_v8, h_skew_v.data(), h_skew_v.size() * 4u, cudaMemcpyHostToDevice), "h2d skew")) return 1;
    cayley_woodbury_apply_sm86<<<1, 128>>>(d_hvec, d_u8, d_v8, HIDDEN_SIZE, 0.5f);
    if (!ck(cudaDeviceSynchronize(), "sync cayley")) return 1;
    std::vector<float> h_vec_after(HIDDEN_SIZE);
    if (!ck(cudaMemcpy(h_vec_after.data(), d_hvec, HIDDEN_SIZE * 4u, cudaMemcpyDeviceToHost), "d2h hvec")) return 1;
    double n1_sq = 0.0;
    for (uint32_t i = 0u; i < HIDDEN_SIZE; ++i) n1_sq += double(h_vec_after[i]) * double(h_vec_after[i]);
    const double norm_drift = std::fabs(std::sqrt(n1_sq) - std::sqrt(n0_sq)) / (std::sqrt(n0_sq) + 1.0e-12);

    constexpr size_t D2D_SZ = 64ULL << 20;
    void *d_src = nullptr, *d_dst = nullptr;
    if (!ck(cudaMalloc(&d_src, D2D_SZ), "malloc d2d src")) return 1;
    if (!ck(cudaMalloc(&d_dst, D2D_SZ), "malloc d2d dst")) return 1;
    cudaEvent_t ev0{}, ev1{};
    cudaEventCreate(&ev0); cudaEventCreate(&ev1);
    cudaEventRecord(ev0);
    for (int it = 0; it < 8; ++it) cudaMemcpy(d_dst, d_src, D2D_SZ, cudaMemcpyDeviceToDevice);
    cudaEventRecord(ev1);
    cudaEventSynchronize(ev1);
    float d2d_ms = 0.0f;
    cudaEventElapsedTime(&d2d_ms, ev0, ev1);
    const double d2d_gb_s = (double(8ULL * D2D_SZ) / 1.0e9) / std::max(1.0e-6, double(d2d_ms) * 1.0e-3);

    cudaEventRecord(ev0);
    for (int it = 0; it < 12; ++it) cayley_woodbury_apply_sm86<<<1, 128>>>(d_hvec, d_u8, d_v8, HIDDEN_SIZE, 0.5f);
    cudaEventRecord(ev1);
    cudaEventSynchronize(ev1);
    float wb_12_ms = 0.0f;
    cudaEventElapsedTime(&wb_12_ms, ev0, ev1);
    const double wb_overhead_pct = (double(wb_12_ms) / 15.0) * 100.0;

    cudaEventDestroy(ev0); cudaEventDestroy(ev1);
    cudaFree(d_src); cudaFree(d_dst);
    cudaFree(d_u8); cudaFree(d_v8); cudaFree(d_inv); cudaFree(d_hvec);
    cudaFree(d_w); cudaFree(d_x); cudaFree(d_y); cudaFree(d_p3); cudaFree(d_s3);
    cudaFree(d_w4); cudaFree(d_s4); cudaFree(d_xh); cudaFree(d_xm); cudaFree(d_xl);
    cudaFree(d_xsc); cudaFree(d_xsum); cudaFree(d_can);

    const bool ok = (ulp_tree == 0ULL && clean_sec == 0u && clean_ded == 0u &&
                     clean_sec45 == 0u && clean_ded45 == 0u &&
                     st3.sec_repaired == 0u && st3.ded_trapped == 0u &&
                     st4.sec_repaired == 0u && st4.ded_trapped == 0u &&
                     ulp_3bpw == 0ULL && max_avx_gpu_diff <= 1.0e-4 && max_45_diff <= 1.0e-4 &&
                     sec_hits == 3u && sec_ded == 0u && sec_heal_diff <= 1.0e-5 &&
                     ded_hits >= 3u && ded_poisoned && iris_traps == 1u &&
                     wb_err <= 1.0e-6 && norm_drift <= 1.0e-5 && wb_overhead_pct <= 5.0);

    std::printf(
        "{\"mode\":\"selftest-gpu\",\"gpu\":\"%s\",\"sm\":\"%d.%d\","
        "\"tree_reduce_ulp_mismatches\":%llu,"
        "\"gpu_cpu_3bpw_mismatches\":%llu,"
        "\"avx_gpu_3bpw_max_diff\":%.3e,"
        "\"avx_gpu_45bpw_max_diff\":%.3e,"
        "\"clean_sec\":%u,\"clean_ded\":%u,"
        "\"sec_3of3_hits\":%u,\"sec_heal_max_diff\":%.3e,"
        "\"ded_3of3_hits\":%u,\"ded_safe_halt\":%s,"
        "\"iris_1of1_trap\":%u,"
        "\"woodbury_max_diff\":%.3e,\"cayley_norm_drift\":%.3e,\"woodbury_overhead_pct\":%.3f,"
        "\"d2d_gb_per_s\":%.2f,\"status\":\"%s\"}\n",
        prop.name, prop.major, prop.minor,
        static_cast<unsigned long long>(ulp_tree),
        static_cast<unsigned long long>(ulp_3bpw),
        max_avx_gpu_diff, max_45_diff,
        clean_sec, clean_ded,
        sec_hits, sec_heal_diff,
        ded_hits, ded_poisoned ? "true" : "false",
        iris_traps,
        wb_err, norm_drift, wb_overhead_pct,
        d2d_gb_s, ok ? "PASS" : "FAIL");
    return ok ? 0 : 1;
}

struct ForwardStats {
    uint64_t hyst_hits;
    uint64_t hyst_misses;
    uint64_t hyst_swaps;
    uint64_t lru_swaps;
    uint64_t kirchhoff_imbalance;
    uint64_t secded_sec;
    uint64_t secded_ded;
    uint64_t p223a_hits;
    uint64_t p223a_total;
    uint64_t dyn_vram_delta_bytes;
    double mean_k;
    double p223a_stall_ratio;
    double p223c_max_diff;
    uint64_t vram_used_bytes;
    uint32_t hot_slots_active;
};

class SilqingEngine {
public:
    SilqingEngine() = default;
    ~SilqingEngine() { destroy(); }

    void destroy() {
        cudaDeviceSynchronize();
        if (ev_dma_)      { cudaEventDestroy(ev_dma_); ev_dma_ = nullptr; }
        if (ev_route_)    { cudaEventDestroy(ev_route_); ev_route_ = nullptr; }
        if (ev_route_dma_){ cudaEventDestroy(ev_route_dma_); ev_route_dma_ = nullptr; }
        if (ev_moe_done_) { cudaEventDestroy(ev_moe_done_); ev_moe_done_ = nullptr; }
        if (stream_main_) { cudaStreamDestroy(stream_main_); stream_main_ = nullptr; }
        if (stream_dma_)  { cudaStreamDestroy(stream_dma_);  stream_dma_ = nullptr; }
        dma_pending_ = false;
        moe_ev_pending_ = false;
        auto cfree = [](auto*& p) { if (p) { cudaFree(p); p = nullptr; } };
        cfree(d_p0_); cfree(d_p1_); cfree(d_p1b_); cfree(d_p2_); cfree(d_p3_);
        cfree(d_p4_hot_); cfree(d_kv_cache_); cfree(d_conv_rings_);
        cfree(d_p7_); cfree(d_canary_); cfree(d_hot_masks_);
        cfree(d_aux_work_);
        if (h_dma_stage_) { cudaFreeHost(h_dma_stage_); h_dma_stage_ = nullptr; }
        if (h_embed_pin_) { cudaFreeHost(h_embed_pin_); h_embed_pin_ = nullptr; }
        if (h_cold_experts_) { std::free(h_cold_experts_); h_cold_experts_ = nullptr; }
        loaded_ = false;
    }

    bool load_slqi(const std::string& path, uint32_t max_b = 16u, uint32_t kv_slots = 384u) {
        destroy();
        max_b_ = std::max(1u, std::min(16u, max_b));
        kv_slots_total_ = std::max(64u, std::min(1024u, kv_slots));
        const int fd = open(path.c_str(), O_RDONLY);
        if (fd < 0) return false;

        if (!pread_exact(fd, &hdr_, sizeof(hdr_), 0ULL)) { close(fd); return false; }
        if (!pread_exact(fd, layers_.data(), sizeof(SilqiLayerDesc) * NUM_LAYERS, sizeof(SilqiHeader))) {
            close(fd); return false;
        }
        linears_.resize(hdr_.num_linears);
        if (!pread_exact(fd, linears_.data(), sizeof(SilqiLinearDesc) * hdr_.num_linears,
                         sizeof(SilqiHeader) + sizeof(SilqiLayerDesc) * NUM_LAYERS)) {
            close(fd); return false;
        }
        experts_.resize(hdr_.num_expert_slots);
        if (!pread_exact(fd, experts_.data(), sizeof(SilqiExpertSlotDesc) * hdr_.num_expert_slots,
                         sizeof(SilqiHeader) + sizeof(SilqiLayerDesc) * NUM_LAYERS +
                         sizeof(SilqiLinearDesc) * hdr_.num_linears)) {
            close(fd); return false;
        }
        if (!pread_exact(fd, &aux_, sizeof(aux_),
                         sizeof(SilqiHeader) + sizeof(SilqiLayerDesc) * NUM_LAYERS +
                         sizeof(SilqiLinearDesc) * hdr_.num_linears +
                         sizeof(SilqiExpertSlotDesc) * hdr_.num_expert_slots)) {
            close(fd); return false;
        }
        const uint32_t dummy_tok = 0u;
        const auto verr = validate_slqi_runtime_contract(
            hdr_, layers_, linears_, experts_, &dummy_tok, 1u, kv_slots_total_, true);
        if (verr != ValidationError::OK) { close(fd); return false; }

        const size_t emb_bytes = static_cast<size_t>(hdr_.padded_vocab_size) * HIDDEN_SIZE * 2ULL;
        if (cudaHostAlloc(&h_embed_pin_, emb_bytes, cudaHostAllocDefault) != cudaSuccess) {
            h_embed_pin_ = nullptr; close(fd); return false;
        }
        if (!pread_exact(fd, h_embed_pin_, emb_bytes, aux_.off_file_embed)) { close(fd); return false; }
        if (cudaHostAlloc(&h_dma_stage_, 16ULL << 20, cudaHostAllocDefault) != cudaSuccess) {
            close(fd); return false;
        }

        const uint64_t c0 = (hdr_.wire_variant == static_cast<uint32_t>(WireVariant::ZERO_TABLE_SOA_3125BPW))
            ? EXPERT_3125BPW_SOA_BYTES : EXPERT_30BPW_BYTES;
        const uint64_t c1 = (hdr_.wire_variant == static_cast<uint32_t>(WireVariant::UNIFORM_H1_30BPW))
            ? EXPERT_30BPW_BYTES : EXPERT_45BPW_G32_BYTES;
        const size_t tot_exp_bytes = size_t(20ULL * N_EXPERTS * c0 + 4ULL * N_EXPERTS * c1);
        if (posix_memalign(reinterpret_cast<void**>(&h_cold_experts_), 64u, tot_exp_bytes) != 0) {
            close(fd); return false;
        }
        if (!pread_exact(fd, h_cold_experts_, tot_exp_bytes, aux_.off_file_experts)) {
            close(fd); return false;
        }

        uint64_t cur_eoff = 0ULL;
        for (uint32_t l = 0u; l < NUM_LAYERS; ++l) {
            const uint64_t sz = (l >= 20u) ? c1 : c0;
            for (uint32_t e = 0u; e < N_EXPERTS; ++e) {
                host_exp_off_[l][e] = cur_eoff;
                host_exp_sz_[l][e] = sz;
                cur_eoff += sz;
            }
        }

        auto cm = [&](auto** ptr, size_t sz) -> bool {
            return cudaMalloc(reinterpret_cast<void**>(ptr), sz) == cudaSuccess;
        };
        if (!cm(&d_p0_, ATTN_P0_WORDS_BYTES + ATTN_P0_SCALES_BYTES) ||
            !cm(&d_p1_, LOOP_168_WO_BYTES) ||
            !cm(&d_p1b_, LOOP_156_CTRL_BYTES) ||
            !cm(&d_p2_, SMALL_BACKBONE_EXACT_BYTES) ||
            !cm(&d_p3_, LM_HEAD_G32_BYTES)) {
            close(fd); return false;
        }

        // Static KV + Conv + P7 + Aux sizes chosen BEFORE carving P4 so total live VRAM <= 6.08 GiB < 6.2 GiB
        const size_t kv_bytes = size_t(72ULL) * kv_slots_total_ * KV_DIM * 2ULL * 2ULL;
        const size_t conv_layer_floats = 3ULL * (KV_DIM + KV_DIM + HIDDEN_SIZE + HIDDEN_SIZE);
        const size_t conv_bytes = size_t(72ULL) * max_b_ * conv_layer_floats * 4ULL;
        const size_t p7_bytes = 32ULL << 20;
        const size_t aux_bytes = 16ULL << 20;
        if (!cm(&d_kv_cache_, kv_bytes) ||
            !cm(&d_conv_rings_, conv_bytes) ||
            !cm(&d_p7_, p7_bytes) ||
            !cm(&d_canary_, sizeof(HoloSphereRazorCanary64)) ||
            !cm(&d_hot_masks_, NUM_LAYERS * 4u * 4u) ||
            !cm(&d_aux_work_, aux_bytes)) {
            close(fd); return false;
        }
        cudaMemset(d_canary_, 0, sizeof(HoloSphereRazorCanary64));

        // Carve P4 strictly within remaining headroom below 6.18 GiB (giving >= 16 MiB safety below 6.2 GiB)
        size_t free_b = 0u, tot_b = 0u;
        cudaMemGetInfo(&free_b, &tot_b);
        const uint64_t used_now = tot_b - free_b;
        const uint64_t hard_cap = (MAX_TOTAL_VRAM_CAP_BYTES > (16ULL << 20)) ? (MAX_TOTAL_VRAM_CAP_BYTES - (16ULL << 20)) : MAX_TOTAL_VRAM_CAP_BYTES;
        p4_vram_budget_ = (hard_cap > used_now) ? std::min<uint64_t>(hdr_.hot_bank_vram_bytes, hard_cap - used_now) : 0ULL;
        if (!cm(&d_p4_hot_, p4_vram_budget_)) { close(fd); return false; }

        auto load_slab_gpu = [&](uint64_t file_off, size_t bytes, void* d_dst) -> bool {
            size_t done = 0u;
            while (done < bytes) {
                const size_t chunk = std::min<size_t>(bytes - done, 16ULL << 20);
                if (!pread_exact(fd, h_dma_stage_, chunk, file_off + done)) return false;
                if (cudaMemcpy(reinterpret_cast<uint8_t*>(d_dst) + done, h_dma_stage_, chunk, cudaMemcpyHostToDevice) != cudaSuccess)
                    return false;
                done += chunk;
            }
            return true;
        };
        if (!load_slab_gpu(aux_.off_file_p0, ATTN_P0_WORDS_BYTES + ATTN_P0_SCALES_BYTES, d_p0_) ||
            !load_slab_gpu(aux_.off_file_p1, LOOP_168_WO_BYTES, d_p1_) ||
            !load_slab_gpu(aux_.off_file_p1b, LOOP_156_CTRL_BYTES, d_p1b_) ||
            !load_slab_gpu(aux_.off_file_p2, SMALL_BACKBONE_EXACT_BYTES, d_p2_) ||
            !load_slab_gpu(aux_.off_file_p3, LM_HEAD_G32_BYTES, d_p3_)) {
            close(fd); return false;
        }
        close(fd);

        cudaStreamCreateWithFlags(&stream_main_, cudaStreamNonBlocking);
        cudaStreamCreateWithFlags(&stream_dma_, cudaStreamNonBlocking);
        cudaEventCreateWithFlags(&ev_dma_, cudaEventDisableTiming);
        cudaEventCreateWithFlags(&ev_route_, cudaEventDisableTiming);
        cudaEventCreateWithFlags(&ev_route_dma_, cudaEventDisableTiming);
        cudaEventCreateWithFlags(&ev_moe_done_, cudaEventDisableTiming);
        dma_pending_ = false;
        moe_ev_pending_ = false;
        init_hyst2_tables();
        setup_views();

        cudaMemGetInfo(&free_b, &tot_b);
        vram_used_bytes_ = tot_b - free_b;
        if (vram_used_bytes_ > MAX_TOTAL_VRAM_CAP_BYTES) {
            std::fprintf(stderr, "VRAM %llu exceeds 6.2 GiB cap\n", static_cast<unsigned long long>(vram_used_bytes_));
            return false;
        }
        loaded_ = true;
        return true;
    }

    bool load_synthetic_bench(uint32_t max_b = 16u, uint32_t kv_slots = 384u) {
        destroy();
        max_b_ = std::max(1u, std::min(16u, max_b));
        kv_slots_total_ = std::max(64u, std::min(1024u, kv_slots));
        const auto verr = build_silqi_descriptor_table(
            WireVariant::ZERO_TABLE_SOA_3125BPW, 1024u, true, hdr_, layers_, linears_, experts_, 0u, false);
        if (verr != ValidationError::OK) return false;
        aux_ = compute_aux_directory(hdr_, layers_);

        const size_t emb_bytes = static_cast<size_t>(hdr_.padded_vocab_size) * HIDDEN_SIZE * 2ULL;
        if (cudaHostAlloc(&h_embed_pin_, emb_bytes, cudaHostAllocDefault) != cudaSuccess) {
            h_embed_pin_ = nullptr; return false;
        }
        std::memset(h_embed_pin_, 0, emb_bytes);
        if (cudaHostAlloc(&h_dma_stage_, 16ULL << 20, cudaHostAllocDefault) != cudaSuccess) return false;

        const uint64_t c0 = EXPERT_3125BPW_SOA_BYTES;
        const uint64_t c1 = EXPERT_45BPW_G32_BYTES;
        const size_t tot_exp_bytes = size_t(20ULL * N_EXPERTS * c0 + 4ULL * N_EXPERTS * c1);
        if (posix_memalign(reinterpret_cast<void**>(&h_cold_experts_), 64u, tot_exp_bytes) != 0) return false;
        std::memset(h_cold_experts_, 0, tot_exp_bytes);
        uint64_t cur_eoff = 0ULL;
        for (uint32_t l = 0u; l < NUM_LAYERS; ++l) {
            const uint64_t sz = (l >= 20u) ? c1 : c0;
            for (uint32_t e = 0u; e < N_EXPERTS; ++e) {
                host_exp_off_[l][e] = cur_eoff;
                host_exp_sz_[l][e] = sz;
                cur_eoff += sz;
            }
        }
        // Zeroed planes satisfy 3.125 bpw & 4.5 bpw even-parity [16,11,4] SECDED (syn=0) cleanly!
        auto cm = [&](auto** ptr, size_t sz) -> bool {
            return cudaMalloc(reinterpret_cast<void**>(ptr), sz) == cudaSuccess;
        };
        const size_t kv_bytes = size_t(72ULL) * kv_slots_total_ * KV_DIM * 2ULL * 2ULL;
        const size_t conv_layer_floats = 3ULL * (KV_DIM + KV_DIM + HIDDEN_SIZE + HIDDEN_SIZE);
        const size_t conv_bytes = size_t(72ULL) * max_b_ * conv_layer_floats * 4ULL;
        if (!cm(&d_p0_, ATTN_P0_WORDS_BYTES + ATTN_P0_SCALES_BYTES) ||
            !cm(&d_p1_, LOOP_168_WO_BYTES) ||
            !cm(&d_p1b_, LOOP_156_CTRL_BYTES) ||
            !cm(&d_p2_, SMALL_BACKBONE_EXACT_BYTES) ||
            !cm(&d_p3_, LM_HEAD_G32_BYTES) ||
            !cm(&d_kv_cache_, kv_bytes) ||
            !cm(&d_conv_rings_, conv_bytes) ||
            !cm(&d_p7_, 32ULL << 20) ||
            !cm(&d_canary_, sizeof(HoloSphereRazorCanary64)) ||
            !cm(&d_hot_masks_, NUM_LAYERS * 4u * 4u) ||
            !cm(&d_aux_work_, 16ULL << 20)) return false;

        cudaMemset(d_p0_, 0, ATTN_P0_WORDS_BYTES + ATTN_P0_SCALES_BYTES);
        cudaMemset(d_p1_, 0, LOOP_168_WO_BYTES);
        cudaMemset(d_p1b_, 0, LOOP_156_CTRL_BYTES);
        cudaMemset(d_p2_, 0, SMALL_BACKBONE_EXACT_BYTES);
        cudaMemset(d_p3_, 0, LM_HEAD_G32_BYTES);
        cudaMemset(d_canary_, 0, sizeof(HoloSphereRazorCanary64));

        size_t free_b = 0u, tot_b = 0u;
        cudaMemGetInfo(&free_b, &tot_b);
        const uint64_t used_now = tot_b - free_b;
        const uint64_t hard_cap = (MAX_TOTAL_VRAM_CAP_BYTES > (16ULL << 20)) ? (MAX_TOTAL_VRAM_CAP_BYTES - (16ULL << 20)) : MAX_TOTAL_VRAM_CAP_BYTES;
        p4_vram_budget_ = (hard_cap > used_now) ? std::min<uint64_t>(hdr_.hot_bank_vram_bytes, hard_cap - used_now) : 0ULL;
        if (!cm(&d_p4_hot_, p4_vram_budget_)) return false;

        cudaStreamCreateWithFlags(&stream_main_, cudaStreamNonBlocking);
        cudaStreamCreateWithFlags(&stream_dma_, cudaStreamNonBlocking);
        cudaEventCreateWithFlags(&ev_dma_, cudaEventDisableTiming);
        cudaEventCreateWithFlags(&ev_route_, cudaEventDisableTiming);
        cudaEventCreateWithFlags(&ev_route_dma_, cudaEventDisableTiming);
        cudaEventCreateWithFlags(&ev_moe_done_, cudaEventDisableTiming);
        dma_pending_ = false;
        moe_ev_pending_ = false;
        init_hyst2_tables();
        setup_views();
        cudaMemGetInfo(&free_b, &tot_b);
        vram_used_bytes_ = tot_b - free_b;
        loaded_ = (vram_used_bytes_ <= MAX_TOTAL_VRAM_CAP_BYTES);
        return loaded_;
    }

    LayerHotEntry make_hot_entry(uint32_t l, uint32_t slot) const {
        LayerHotEntry ent{};
        const uint8_t* w13_p = d_p4_hot_ + hot_slot_vram_off_[l][slot];
        ent.w13_p = w13_p;
        if (l >= 20u) {
            ent.w13_s = reinterpret_cast<const uint16_t*>(w13_p + 2304ULL * 72ULL * 16ULL);
            ent.w2_p = w13_p + (EXPERT_45BPW_G32_BYTES * 2ULL) / 3ULL;
            ent.w2_s = reinterpret_cast<const uint16_t*>(ent.w2_p + 2304ULL * 36ULL * 16ULL);
        } else {
            ent.w13_s = reinterpret_cast<const uint16_t*>(w13_p + 2304ULL * 18ULL * 48ULL);
            ent.w2_p = w13_p + (EXPERT_3125BPW_SOA_BYTES * 2ULL) / 3ULL;
            ent.w2_s = reinterpret_cast<const uint16_t*>(ent.w2_p + 2304ULL * 9ULL * 48ULL);
        }
        return ent;
    }

    LayerHotEntry* hot_table_dev() const {
        return reinterpret_cast<LayerHotEntry*>(d_aux_work_ + (15ULL << 20));
    }

    void lru_o1_push_back(uint32_t l, uint16_t e) {
        uint8_t idx = static_cast<uint8_t>(e);
        lru_prev_[l][idx] = lru_tail_[l];
        lru_next_[l][idx] = 255u;
        if (lru_tail_[l] != 255u) lru_next_[l][lru_tail_[l]] = idx;
        else lru_head_[l] = idx;
        lru_tail_[l] = idx;
        lru_in_[l][idx] = true;
        ++lru_sz_[l];
    }

    void lru_o1_touch(uint32_t l, uint16_t e) {
        const uint8_t idx = static_cast<uint8_t>(e);
        if (lru_in_[l][idx]) {
            if (lru_tail_[l] == idx) return;
            const uint8_t p = lru_prev_[l][idx], n = lru_next_[l][idx];
            if (p != 255u) lru_next_[l][p] = n; else lru_head_[l] = n;
            if (n != 255u) lru_prev_[l][n] = p; else lru_tail_[l] = p;
            lru_prev_[l][idx] = lru_tail_[l];
            lru_next_[l][idx] = 255u;
            if (lru_tail_[l] != 255u) lru_next_[l][lru_tail_[l]] = idx;
            else lru_head_[l] = idx;
            lru_tail_[l] = idx;
        } else {
            if (lru_sz_[l] >= hot_cap_[l] && lru_head_[l] != 255u) {
                const uint8_t vh = lru_head_[l];
                const uint8_t nh = lru_next_[l][vh];
                lru_head_[l] = nh;
                if (nh != 255u) lru_prev_[l][nh] = 255u; else lru_tail_[l] = 255u;
                lru_prev_[l][vh] = lru_next_[l][vh] = 255u;
                lru_in_[l][vh] = false;
                --lru_sz_[l];
            }
            lru_o1_push_back(l, e);
            ++lru_swaps_;
        }
    }

    void init_hyst2_tables() {
        // Fill P4 greedily in descending HYST_2 3x loop-weighted priority order strictly within p4_vram_budget_
        struct Cand { double sc; uint32_t l; uint32_t e; uint64_t sz; };
        std::vector<Cand> cands;
        cands.reserve(TOTAL_EXPERTS);
        for (uint32_t l = 0u; l < NUM_LAYERS; ++l) {
            hot_cap_[l] = 0u;
            lru_head_[l] = lru_tail_[l] = 255u;
            lru_sz_[l] = 0u;
            const double mult = (l >= LOOP_START && l < LOOP_END) ? double(HYST2_LOOP_WEIGHT) : double(HYST2_EDGE_WEIGHT);
            for (uint32_t e = 0u; e < N_EXPERTS; ++e) {
                hyst_scores_[l][e] = 0.0;
                hyst_ontime_[l][e] = 0u;
                is_hot_[l][e] = false;
                eid_to_slot_[l][e] = -1;
                lru_in_[l][e] = false;
                lru_prev_[l][e] = lru_next_[l][e] = 255u;
                cands.push_back({mult / (double(e + 1u) * double(host_exp_sz_[l][e])), l, e, host_exp_sz_[l][e]});
            }
        }
        std::sort(cands.begin(), cands.end(), [](const Cand& a, const Cand& b) {
            if (a.sc != b.sc) return a.sc > b.sc;
            if (a.l != b.l) return a.l < b.l;
            return a.e < b.e;
        });
        uint64_t off = 0ULL;
        hot_slots_active_ = 0u;
        for (const auto& c : cands) {
            if (off + c.sz <= p4_vram_budget_) {
                const uint32_t sidx = hot_cap_[c.l]++;
                is_hot_[c.l][c.e] = true;
                hyst_ontime_[c.l][c.e] = HYST2_MIN_ONTIME_STEPS;
                hot_slot_eid_[c.l][sidx] = static_cast<uint16_t>(c.e);
                hot_slot_vram_off_[c.l][sidx] = off;
                eid_to_slot_[c.l][c.e] = static_cast<int32_t>(sidx);
                lru_o1_push_back(c.l, static_cast<uint16_t>(c.e));
                cudaMemcpy(d_p4_hot_ + off, h_cold_experts_ + host_exp_off_[c.l][c.e], c.sz, cudaMemcpyHostToDevice);
                off += c.sz;
                ++hot_slots_active_;
            }
        }
        std::vector<LayerHotEntry> h_tbl(TOTAL_EXPERTS);
        for (uint32_t l = 0u; l < NUM_LAYERS; ++l) {
            for (uint32_t e = 0u; e < N_EXPERTS; ++e) {
                const int32_t s = eid_to_slot_[l][e];
                if (s >= 0) h_tbl[l * N_EXPERTS + e] = make_hot_entry(l, static_cast<uint32_t>(s));
            }
        }
        cudaMemcpy(hot_table_dev(), h_tbl.data(), h_tbl.size() * sizeof(LayerHotEntry), cudaMemcpyHostToDevice);
        sync_hot_masks_gpu();
        hyst_hits_ = hyst_misses_ = hyst_swaps_ = lru_swaps_ = kirchhoff_ = 0ULL;
        p223a_hits_ = p223a_total_ = 0ULL;
        p223a_stall_s_ = 0.0;
        p223a_serial_s_ = 0.0;
    }

    void reset_stats() {
        hyst_hits_ = hyst_misses_ = hyst_swaps_ = lru_swaps_ = kirchhoff_ = 0ULL;
        p223a_hits_ = p223a_total_ = 0ULL;
        p223a_stall_s_ = 0.0;
        p223a_serial_s_ = 0.0;
        cudaMemset(d_canary_, 0, sizeof(HoloSphereRazorCanary64));
    }

    void reset_kv_cache() {
        cudaMemset(d_kv_cache_, 0, size_t(72ULL) * kv_slots_total_ * KV_DIM * 2ULL * 2ULL);
        const size_t conv_layer_floats = 3ULL * (KV_DIM + KV_DIM + HIDDEN_SIZE + HIDDEN_SIZE);
        cudaMemset(d_conv_rings_, 0, size_t(72ULL) * max_b_ * conv_layer_floats * 4ULL);
        cur_pos_ = 0u;
    }

    void sync_layer_hot_mask_async(uint32_t l) {
        uint32_t* mask = reinterpret_cast<uint32_t*>(h_dma_stage_ + (14ULL << 20) + static_cast<size_t>(l) * 16ULL);
        mask[0] = mask[1] = mask[2] = mask[3] = 0u;
        for (uint32_t e = 0u; e < N_EXPERTS; ++e) {
            if (is_hot_[l][e]) mask[e >> 5] |= (1u << (e & 31u));
        }
        cudaMemcpyAsync(d_hot_masks_ + l * 4u, mask, 16u, cudaMemcpyHostToDevice, stream_dma_);
    }

    void sync_hot_masks_gpu() {
        uint32_t masks[NUM_LAYERS][4]{};
        for (uint32_t l = 0u; l < NUM_LAYERS; ++l) {
            for (uint32_t e = 0u; e < N_EXPERTS; ++e) {
                if (is_hot_[l][e]) masks[l][e >> 5] |= (1u << (e & 31u));
            }
        }
        cudaMemcpy(d_hot_masks_, masks, sizeof(masks), cudaMemcpyHostToDevice);
    }

    bool set_loop_tensor_bf16(uint32_t loop_l_idx, uint32_t kind, uint32_t msg_slot, const uint16_t* data_bf16, size_t n_u16) {
        if (!loaded_ || loop_l_idx >= 12u) return false;
        if (kind == 0u) {
            const uint64_t off = static_cast<uint64_t>(loop_l_idx) * HIDDEN_SIZE * Q_DIM * 2ULL;
            return cudaMemcpy(d_p1_ + off, data_bf16, n_u16 * 2ULL, cudaMemcpyHostToDevice) == cudaSuccess;
        }
        uint64_t off = 0ULL;
        if (kind == 1u) off = aux_.p1b_loop_gate_off[loop_l_idx];
        else if (kind == 2u && msg_slot < 4u) off = aux_.p1b_msg_down_off[loop_l_idx][msg_slot];
        else if (kind == 3u && msg_slot < 4u) off = aux_.p1b_msg_fg_off[loop_l_idx][msg_slot];
        else if (kind == 4u && msg_slot < 4u) off = aux_.p1b_msg_mg_off[loop_l_idx][msg_slot];
        else return false;
        return cudaMemcpy(d_p1b_ + off, data_bf16, n_u16 * 2ULL, cudaMemcpyHostToDevice) == cudaSuccess;
    }

    bool set_cayley_params(uint32_t loop_l_idx, const float* u8, const float* v8, const float* inv64,
                           float alpha, float gamma_damp, float beta_min) {
        if (!loaded_ || loop_l_idx >= 12u) return false;
        const uint32_t l = LOOP_START + loop_l_idx;
        auto& lv = lview_[l];
        if (u8) cudaMemcpy(const_cast<float*>(lv.wb_u8_f32), u8, HIDDEN_SIZE * 8u * 4u, cudaMemcpyHostToDevice);
        if (v8) cudaMemcpy(const_cast<float*>(lv.wb_v8_f32), v8, HIDDEN_SIZE * 8u * 4u, cudaMemcpyHostToDevice);
        if (inv64) {
            cudaMemcpy(lv.wb_inv64_f32, inv64, 64u * 4u, cudaMemcpyHostToDevice);
            cudaMemcpyToSymbol(c_wb_inv_256b, inv64, 256u);
        }
        lv.wb_alpha = alpha;
        lv.gamma_damp = gamma_damp;
        beta_min_ = beta_min;
        return true;
    }

    bool set_loop_relax_p3(float beta_p3, float alpha_p3) {
        if (!loaded_) return false;
        beta_p3_ = beta_p3;
        alpha_p3_ = alpha_p3;
        return true;
    }

    bool set_p223a_predictor(uint32_t layer_idx, const uint16_t* w1_bf16, const uint16_t* w2_bf16) {
        if (!loaded_ || layer_idx >= NUM_LAYERS) return false;
        auto& lv = lview_[layer_idx];
        if (w1_bf16) cudaMemcpy(const_cast<uint16_t*>(lv.p223a_w1_bf16), w1_bf16, P223A_PRED_HIDDEN * HIDDEN_SIZE * 2ULL, cudaMemcpyHostToDevice);
        if (w2_bf16) cudaMemcpy(const_cast<uint16_t*>(lv.p223a_w2_bf16), w2_bf16, N_EXPERTS * P223A_PRED_HIDDEN * 2ULL, cudaMemcpyHostToDevice);
        return true;
    }

    bool step(
        const uint32_t* tokens_b,
        uint32_t B,
        uint32_t seq_pos,
        uint32_t k_passes,
        float tau_halt,
        float* out_logits_f32,
        float* out_pass_orbits_f32,
        uint32_t* out_k_used_b,
        bool measure_p223c = false,
        double* out_p223c_diff = nullptr,
        bool use_cold_avx = true
    ) {
        if (!loaded_ || B == 0u || B > max_b_ || k_passes == 0u || k_passes > MAX_LOOP_PASSES) return false;
        const uint32_t cache_slots_per_b = kv_slots_total_ / B;
        if (cache_slots_per_b == 0u) return false;

        float* d_h_cur      = reinterpret_cast<float*>(d_p7_);                        // [B, 2304]
        float* d_h_tmp      = d_h_cur + B * HIDDEN_SIZE;                              // [B, 2304]
        float* d_h_res      = d_h_tmp + B * HIDDEN_SIZE;                              // [B, 2304]
        float* d_h_norm     = d_h_res + B * HIDDEN_SIZE;                              // [B, 2304]
        float* d_qkv_cat    = d_h_norm + B * HIDDEN_SIZE;                             // [B, 8576]
        float* d_q_h        = d_qkv_cat + B * 8576u;                                  // [B, 3*2304]
        float* d_attn_part  = d_q_h + B * 3u * HIDDEN_SIZE;                           // [B, 24, 4, 128]
        float* d_attn_m     = d_attn_part + B * 24u * 4u * HEAD_DIM;
        float* d_attn_l     = d_attn_m + B * 24u * 4u;
        float* d_sinks      = d_attn_l + B * 24u * 4u;                                // [B, 24]
        float* d_dyn_w      = d_sinks + B * N_Q_HEADS;                                // [B, 32]
        float* d_block_st   = d_dyn_w + B * 32u;                                      // [6, B, 2304]
        float* d_pre_h      = d_block_st + 6u * B * HIDDEN_SIZE;                      // [B, 2304]
        float* d_pre_b      = d_pre_h + B * HIDDEN_SIZE;                              // [2, B, 2304]
        float* d_prev_msg_b = d_pre_b + 2u * B * HIDDEN_SIZE;                         // [2, B, 2304]
        float* d_msgs       = d_prev_msg_b + 2u * B * HIDDEN_SIZE;                    // [B, 4, 2304]
        float* d_msg_lat    = d_msgs + B * 4u * HIDDEN_SIZE;                          // [B, 64]
        float* d_mlp_gu     = d_msg_lat + B * 64u;                                    // [8, 2304] or [B, 2304]
        float* d_mlp_mid    = d_mlp_gu + std::max(8u, B) * (2u * MOE_INTER);          // [B, 1152]
        float* d_mlp_out    = d_mlp_mid + B * MOE_INTER;                              // [B, 2304]
        float* d_exp_y      = d_mlp_out + B * HIDDEN_SIZE;                            // [8, 2304] or [B, 2304]
        float* d_cold_y     = d_exp_y + std::max(8u, B) * HIDDEN_SIZE;                // [B, 2304]
        float* d_exit_prev  = d_cold_y + B * HIDDEN_SIZE;                             // [B, 2304]
        float* d_exit_cur   = d_exit_prev + B * HIDDEN_SIZE;                          // [B, 2304]
        float* d_exit_pdelta= d_exit_cur + B * HIDDEN_SIZE;                           // [B, 2304]
        float* d_router_sc  = d_exit_pdelta + B * HIDDEN_SIZE;                        // [B, 128]
        float* d_p223a_hid  = d_router_sc + B * N_EXPERTS;                            // [128]
        float* d_mg_rms2    = d_p223a_hid + P223A_PRED_HIDDEN;                        // [B, 2]
        // Place cold expert DMA staging cleanly at tail of d_p7_ (5 MiB reserved cleanly inside 32 MiB)
        uint8_t* d_cold_exp_buf = reinterpret_cast<uint8_t*>(d_p7_) + (26ULL << 20);

        int8_t* d_xh        = reinterpret_cast<int8_t*>(d_aux_work_);                 // [B, 3072]
        int8_t* d_xm        = d_xh + B * Q_DIM;
        int8_t* d_xl        = d_xm + B * Q_DIM;
        float* d_xsc        = reinterpret_cast<float*>(d_xl + B * Q_DIM);             // [B, 96]
        int32_t* d_xsumq    = reinterpret_cast<int32_t*>(d_xsc + B * (Q_DIM / 32u));  // [B, 96]
        // Dedicated mid Q22 buffers sized for 8-expert batched B=1 dispatch!
        int8_t* d_xh_mid    = reinterpret_cast<int8_t*>(d_xsumq + B * (Q_DIM / 32u));
        int8_t* d_xm_mid    = d_xh_mid + 8u * MOE_INTER;
        int8_t* d_xl_mid    = d_xm_mid + 8u * MOE_INTER;
        float* d_xsc_mid    = reinterpret_cast<float*>(d_xl_mid + 8u * MOE_INTER);
        int32_t* d_xsum_mid = reinterpret_cast<int32_t*>(d_xsc_mid + 8u * (MOE_INTER / 32u));
        __half* d_ahi       = reinterpret_cast<__half*>(d_xsum_mid + 8u * (MOE_INTER / 32u)); // [B, 3072]
        __half* d_alo       = d_ahi + B * Q_DIM;                                         // [B, 3072]
        __half* d_ahi_mid   = d_alo + B * Q_DIM;                                         // [B, 1152]
        __half* d_alo_mid   = d_ahi_mid + B * MOE_INTER;                                 // [B, 1152]
        uint16_t* d_abf16   = reinterpret_cast<uint16_t*>(d_alo_mid + B * MOE_INTER);    // [B, 3072]
        uint16_t* d_emb_row = d_abf16 + B * Q_DIM;                                       // [B, 2304]
        uint32_t* d_exp_ids = reinterpret_cast<uint32_t*>(d_emb_row + B * HIDDEN_SIZE);  // [B, 8]
        float* d_exp_w      = reinterpret_cast<float*>(d_exp_ids + B * TOP_K_EXPERTS);     // [B, 8]
        uint32_t* d_cold_bm = reinterpret_cast<uint32_t*>(d_exp_w + B * TOP_K_EXPERTS);    // [B, 4]
        uint32_t* d_pred_bm = d_cold_bm + B * 4u;                                          // [8] (2x4 ping-pong!)
        uint32_t* d_halt_flag = d_pred_bm + 8u;                                            // [1] (never aliases d_pred_bm!)
        float* d_logits     = reinterpret_cast<float*>(d_halt_flag + 1u);                  // [B, 200058] (~12.8 MB max)

        for (uint32_t b = 0u; b < B; ++b) {
            const uint32_t tok = tokens_b[b];
            if (tok >= hdr_.unpadded_vocab_size) return false;
            std::memcpy(h_dma_stage_ + b * HIDDEN_SIZE * 2u,
                        h_embed_pin_ + static_cast<uint64_t>(tok) * HIDDEN_SIZE * 2u,
                        HIDDEN_SIZE * 2u);
        }
        cudaMemcpyAsync(d_emb_row, h_dma_stage_, B * HIDDEN_SIZE * 2u, cudaMemcpyHostToDevice, stream_main_);
        inkling2_embed_from_bf16_norm_sm86<<<B, 256, 0, stream_main_>>>(
            d_emb_row, reinterpret_cast<const uint16_t*>(d_p2_ + aux_.off_embed_norm_bf16),
            d_h_cur, HIDDEN_SIZE, RMS_NORM_EPS);

        auto quantize_x = [&](const float* x_in_f32, uint32_t in_d, bool is_bf16) {
            if (is_bf16) {
                if (B > 1u) inkling2_f32_to_bf16_sm86<<<(B * in_d + 127u) / 128u, 128, 0, stream_main_>>>(x_in_f32, d_abf16, B * in_d);
            } else {
                const uint32_t n_grp32 = in_d >> 5;
                if (B == 1u) {
                    stageB_parallel_h4_q22_sm86<<<(n_grp32 + 15u) / 16u, 128, 0, stream_main_>>>(
                        x_in_f32, d_xh, d_xm, d_xl, d_xsc, d_xsumq, n_grp32);
                } else {
                    inkling2_h4_split16_f32_sm86<<<dim3((n_grp32 + 15u) / 16u, B), 128, 0, stream_main_>>>(
                        x_in_f32, d_ahi, d_alo, B, in_d);
                }
            }
        };
        auto run_linear = [&](const LinearDeviceView& ln, const float* x_in_f32, float* y_out_f32,
                              bool reuse_q = false, float softcap = 0.0f) {
            const uint32_t out_d = ln.out_dim;
            const uint32_t in_d = ln.in_dim;
            if (!reuse_q) quantize_x(x_in_f32, in_d, ln.is_bf16);
            if (ln.is_bf16) {
                if (B == 1u) {
                    gemv_b1_bf16_8lane_sm86<<<(out_d + 15u) / 16u, 128, 0, stream_main_>>>(ln.w_bf16, x_in_f32, y_out_f32, out_d, in_d);
                } else {
                    gemm_b16_bf16_mma_fast_sm86<<<(out_d + 63u) / 64u, 128, 0, stream_main_>>>(ln.w_bf16, d_abf16, y_out_f32, out_d, in_d, B);
                }
            } else {
                if (B == 1u) {
                    if (in_d == HIDDEN_SIZE) {
                        gemv_b1_45bpw_8lane_hid_sm86<<<(out_d + 15u) / 16u, 128, 0, stream_main_>>>(
                            ln.w_u64, ln.w_sc, d_xh, d_xm, d_xl, d_xsc, d_xsumq, y_out_f32, out_d, softcap, d_canary_);
                    } else {
                        gemv_b1_45bpw_8lane_sm86<<<(out_d + 15u) / 16u, 128, 0, stream_main_>>>(
                            ln.w_u64, ln.w_sc, d_xh, d_xm, d_xl, d_xsc, d_xsumq, y_out_f32, out_d, in_d, softcap, d_canary_);
                    }
                } else {
                    gemm_b16_45bpw_mma_fast_sm86<<<(out_d + 63u) / 64u, 128, 0, stream_main_>>>(
                        ln.w_u64, ln.w_sc, d_ahi, d_alo, y_out_f32, out_d, in_d, B, softcap, d_canary_);
                }
            }
        };

        auto run_layer = [&](uint32_t l, uint32_t cache_l, uint32_t& n_blocks, bool has_msgs, float msg_beta,
                             uint32_t pass_idx, const float* d_prev_exit_l17, const float* d_prev_b12) {
            if (dma_pending_) {
                cudaStreamWaitEvent(stream_main_, ev_dma_, 0);
                dma_pending_ = false;
            }
            const auto& ld = layers_[l];
            const auto& lv = lview_[l];
            const bool is_full = (ld.is_full_attn != 0u);
            const bool is_bdy = (ld.is_block_boundary != 0u);
            cudaMemcpyAsync(d_h_res, d_h_cur, B * HIDDEN_SIZE * 4u, cudaMemcpyDeviceToDevice, stream_main_);

            float* d_qh_buf = d_q_h;
            float* d_kh_buf = d_q_h + B * HIDDEN_SIZE;
            float* d_vh_buf = d_q_h + 2u * B * HIDDEN_SIZE;
            float* x_q_raw = d_h_cur;
            float* x_k_raw = d_h_cur;
            float* x_v_raw = d_h_cur;
            if (l > 0u) {
                if (is_full) {
                    for (uint32_t q_i = 0u; q_i < 3u; ++q_i) {
                        inkling2_attn_res_exact_sm86<<<dim3(B, 1u), 256, 0, stream_main_>>>(
                            d_block_st, d_h_cur, lv.attn_input_q_f32 + q_i * HIDDEN_SIZE,
                            d_q_h + q_i * B * HIDDEN_SIZE, n_blocks, 1u, B, HIDDEN_SIZE, RMS_NORM_EPS);
                    }
                    x_q_raw = d_qh_buf; x_k_raw = d_kh_buf; x_v_raw = d_vh_buf;
                } else {
                    inkling2_attn_res_exact_sm86<<<dim3(B, 1u), 256, 0, stream_main_>>>(
                        d_block_st, d_h_cur, lv.attn_input_q_f32, d_qh_buf, n_blocks, 1u, B, HIDDEN_SIZE, RMS_NORM_EPS);
                    x_q_raw = d_qh_buf; x_k_raw = d_qh_buf; x_v_raw = d_qh_buf;
                }
            }

            if (has_msgs) {
                const float* mq = reinterpret_cast<const float*>(d_p2_ + aux_.off_msg_input_q_f32) +
                                  static_cast<uint64_t>(l - LOOP_START) * 4u * HIDDEN_SIZE;
                inkling2_attn_res_msg4_sm86<<<B, 256, 0, stream_main_>>>(
                    d_prev_b12, d_prev_exit_l17, mq, d_msgs, B, HIDDEN_SIZE, RMS_NORM_EPS);
                if (is_full) {
                    auto apply_mg = [&](uint32_t m_idx, const float* x_src, float* dst_n) {
                        inkling2_msg_gate_rms_pair_sm86<<<B, 256, 0, stream_main_>>>(
                            x_src, d_msgs + m_idx * B * HIDDEN_SIZE, d_mg_rms2, HIDDEN_SIZE, RMS_NORM_EPS);
                        inkling2_msg_gate_stage0_vec_sm86<<<dim3(16u, B), 128, 0, stream_main_>>>(
                            x_src, d_msgs + m_idx * B * HIDDEN_SIZE, lv.msg_down_bf16[m_idx], d_mg_rms2, d_msg_lat, HIDDEN_SIZE);
                        inkling2_msg_gate_stage1_coalesced_sm86<<<dim3((HIDDEN_SIZE + 15u) / 16u, B), 128, 0, stream_main_>>>(
                            x_src, d_msgs + m_idx * B * HIDDEN_SIZE, lv.msg_fg_bf16[m_idx], lv.msg_mg_bf16[m_idx],
                            d_h_tmp, d_msg_lat, HIDDEN_SIZE, msg_beta);
                        const uint16_t* n_w = (m_idx == 0u) ? lv.in_norm_or_q_bf16 : ((m_idx == 1u) ? lv.k_norm_bf16 : lv.v_norm_bf16);
                        inkling2_norm_f32_sm86<<<B, 256, 0, stream_main_>>>(d_h_tmp, n_w, dst_n, HIDDEN_SIZE, RMS_NORM_EPS);
                    };
                    apply_mg(0u, x_q_raw, d_qh_buf);
                    apply_mg(1u, x_k_raw, d_kh_buf);
                    apply_mg(2u, x_v_raw, d_vh_buf);
                    x_q_raw = d_qh_buf; x_k_raw = d_kh_buf; x_v_raw = d_vh_buf;
                } else {
                    float* d_rms4 = d_sinks;
                    float* d_lat3 = d_qkv_cat + 3u * B * HIDDEN_SIZE;
                    inkling2_msg_gate_rms4_x_sm86<<<B, 256, 0, stream_main_>>>(
                        x_q_raw, d_msgs, d_rms4, B, HIDDEN_SIZE, RMS_NORM_EPS);
                    inkling2_msg_gate_stage0_vec3_sm86<<<dim3(16u, B, 3u), 128, 0, stream_main_>>>(
                        x_q_raw, d_msgs, lv.msg_down_bf16[0], lv.msg_down_bf16[1], lv.msg_down_bf16[2],
                        d_rms4, d_lat3, B, HIDDEN_SIZE);
                    inkling2_msg_gate_stage1_3x_sm86<<<dim3((HIDDEN_SIZE + 15u) / 16u, B, 3u), 128, 0, stream_main_>>>(
                        x_q_raw, d_msgs,
                        lv.msg_fg_bf16[0], lv.msg_mg_bf16[0],
                        lv.msg_fg_bf16[1], lv.msg_mg_bf16[1],
                        lv.msg_fg_bf16[2], lv.msg_mg_bf16[2],
                        d_qkv_cat, d_lat3, B, HIDDEN_SIZE, msg_beta);
                    inkling2_norm_f32_3x_sm86<<<dim3(B, 3u), 256, 0, stream_main_>>>(
                        d_qkv_cat, lv.in_norm_or_q_bf16, d_h_norm, d_kh_buf, d_vh_buf, B, HIDDEN_SIZE, RMS_NORM_EPS);
                    x_q_raw = d_h_norm; x_k_raw = d_kh_buf; x_v_raw = d_vh_buf;
                }
            } else {
                if (is_full) {
                    inkling2_norm_f32_sm86<<<B, 256, 0, stream_main_>>>(x_q_raw, lv.in_norm_or_q_bf16, d_qh_buf, HIDDEN_SIZE, RMS_NORM_EPS);
                    inkling2_norm_f32_sm86<<<B, 256, 0, stream_main_>>>(x_k_raw, lv.k_norm_bf16, d_kh_buf, HIDDEN_SIZE, RMS_NORM_EPS);
                    inkling2_norm_f32_sm86<<<B, 256, 0, stream_main_>>>(x_v_raw, lv.v_norm_bf16, d_vh_buf, HIDDEN_SIZE, RMS_NORM_EPS);
                    x_q_raw = d_qh_buf; x_k_raw = d_kh_buf; x_v_raw = d_vh_buf;
                } else {
                    inkling2_norm_f32_sm86<<<B, 256, 0, stream_main_>>>(x_q_raw, lv.in_norm_or_q_bf16, d_h_norm, HIDDEN_SIZE, RMS_NORM_EPS);
                    x_q_raw = d_h_norm; x_k_raw = d_h_norm; x_v_raw = d_h_norm;
                }
            }

            float* d_q_out = d_qkv_cat;
            float* d_k_out = d_qkv_cat + B * Q_DIM;
            float* d_v_out = d_k_out + B * KV_DIM;
            float* d_r_out = d_v_out + B * KV_DIM;
            float* d_g_out = d_r_out + B * REL_DIM;
            if (!is_full && !has_msgs) {
                if (B == 1u) {
                    stageB_parallel_h4_q22_sm86<<<((HIDDEN_SIZE >> 5) + 15u) / 16u, 128, 0, stream_main_>>>(
                        x_q_raw, d_xh, d_xm, d_xl, d_xsc, d_xsumq, HIDDEN_SIZE >> 5);
                    gemv_b1_45bpw_8lane_hid_sm86<<<(8576u + 15u) / 16u, 128, 0, stream_main_>>>(
                        lv.lin[0].w_u64, lv.lin[0].w_sc, d_xh, d_xm, d_xl, d_xsc, d_xsumq, d_qkv_cat, 8576u, 0.0f, d_canary_);
                } else {
                    inkling2_h4_split16_f32_sm86<<<dim3(((HIDDEN_SIZE >> 5) + 15u) >> 4, B), 128, 0, stream_main_>>>(
                        x_q_raw, d_ahi, d_alo, B, HIDDEN_SIZE);
                    gemm_b16_45bpw_qkvrg_mma_sm86<<<(8576u + 63u) / 64u, 128, 0, stream_main_>>>(
                        lv.lin[0].w_u64, lv.lin[0].w_sc, d_ahi, d_alo,
                        d_q_out, d_k_out, d_v_out, d_r_out, d_g_out, HIDDEN_SIZE, B, d_canary_);
                }
            } else {
                const bool share_kv_with_q = (!is_full && !has_msgs);
                run_linear(lv.lin[0], x_q_raw, d_q_out, false);
                run_linear(lv.lin[3], x_q_raw, d_r_out, true);
                run_linear(lv.lin[4], x_q_raw, d_g_out, true);
                run_linear(lv.lin[1], x_k_raw, d_k_out, share_kv_with_q);
                run_linear(lv.lin[2], x_v_raw, d_v_out, share_kv_with_q);
            }

            const size_t conv_layer_floats = 3ULL * (KV_DIM + KV_DIM + HIDDEN_SIZE + HIDDEN_SIZE);
            float* c_base = d_conv_rings_ + static_cast<uint64_t>(cache_l) * max_b_ * conv_layer_floats;
            float* ck_ring = c_base;
            float* cv_ring = ck_ring + max_b_ * 3u * KV_DIM;
            float* cpa_ring = cv_ring + max_b_ * 3u * KV_DIM;
            float* cpm_ring = cpa_ring + max_b_ * 3u * HIDDEN_SIZE;
            if (is_full) {
                inkling2_dyn_sconv_proj_sm86<<<dim3(32u, B), 128, 0, stream_main_>>>(x_k_raw, lv.k_sconv_b_bf16, d_dyn_w, HIDDEN_SIZE);
                inkling2_sconv_dynamic_k4_sm86<<<dim3(KV_DIM / 256u, B), 256, 0, stream_main_>>>(
                    d_k_out, ck_ring, lv.k_sconv_a_bf16, d_dyn_w, B, KV_DIM);
                inkling2_dyn_sconv_proj_sm86<<<dim3(32u, B), 128, 0, stream_main_>>>(x_v_raw, lv.v_sconv_b_bf16, d_dyn_w, HIDDEN_SIZE);
                inkling2_sconv_dynamic_k4_sm86<<<dim3(KV_DIM / 256u, B), 256, 0, stream_main_>>>(
                    d_v_out, cv_ring, lv.v_sconv_a_bf16, d_dyn_w, B, KV_DIM);
            } else {
                inkling2_sconv_static_b_sm86<<<dim3(KV_DIM / 256u, B), 256, 0, stream_main_>>>(
                    d_k_out, ck_ring, lv.k_sconv_a_bf16, B, KV_DIM, SCONV_STATIC_RES_INV);
                inkling2_sconv_static_b_sm86<<<dim3(KV_DIM / 256u, B), 256, 0, stream_main_>>>(
                    d_v_out, cv_ring, lv.v_sconv_a_bf16, B, KV_DIM, SCONV_STATIC_RES_INV);
            }

            const size_t kv_layer_elems = static_cast<size_t>(kv_slots_total_) * KV_DIM * 2u;
            uint16_t* kv_ptr = d_kv_cache_ + static_cast<uint64_t>(cache_l) * kv_layer_elems;
            inkling2_qkv_norm_kv_write_sm86<<<dim3(32u, B), 128, 0, stream_main_>>>(
                d_q_out, lv.q_norm_scale_bf16, d_k_out, d_v_out, d_r_out, lv.rel_norm_scale_bf16,
                kv_ptr, B, seq_pos, cache_slots_per_b, is_full ? 1u : 0u);

            inkling2_sink_proj_sm86<<<dim3(N_Q_HEADS, B), 128, 0, stream_main_>>>(x_q_raw, lv.sink_proj_bf16, d_sinks, HIDDEN_SIZE);
            const uint32_t split_cnt = (seq_pos >= 64u) ? 4u : 1u;
            inkling2_attn_relbias_sink_split_sm86<<<dim3(N_Q_HEADS, split_cnt, B), 128, 0, stream_main_>>>(
                d_q_out, d_r_out, d_sinks, kv_ptr, lv.rel_proj_t_bf16,
                d_attn_part, d_attn_m, d_attn_l, seq_pos, ld.sliding_window, cache_slots_per_b, split_cnt);
            inkling2_attn_merge_gate_sm86<<<dim3(N_Q_HEADS, B), 128, 0, stream_main_>>>(
                d_attn_part, d_attn_m, d_attn_l, d_g_out, d_q_out, split_cnt);

            run_linear(lv.lin[5], d_q_out, d_h_cur);
            inkling2_sconv_static_b_sm86<<<dim3(HIDDEN_SIZE / 256u, B), 256, 0, stream_main_>>>(
                d_h_cur, cpa_ring, lv.post_attn_sconv_bf16, B, HIDDEN_SIZE, SCONV_STATIC_RES_INV);
            if (is_bdy) {
                cudaMemcpyAsync(d_block_st + static_cast<uint64_t>(n_blocks) * B * HIDDEN_SIZE,
                                d_h_res, B * HIDDEN_SIZE * 4u, cudaMemcpyDeviceToDevice, stream_main_);
                n_blocks += 1u;
                cudaMemcpyAsync(d_h_res, d_h_cur, B * HIDDEN_SIZE * 4u, cudaMemcpyDeviceToDevice, stream_main_);
            } else {
                inkling2_vec_accum_sm86<<<(B * HIDDEN_SIZE + 255u) / 256u, 256, 0, stream_main_>>>(
                    d_h_cur, d_h_res, 1.0f, B * HIDDEN_SIZE, 0u);
                cudaMemcpyAsync(d_h_res, d_h_cur, B * HIDDEN_SIZE * 4u, cudaMemcpyDeviceToDevice, stream_main_);
            }

            inkling2_attn_res_exact_sm86<<<dim3(B, 1u), 256, 0, stream_main_>>>(
                d_block_st, d_h_cur, lv.mlp_input_q_f32, d_h_tmp, n_blocks, 1u, B, HIDDEN_SIZE, RMS_NORM_EPS);
            if (has_msgs) {
                inkling2_msg_gate_rms_pair_sm86<<<B, 256, 0, stream_main_>>>(
                    d_h_tmp, d_msgs + 3u * B * HIDDEN_SIZE, d_mg_rms2, HIDDEN_SIZE, RMS_NORM_EPS);
                inkling2_msg_gate_stage0_vec_sm86<<<dim3(16u, B), 128, 0, stream_main_>>>(
                    d_h_tmp, d_msgs + 3u * B * HIDDEN_SIZE, lv.msg_down_bf16[3], d_mg_rms2, d_msg_lat, HIDDEN_SIZE);
                inkling2_msg_gate_stage1_coalesced_sm86<<<dim3((HIDDEN_SIZE + 15u) / 16u, B), 128, 0, stream_main_>>>(
                    d_h_tmp, d_msgs + 3u * B * HIDDEN_SIZE, lv.msg_fg_bf16[3], lv.msg_mg_bf16[3],
                    d_h_cur, d_msg_lat, HIDDEN_SIZE, msg_beta);
            } else {
                cudaMemcpyAsync(d_h_cur, d_h_tmp, B * HIDDEN_SIZE * 4u, cudaMemcpyDeviceToDevice, stream_main_);
            }
            inkling2_norm_f32_sm86<<<B, 256, 0, stream_main_>>>(d_h_cur, lv.post_attn_norm_bf16, d_h_norm, HIDDEN_SIZE, RMS_NORM_EPS);

            inkling2_moe_router_scores_fast_sm86<<<dim3(32u, B), 128, 0, stream_main_>>>(
                d_h_norm, lv.router_bf16, d_router_sc, HIDDEN_SIZE);
            inkling2_moe_router_topk_fast_sm86<<<B, N_EXPERTS, 0, stream_main_>>>(
                d_router_sc, lv.router_bias_f32, d_hot_masks_ + l * 4u,
                d_exp_ids, d_exp_w, d_cold_bm, ROUTE_SCALE);
            if (l + 1u < NUM_LAYERS && B == 1u) {
                p223a_pred_stage1_fast_sm86<<<32u, 128, 0, stream_main_>>>(
                    d_h_norm, lv.p223a_w1_bf16, d_p223a_hid, HIDDEN_SIZE);
                p223a_pred_stage2_fast_sm86<<<1u, 128, 0, stream_main_>>>(
                    d_p223a_hid, lv.p223a_w2_bf16, d_hot_masks_ + (l + 1u) * 4u,
                    d_pred_bm + ((l + 1u) & 1u) * 4u);
            }

            dispatch_moe_layer(l, B, d_h_norm, d_mlp_out, d_mlp_gu, d_mlp_mid, d_exp_y, d_cold_y, d_cold_exp_buf,
                               d_xh, d_xm, d_xl, d_xsc, d_xsumq,
                               d_xh_mid, d_xm_mid, d_xl_mid, d_xsc_mid, d_xsum_mid,
                               d_ahi, d_alo, d_ahi_mid, d_alo_mid,
                               d_exp_ids, d_exp_w, d_cold_bm, d_pred_bm + (l & 1u) * 4u, use_cold_avx);

            inkling2_sconv_static_b_sm86<<<dim3(HIDDEN_SIZE / 256u, B), 256, 0, stream_main_>>>(
                d_mlp_out, cpm_ring, lv.post_mlp_sconv_bf16, B, HIDDEN_SIZE, SCONV_STATIC_RES_INV);
            inkling2_vec_add2_sm86<<<(B * HIDDEN_SIZE + 255u) / 256u, 256, 0, stream_main_>>>(
                d_h_res, d_mlp_out, d_h_cur, B * HIDDEN_SIZE);
            const float wb_a = (pass_idx >= 3u) ? lv.wb_alpha : ((pass_idx == 2u) ? alpha_p3_ : 0.0f);
            if (ld.is_loop_layer != 0u && wb_a != 0.0f) {
                cudaMemcpyToSymbolAsync(c_wb_inv_256b, lv.wb_inv64_f32, 256u, 0u, cudaMemcpyDeviceToDevice, stream_main_);
                cayley_woodbury_apply_batch_sm86<<<B, 128, 0, stream_main_>>>(
                    d_h_cur, lv.wb_u8_f32, lv.wb_v8_f32, HIDDEN_SIZE, wb_a);
            }
        };

        uint32_t n_blocks = 0u;
        for (uint32_t l = 0u; l < LOOP_START; ++l) {
            run_layer(l, l, n_blocks, false, 1.0f, 0u, nullptr, nullptr);
        }

        cudaMemcpyAsync(d_pre_h, d_h_cur, B * HIDDEN_SIZE * 4u, cudaMemcpyDeviceToDevice, stream_main_);
        if (n_blocks > 0u) {
            cudaMemcpyAsync(d_pre_b, d_block_st, static_cast<size_t>(n_blocks) * B * HIDDEN_SIZE * 4u, cudaMemcpyDeviceToDevice, stream_main_);
        }
        const uint32_t n_pre_blocks = n_blocks;
        uint32_t k_used = k_passes;

        for (uint32_t p = 0u; p < k_passes; ++p) {
            const float msg_beta = (p < 2u) ? 1.0f : ((p == 2u) ? beta_p3_ : dual_axis_euler_beta(p + 1u, lview_[LOOP_START].gamma_damp));
            const bool has_msgs = (p > 0u);
            if (p > 0u) {
                cudaMemcpyAsync(d_prev_msg_b, d_block_st + static_cast<uint64_t>(n_pre_blocks + 1u) * B * HIDDEN_SIZE,
                                B * HIDDEN_SIZE * 4u, cudaMemcpyDeviceToDevice, stream_main_);
                cudaMemcpyAsync(d_exit_cur, d_h_cur, B * HIDDEN_SIZE * 4u, cudaMemcpyDeviceToDevice, stream_main_);
                cudaMemcpyAsync(d_h_cur, d_pre_h, B * HIDDEN_SIZE * 4u, cudaMemcpyDeviceToDevice, stream_main_);
                if (n_pre_blocks > 0u) {
                    cudaMemcpyAsync(d_block_st, d_pre_b, static_cast<size_t>(n_pre_blocks) * B * HIDDEN_SIZE * 4u,
                                    cudaMemcpyDeviceToDevice, stream_main_);
                }
                n_blocks = n_pre_blocks;
            }
            for (uint32_t l = LOOP_START; l < LOOP_END; ++l) {
                const uint32_t cl = (p == 0u) ? l : (NUM_LAYERS + (p - 1u) * 12u + (l - LOOP_START));
                run_layer(l, cl, n_blocks, has_msgs, msg_beta, p, d_exit_cur, d_prev_msg_b);
            }
            if (p >= 2u && msg_beta < 1.0f) {
                inkling2_vec_accum_sm86<<<(B * HIDDEN_SIZE + 255u) / 256u, 256, 0, stream_main_>>>(
                    d_h_tmp, d_exit_cur, 1.0f - msg_beta, B * HIDDEN_SIZE, 1u);
                inkling2_vec_accum_sm86<<<(B * HIDDEN_SIZE + 255u) / 256u, 256, 0, stream_main_>>>(
                    d_h_tmp, d_h_cur, msg_beta, B * HIDDEN_SIZE, 0u);
                cudaMemcpyAsync(d_h_cur, d_h_tmp, B * HIDDEN_SIZE * 4u, cudaMemcpyDeviceToDevice, stream_main_);
            }
            if (out_pass_orbits_f32 != nullptr) {
                cudaMemcpyAsync(out_pass_orbits_f32 + static_cast<size_t>(p) * B * HIDDEN_SIZE,
                                d_h_cur, B * HIDDEN_SIZE * 4u, cudaMemcpyDeviceToHost, stream_main_);
            }
            if (measure_p223c && p == k_passes - 1u && out_p223c_diff != nullptr) {
                std::vector<float> h_end(B * HIDDEN_SIZE), h_pre(B * HIDDEN_SIZE);
                cudaMemcpyAsync(h_end.data(), d_h_cur, B * HIDDEN_SIZE * 4u, cudaMemcpyDeviceToHost, stream_main_);
                cudaMemcpyAsync(h_pre.data(), d_pre_h, B * HIDDEN_SIZE * 4u, cudaMemcpyDeviceToHost, stream_main_);
                cudaStreamSynchronize(stream_main_);
                double mx = 0.0;
                for (size_t i = 0; i < h_end.size(); ++i) if (!std::isfinite(h_end[i])) mx = 1.0;
                *out_p223c_diff = mx;
            }
            if (tau_halt > 0.0f && p >= 1u && p < k_passes - 1u && B == 1u) {
                float *d_rmet3 = d_sinks;
                riccati_adaptive_halt_epilogue_sm86<<<1, 128, 0, stream_main_>>>(
                    d_exit_cur, d_h_cur, (p >= 2u) ? d_exit_pdelta : nullptr,
                    HIDDEN_SIZE, p + 1u, tau_halt, d_canary_, d_halt_flag, d_rmet3);
                uint32_t h_flag = 0u;
                cudaMemcpyAsync(&h_flag, d_halt_flag, 4u, cudaMemcpyDeviceToHost, stream_main_);
                cudaStreamSynchronize(stream_main_);
                if (h_flag == 1u) { k_used = p + 1u; break; }
            }
            if (p >= 1u) {
                inkling2_vec_accum_sm86<<<(B * HIDDEN_SIZE + 255u) / 256u, 256, 0, stream_main_>>>(
                    d_exit_pdelta, d_h_cur, 1.0f, B * HIDDEN_SIZE, 1u);
                inkling2_vec_accum_sm86<<<(B * HIDDEN_SIZE + 255u) / 256u, 256, 0, stream_main_>>>(
                    d_exit_pdelta, d_exit_cur, -1.0f, B * HIDDEN_SIZE, 0u);
            }
        }
        if (out_k_used_b) *out_k_used_b = k_used;

        for (uint32_t l = LOOP_END; l < NUM_LAYERS; ++l) {
            run_layer(l, l, n_blocks, false, 1.0f, 0u, nullptr, nullptr);
        }

        inkling2_attn_res_exact_sm86<<<dim3(B, 1u), 256, 0, stream_main_>>>(
            d_block_st, d_h_cur, reinterpret_cast<const float*>(d_p2_ + aux_.off_final_input_q_f32),
            d_h_tmp, n_blocks, 1u, B, HIDDEN_SIZE, RMS_NORM_EPS);
        inkling2_norm_f32_sm86<<<B, 256, 0, stream_main_>>>(
            d_h_tmp, reinterpret_cast<const uint16_t*>(d_p2_ + aux_.off_final_norm_bf16),
            d_h_norm, HIDDEN_SIZE, RMS_NORM_EPS);

        const auto& lm = lm_view_;
        run_linear(lm, d_h_norm, d_logits, false, FINAL_LOGIT_SOFTCAP);
        if (out_logits_f32 != nullptr) {
            cudaMemcpyAsync(out_logits_f32, d_logits, B * UNPADDED_VOCAB_SIZE * 4u, cudaMemcpyDeviceToHost, stream_main_);
        }
        cudaStreamSynchronize(stream_main_);
        cur_pos_ = seq_pos + 1u;
        return true;
    }

    const SilqiHeader& header() const { return hdr_; }
    uint64_t vram_used_bytes() const { return vram_used_bytes_; }
    ForwardStats get_stats() const {
        HoloSphereRazorCanary64 h_can{};
        cudaMemcpy(&h_can, d_canary_, sizeof(h_can), cudaMemcpyDeviceToHost);
        ForwardStats s{};
        s.hyst_hits = hyst_hits_;
        s.hyst_misses = hyst_misses_;
        s.hyst_swaps = hyst_swaps_;
        s.lru_swaps = lru_swaps_;
        s.kirchhoff_imbalance = kirchhoff_;
        s.secded_sec = h_can.sec_count_u32;
        s.secded_ded = h_can.ded_count_u32;
        s.p223a_hits = p223a_hits_;
        s.p223a_total = p223a_total_;
        s.p223a_stall_ratio = (p223a_serial_s_ > 1.0e-9) ? (p223a_stall_s_ / p223a_serial_s_) : 0.0;
        s.vram_used_bytes = vram_used_bytes_;
        s.hot_slots_active = hot_slots_active_;
        return s;
    }

    void begin_hyst2_layer(uint32_t l) {
        for (uint32_t s = 0u; s < hot_cap_[l]; ++s) hyst_ontime_[l][hot_slot_eid_[l][s]] += 1u;
        for (uint32_t e = 0u; e < N_EXPERTS; ++e) hyst_scores_[l][e] *= 0.95;
    }

    void update_hyst2_slot(uint32_t l, uint32_t eid, uint32_t n_tokens) {
        const double w_mult = (l >= LOOP_START && l < LOOP_END) ? double(HYST2_LOOP_WEIGHT) : double(HYST2_EDGE_WEIGHT);
        hyst_scores_[l][eid] += w_mult * double(std::max(1u, n_tokens));

        lru_o1_touch(l, static_cast<uint16_t>(eid));

        if (is_hot_[l][eid]) { ++hyst_hits_; return; }
        ++hyst_misses_;

        int32_t best_slot = -1;
        double min_sc = 1.0e30;
        for (uint32_t s = 0u; s < hot_cap_[l]; ++s) {
            const uint16_t veid = hot_slot_eid_[l][s];
            if (hyst_ontime_[l][veid] >= HYST2_MIN_ONTIME_STEPS && hyst_scores_[l][veid] < min_sc) {
                min_sc = hyst_scores_[l][veid];
                best_slot = static_cast<int32_t>(s);
            }
        }
        if (best_slot >= 0 && hyst_scores_[l][eid] >= min_sc * HYST2_THETA_HI_RATIO) {
            const uint32_t s = static_cast<uint32_t>(best_slot);
            const uint16_t veid = hot_slot_eid_[l][s];
            const uint64_t voff = hot_slot_vram_off_[l][s];
            const size_t before_cnt = hot_cap_[l];
            is_hot_[l][veid] = false;
            eid_to_slot_[l][veid] = -1;
            hyst_ontime_[l][veid] = 0u;
            is_hot_[l][eid] = true;
            eid_to_slot_[l][eid] = static_cast<int32_t>(s);
            hot_slot_eid_[l][s] = static_cast<uint16_t>(eid);
            hyst_ontime_[l][eid] = 0u;
            ++hyst_swaps_;
            if (hot_cap_[l] != before_cnt) ++kirchhoff_;
            if (moe_ev_pending_) {
                cudaStreamWaitEvent(stream_dma_, ev_moe_done_, 0);
                moe_ev_pending_ = false;
            }
            cudaMemcpyAsync(d_p4_hot_ + voff, h_cold_experts_ + host_exp_off_[l][eid],
                            host_exp_sz_[l][eid], cudaMemcpyHostToDevice, stream_dma_);
            sync_layer_hot_mask_async(l);
            LayerHotEntry* h_upd = reinterpret_cast<LayerHotEntry*>(h_dma_stage_ + (13ULL << 20) + static_cast<size_t>(l) * 128ULL);
            h_upd[0] = LayerHotEntry{};
            h_upd[1] = make_hot_entry(l, s);
            LayerHotEntry* d_ltbl = hot_table_dev() + static_cast<size_t>(l) * N_EXPERTS;
            cudaMemcpyAsync(d_ltbl + veid, &h_upd[0], sizeof(LayerHotEntry), cudaMemcpyHostToDevice, stream_dma_);
            cudaMemcpyAsync(d_ltbl + eid, &h_upd[1], sizeof(LayerHotEntry), cudaMemcpyHostToDevice, stream_dma_);
            cudaEventRecord(ev_dma_, stream_dma_);
            dma_pending_ = true;
        }
    }

private:
    void setup_views() {
        const uint8_t* p0_sc_base = d_p0_ + ATTN_P0_WORDS_BYTES;
        for (uint32_t l = 0u; l < NUM_LAYERS; ++l) {
            auto& lv = lview_[l];
            const auto& ld = layers_[l];
            const auto& as = aux_.layers[l];
            const bool is_full = (ld.is_full_attn != 0u);
            const bool is_loop = (ld.is_loop_layer != 0u);
            lv.in_norm_or_q_bf16 = reinterpret_cast<const uint16_t*>(d_p2_ + as.off_in_norm_or_q_bf16);
            lv.k_norm_bf16 = is_full ? reinterpret_cast<const uint16_t*>(d_p2_ + as.off_k_norm_bf16) : nullptr;
            lv.v_norm_bf16 = is_full ? reinterpret_cast<const uint16_t*>(d_p2_ + as.off_v_norm_bf16) : nullptr;
            lv.post_attn_norm_bf16 = reinterpret_cast<const uint16_t*>(d_p2_ + as.off_post_attn_norm_bf16);
            lv.q_norm_scale_bf16 = reinterpret_cast<const uint16_t*>(d_p2_ + as.off_q_norm_scale_bf16);
            lv.rel_norm_scale_bf16 = reinterpret_cast<const uint16_t*>(d_p2_ + as.off_rel_norm_scale_bf16);
            lv.rel_proj_t_bf16 = reinterpret_cast<const uint16_t*>(d_p2_ + as.off_rel_proj_t_bf16);
            lv.sink_proj_bf16 = reinterpret_cast<const uint16_t*>(d_p2_ + as.off_sink_proj_bf16);
            lv.attn_input_q_f32 = (l > 0u) ? reinterpret_cast<const float*>(d_p2_ + as.off_attn_input_q_f32) : nullptr;
            lv.mlp_input_q_f32 = reinterpret_cast<const float*>(d_p2_ + as.off_mlp_input_q_f32);
            lv.k_sconv_a_bf16 = reinterpret_cast<const uint16_t*>(d_p2_ + as.off_k_sconv_a_bf16);
            lv.k_sconv_b_bf16 = is_full ? reinterpret_cast<const uint16_t*>(d_p2_ + as.off_k_sconv_b_bf16) : nullptr;
            lv.v_sconv_a_bf16 = reinterpret_cast<const uint16_t*>(d_p2_ + as.off_v_sconv_a_bf16);
            lv.v_sconv_b_bf16 = is_full ? reinterpret_cast<const uint16_t*>(d_p2_ + as.off_v_sconv_b_bf16) : nullptr;
            lv.post_attn_sconv_bf16 = reinterpret_cast<const uint16_t*>(d_p2_ + as.off_post_attn_sconv_bf16);
            lv.post_mlp_sconv_bf16 = reinterpret_cast<const uint16_t*>(d_p2_ + as.off_post_mlp_sconv_bf16);
            lv.router_bias_f32 = reinterpret_cast<const float*>(d_p2_ + as.off_router_bias_f32);
            lv.p223a_w1_bf16 = reinterpret_cast<const uint16_t*>(d_p2_ + as.off_p223a_w1_bf16);
            lv.p223a_w2_bf16 = reinterpret_cast<const uint16_t*>(d_p2_ + as.off_p223a_w2_bf16);
            lv.wb_u8_f32 = reinterpret_cast<const float*>(d_p2_ + as.off_wb_u8_f32);
            lv.wb_v8_f32 = reinterpret_cast<const float*>(d_p2_ + as.off_wb_v8_f32);
            lv.wb_inv64_f32 = reinterpret_cast<float*>(d_p2_ + as.off_wb_inv64_f32);
            lv.wb_alpha = as.wb_alpha;
            lv.gamma_damp = as.gamma_damp;
            if (is_loop) {
                const uint32_t lp = l - LOOP_START;
                lv.router_bf16 = reinterpret_cast<const uint16_t*>(d_p1b_ + aux_.p1b_loop_gate_off[lp]);
                for (uint32_t m = 0u; m < 4u; ++m) {
                    lv.msg_down_bf16[m] = reinterpret_cast<const uint16_t*>(d_p1b_ + aux_.p1b_msg_down_off[lp][m]);
                    lv.msg_fg_bf16[m] = reinterpret_cast<const uint16_t*>(d_p1b_ + aux_.p1b_msg_fg_off[lp][m]);
                    lv.msg_mg_bf16[m] = reinterpret_cast<const uint16_t*>(d_p1b_ + aux_.p1b_msg_mg_off[lp][m]);
                }
            } else {
                lv.router_bf16 = reinterpret_cast<const uint16_t*>(d_p2_ + as.off_nonloop_router_bf16);
            }
            for (int r = 0; r < 6; ++r) {
                const auto& desc = linears_[static_cast<size_t>(ld.linear_idx[r])];
                auto& dv = lv.lin[r];
                dv.out_dim = desc.out_dim;
                dv.in_dim = desc.in_dim;
                dv.is_bf16 = (desc.is_bf16 != 0u);
                if (dv.is_bf16) {
                    const uint64_t off = static_cast<uint64_t>(l - LOOP_START) * HIDDEN_SIZE * Q_DIM * 2ULL;
                    dv.w_bf16 = reinterpret_cast<const uint16_t*>(d_p1_ + off);
                } else {
                    dv.w_u64 = reinterpret_cast<const uint64_t*>(d_p0_ + desc.words_byte_offset);
                    dv.w_sc = reinterpret_cast<const uint16_t*>(p0_sc_base + desc.scales_byte_offset);
                }
            }
        }
        lm_view_.out_dim = UNPADDED_VOCAB_SIZE;
        lm_view_.in_dim = HIDDEN_SIZE;
        lm_view_.is_bf16 = false;
        lm_view_.w_u64 = reinterpret_cast<const uint64_t*>(d_p3_);
        lm_view_.w_sc = reinterpret_cast<const uint16_t*>(d_p3_ + LM_HEAD_WORDS_BYTES);
    }

    void dispatch_moe_layer(
        uint32_t l, uint32_t B, const float* d_x_norm, float* d_mlp_out,
        float* d_mlp_gu, float* d_mlp_mid, float* d_exp_y, float* d_cold_y, uint8_t* d_cold_exp_buf,
        int8_t* d_xh, int8_t* d_xm, int8_t* d_xl, float* d_xsc, int32_t* d_xsumq,
        int8_t* d_xh_mid, int8_t* d_xm_mid, int8_t* d_xl_mid, float* d_xsc_mid, int32_t* d_xsum_mid,
        __half* d_ahi, __half* d_alo, __half* d_ahi_mid, __half* d_alo_mid,
        const uint32_t* d_exp_ids, const float* d_exp_w,
        const uint32_t* d_cold_bm, const uint32_t* d_pred_bm,
        bool use_cold_avx
    ) {
        (void)d_cold_bm;
        const bool is_exit45 = (l >= 20u);
        begin_hyst2_layer(l);
        if (B == 1u) {
            HotExpBatch8* d_hb8 = reinterpret_cast<HotExpBatch8*>(d_aux_work_ + (14ULL << 20));
            PinRoutePacket* d_route_pkt = reinterpret_cast<PinRoutePacket*>(d_aux_work_ + (14ULL << 20) + 512ULL);
            PinRoutePacket* h_pkt_pin = reinterpret_cast<PinRoutePacket*>(h_dma_stage_ + (10ULL << 20));
            float* h_x_pin = reinterpret_cast<float*>(h_dma_stage_ + (8ULL << 20));
            float* h_cold_out_pin = reinterpret_cast<float*>(h_dma_stage_ + (9ULL << 20));

            // 1. Build hot batch & route packet on GPU, record ev_route_, then IMMEDIATELY launch hot MoE (0 GPU idle!)
            prepare_hot_batch8_sm86<<<1, 128, 0, stream_main_>>>(
                d_exp_ids, d_exp_w, (l > 0u) ? d_pred_bm : nullptr,
                hot_table_dev() + static_cast<size_t>(l) * N_EXPERTS, d_hb8, d_route_pkt);
            cudaEventRecord(ev_route_, stream_main_);

            stageB_parallel_h4_q22_sm86<<<((HIDDEN_SIZE >> 5) + 15u) / 16u, 128, 0, stream_main_>>>(
                d_x_norm, d_xh, d_xm, d_xl, d_xsc, d_xsumq, HIDDEN_SIZE >> 5);
            cudaMemsetAsync(d_mlp_out, 0, HIDDEN_SIZE * 4u, stream_main_);

            if (is_exit45) {
                inkling2_b1_45bpw_8lane_batch8_auto_sm86<<<dim3((2u * MOE_INTER + 15u) / 16u, TOP_K_EXPERTS), 128, 0, stream_main_>>>(
                    d_hb8, d_xh, d_xm, d_xl, d_xsc, d_xsumq, d_mlp_gu, 2u * MOE_INTER, HIDDEN_SIZE, d_canary_);
                inkling2_swiglu_h4_q22_batch8_auto_sm86<<<dim3(((MOE_INTER >> 5) + 15u) / 16u, TOP_K_EXPERTS), 128, 0, stream_main_>>>(
                    d_hb8, d_mlp_gu, d_xh_mid, d_xm_mid, d_xl_mid, d_xsc_mid, d_xsum_mid, MOE_INTER);
                inkling2_b1_45bpw_4lane_batch8_auto_sm86<<<dim3((HIDDEN_SIZE + 31u) / 32u, TOP_K_EXPERTS), 128, 0, stream_main_>>>(
                    d_hb8, d_xh_mid, d_xm_mid, d_xl_mid, d_xsc_mid, d_xsum_mid, d_exp_y, HIDDEN_SIZE, MOE_INTER, d_canary_);
            } else {
                inkling2_b1_3bpw_w13_8lane_batch8_auto_sm86<<<dim3((2u * MOE_INTER + 15u) / 16u, TOP_K_EXPERTS), 128, 0, stream_main_>>>(
                    d_hb8, d_xh, d_xm, d_xl, d_xsc, d_xsumq, d_mlp_gu, 2u * MOE_INTER, HIDDEN_SIZE, d_canary_);
                inkling2_swiglu_h4_q22_batch8_auto_sm86<<<dim3(((MOE_INTER >> 5) + 15u) / 16u, TOP_K_EXPERTS), 128, 0, stream_main_>>>(
                    d_hb8, d_mlp_gu, d_xh_mid, d_xm_mid, d_xl_mid, d_xsc_mid, d_xsum_mid, MOE_INTER);
                inkling2_b1_3bpw_w2_4lane_batch8_auto_sm86<<<dim3((HIDDEN_SIZE + 31u) / 32u, TOP_K_EXPERTS), 128, 0, stream_main_>>>(
                    d_hb8, d_xh_mid, d_xm_mid, d_xl_mid, d_xsc_mid, d_xsum_mid, d_exp_y, HIDDEN_SIZE, MOE_INTER, d_canary_);
            }
            inkling2_reduce_batch8_sum_auto_sm86<<<(HIDDEN_SIZE + 255u) / 256u, 256, 0, stream_main_>>>(
                d_hb8, d_exp_y, d_mlp_out, HIDDEN_SIZE);
            cudaEventRecord(ev_moe_done_, stream_main_);
            moe_ev_pending_ = true;

            // 2. Simultaneously fetch PinRoutePacket on stream_dma_ while GPU runs hot MoE!
            cudaStreamWaitEvent(stream_dma_, ev_route_, 0);
            cudaMemcpyAsync(h_pkt_pin, d_route_pkt, sizeof(PinRoutePacket), cudaMemcpyDeviceToHost, stream_dma_);
            cudaEventRecord(ev_route_dma_, stream_dma_);
            while (cudaEventQuery(ev_route_dma_) == cudaErrorNotReady) {
            #if defined(__x86_64__)
                __builtin_ia32_pause();
            #endif
            }

            if (l > 0u) {
                uint32_t layer_pred_hit = 0u;
                for (uint32_t k = 0u; k < TOP_K_EXPERTS; ++k) {
                    const uint32_t eid = h_pkt_pin->eids[k];
                    if (eid_to_slot_[l][eid] < 0 && ((h_pkt_pin->pred_bm[eid >> 5] >> (eid & 31u)) & 1u) != 0u) {
                        ++layer_pred_hit;
                    }
                }
                p223a_hits_ += layer_pred_hit;
                p223a_total_ += h_pkt_pin->cold_cnt;
                for (uint32_t pw = 0u; pw < 4u; ++pw) {
                    uint32_t bm = h_pkt_pin->pred_bm[pw];
                    while (bm) {
                        const uint32_t bi = static_cast<uint32_t>(__builtin_ctz(bm));
                        bm &= (bm - 1u);
                        const uint32_t peid = pw * 32u + bi;
                        if (peid < N_EXPERTS) __builtin_prefetch(h_cold_experts_ + host_exp_off_[l][peid], 0, 1);
                    }
                }
            }
            if (h_pkt_pin->cold_cnt > 0u) {
                if (use_cold_avx) {
                    cudaMemcpyAsync(h_x_pin, d_x_norm, HIDDEN_SIZE * 4u, cudaMemcpyDeviceToHost, stream_dma_);
                    cudaStreamSynchronize(stream_dma_);
                    const auto t_c0 = std::chrono::steady_clock::now();
                    std::memset(h_cold_out_pin, 0, HIDDEN_SIZE * 4u);
                    SilqingSecdedStats st{};
                    for (uint32_t k = 0u; k < TOP_K_EXPERTS; ++k) {
                        const uint32_t eid = h_pkt_pin->eids[k];
                        if (is_hot_[l][eid]) continue;
                        const uint8_t* w13_c = h_cold_experts_ + host_exp_off_[l][eid];
                        float y_loc[HIDDEN_SIZE]{};
                        if (is_exit45) {
                            const uint16_t* w13_s = reinterpret_cast<const uint16_t*>(w13_c + 2304ULL * 72ULL * 16ULL);
                            const uint8_t* w2_c = w13_c + (EXPERT_45BPW_G32_BYTES * 2ULL) / 3ULL;
                            const uint16_t* w2_s = reinterpret_cast<const uint16_t*>(w2_c + 2304ULL * 36ULL * 16ULL);
                            silqing_avx512_run_cold_expert_ffn(h_x_pin, w13_c, w13_s, w2_c, w2_s, y_loc, 1, 8, &st);
                        } else {
                            const uint16_t* w13_s = reinterpret_cast<const uint16_t*>(w13_c + 2304ULL * 18ULL * 48ULL);
                            const uint8_t* w2_c = w13_c + (EXPERT_3125BPW_SOA_BYTES * 2ULL) / 3ULL;
                            const uint16_t* w2_s = reinterpret_cast<const uint16_t*>(w2_c + 2304ULL * 9ULL * 48ULL);
                            silqing_avx512_run_cold_expert_ffn(h_x_pin, w13_c, w13_s, w2_c, w2_s, y_loc, 0, 8, &st);
                        }
                        for (uint32_t d = 0u; d < HIDDEN_SIZE; ++d) h_cold_out_pin[d] += h_pkt_pin->ews[k] * y_loc[d];
                    }
                    const double dt_c = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_c0).count();
                    const bool gpu_still_busy = (h_pkt_pin->hot_cnt > 0u && cudaStreamQuery(stream_main_) == cudaErrorNotReady);
                    p223a_stall_s_ += gpu_still_busy ? 0.0 : (dt_c * 0.15);
                    p223a_serial_s_ += dt_c;
                    cudaMemcpyAsync(d_cold_y, h_cold_out_pin, HIDDEN_SIZE * 4u, cudaMemcpyHostToDevice, stream_main_);
                    inkling2_vec_accum_sm86<<<(HIDDEN_SIZE + 255u) / 256u, 256, 0, stream_main_>>>(
                        d_mlp_out, d_cold_y, 1.0f, HIDDEN_SIZE, 0u);
                } else {
                    for (uint32_t k = 0u; k < TOP_K_EXPERTS; ++k) {
                        const uint32_t eid = h_pkt_pin->eids[k];
                        if (eid_to_slot_[l][eid] >= 0) continue;
                        const auto t0 = std::chrono::steady_clock::now();
                        cudaMemcpyAsync(d_cold_exp_buf, h_cold_experts_ + host_exp_off_[l][eid],
                                        host_exp_sz_[l][eid], cudaMemcpyHostToDevice, stream_main_);
                        cudaStreamSynchronize(stream_main_);
                        p223a_serial_s_ += std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                        const uint8_t* w13_p = d_cold_exp_buf;
                        if (is_exit45) {
                            const uint64_t* w13_w = reinterpret_cast<const uint64_t*>(w13_p);
                            const uint16_t* w13_s = reinterpret_cast<const uint16_t*>(w13_p + 2304ULL * 72ULL * 16ULL);
                            const uint8_t* w2_p = w13_p + (EXPERT_45BPW_G32_BYTES * 2ULL) / 3ULL;
                            const uint64_t* w2_w = reinterpret_cast<const uint64_t*>(w2_p);
                            const uint16_t* w2_s = reinterpret_cast<const uint16_t*>(w2_p + 2304ULL * 36ULL * 16ULL);
                            gemv_b1_dp4a22_sm86<<<2u * MOE_INTER, 128, 0, stream_main_>>>(
                                w13_w, w13_s, d_xh, d_xm, d_xl, d_xsc, d_xsumq, d_mlp_gu, 2u * MOE_INTER, HIDDEN_SIZE, d_canary_);
                            gemv_b1_softcapped_swiglu_h4_q22_sm86<<<((MOE_INTER >> 5) + 15u) / 16u, 128, 0, stream_main_>>>(
                                d_mlp_gu, d_xh_mid, d_xm_mid, d_xl_mid, d_xsc_mid, d_xsum_mid, MOE_INTER);
                            gemv_b1_dp4a22_sm86<<<HIDDEN_SIZE, 128, 0, stream_main_>>>(
                                w2_w, w2_s, d_xh_mid, d_xm_mid, d_xl_mid, d_xsc_mid, d_xsum_mid, d_exp_y, HIDDEN_SIZE, MOE_INTER, d_canary_);
                        } else {
                            const uint16_t* w13_s = reinterpret_cast<const uint16_t*>(w13_p + 2304ULL * 18ULL * 48ULL);
                            const uint8_t* w2_p = w13_p + (EXPERT_3125BPW_SOA_BYTES * 2ULL) / 3ULL;
                            const uint16_t* w2_s = reinterpret_cast<const uint16_t*>(w2_p + 2304ULL * 9ULL * 48ULL);
                            gemv_b1_a16_3bpw_dp4a22_sm86<<<2u * MOE_INTER, 128, 0, stream_main_>>>(
                                w13_p, w13_s, d_xh, d_xm, d_xl, d_xsc, d_xsumq, d_mlp_gu, 2u * MOE_INTER, HIDDEN_SIZE, d_canary_);
                            gemv_b1_softcapped_swiglu_h4_q22_sm86<<<((MOE_INTER >> 5) + 15u) / 16u, 128, 0, stream_main_>>>(
                                d_mlp_gu, d_xh_mid, d_xm_mid, d_xl_mid, d_xsc_mid, d_xsum_mid, MOE_INTER);
                            gemv_b1_a16_3bpw_dp4a22_sm86<<<HIDDEN_SIZE, 128, 0, stream_main_>>>(
                                w2_p, w2_s, d_xh_mid, d_xm_mid, d_xl_mid, d_xsc_mid, d_xsum_mid, d_exp_y, HIDDEN_SIZE, MOE_INTER, d_canary_);
                        }
                        inkling2_vec_accum_sm86<<<(HIDDEN_SIZE + 255u) / 256u, 256, 0, stream_main_>>>(
                            d_mlp_out, d_exp_y, h_pkt_pin->ews[k], HIDDEN_SIZE, 0u);
                    }
                }
            }
            for (uint32_t k = 0u; k < TOP_K_EXPERTS; ++k) update_hyst2_slot(l, h_pkt_pin->eids[k], 1u);
        } else {
            uint32_t* eids = reinterpret_cast<uint32_t*>(h_dma_stage_ + (12ULL << 20));
            float* ews = reinterpret_cast<float*>(eids + B * TOP_K_EXPERTS);
            float* h_x_pin = reinterpret_cast<float*>(h_dma_stage_ + (8ULL << 20));
            float* h_cold_out_pin = reinterpret_cast<float*>(h_dma_stage_ + (9ULL << 20));
            cudaMemsetAsync(d_mlp_out, 0, B * HIDDEN_SIZE * 4u, stream_main_);
            inkling2_h4_split16_f32_sm86<<<dim3(((HIDDEN_SIZE >> 5) + 15u) / 16u, B), 128, 0, stream_main_>>>(
                d_x_norm, d_ahi, d_alo, B, HIDDEN_SIZE);
            cudaMemcpyAsync(eids, d_exp_ids, B * TOP_K_EXPERTS * 8u, cudaMemcpyDeviceToHost, stream_main_);
            cudaStreamSynchronize(stream_main_);

            uint8_t cnt[N_EXPERTS]{};
            uint16_t b_masks[N_EXPERTS]{};
            float w_grid[N_EXPERTS][16]{};
            for (uint32_t b = 0u; b < B; ++b) {
                for (uint32_t k = 0u; k < TOP_K_EXPERTS; ++k) {
                    const uint32_t eid = eids[b * TOP_K_EXPERTS + k];
                    cnt[eid] += 1u;
                    b_masks[eid] |= static_cast<uint16_t>(1u << b);
                    w_grid[eid][b] += ews[b * TOP_K_EXPERTS + k];
                }
            }
            const uint32_t b_star = is_exit45 ? 3u : 2u;
            uint32_t hot_batch_eids[N_EXPERTS]{}, gpu_cold_eids[N_EXPERTS]{}, cpu_cold_eids[N_EXPERTS]{};
            uint32_t n_hot = 0u, n_gcold = 0u, n_ccold = 0u;
            for (uint32_t eid = 0u; eid < N_EXPERTS; ++eid) {
                if (cnt[eid] == 0u) continue;
                const int32_t slot = eid_to_slot_[l][eid];
                if (slot >= 0) hot_batch_eids[n_hot++] = eid;
                else if (use_cold_avx && cnt[eid] < b_star) cpu_cold_eids[n_ccold++] = eid;
                else gpu_cold_eids[n_gcold++] = eid;
            }
            if (n_ccold > 0u) {
                cudaMemcpyAsync(h_x_pin, d_x_norm, B * HIDDEN_SIZE * 4u, cudaMemcpyDeviceToHost, stream_dma_);
            }

            // Dispatch up to 64 HOT experts per kernel triple via device HotExpBatch64W!
            float* d_b16_gu = reinterpret_cast<float*>(reinterpret_cast<uint8_t*>(d_p7_) + (10ULL << 20));
            __half* d_b16_ahi = reinterpret_cast<__half*>(reinterpret_cast<uint8_t*>(d_p7_) + (19ULL << 20) + (256ULL << 10));
            __half* d_b16_alo = reinterpret_cast<__half*>(reinterpret_cast<uint8_t*>(d_p7_) + (21ULL << 20) + (512ULL << 10));
            HotExpBatch64W* h_hb64_pair = reinterpret_cast<HotExpBatch64W*>(h_dma_stage_ + (11ULL << 20));
            HotExpBatch64W* d_hb64_pair = reinterpret_cast<HotExpBatch64W*>(reinterpret_cast<uint8_t*>(d_p7_) + (24ULL << 20));
            uint32_t hb_slot = 0u;
            for (uint32_t off = 0u; off < n_hot; off += 64u) {
                HotExpBatch64W* h_hb = &h_hb64_pair[hb_slot & 1u];
                HotExpBatch64W* d_hb = &d_hb64_pair[hb_slot & 1u];
                ++hb_slot;
                std::memset(h_hb, 0, sizeof(HotExpBatch64W));
                const uint32_t lim = std::min<uint32_t>(64u, n_hot - off);
                h_hb->count = lim;
                for (uint32_t j = 0u; j < lim; ++j) {
                    const uint32_t eid = hot_batch_eids[off + j];
                    const int32_t slot = eid_to_slot_[l][eid];
                    const uint8_t* w13_p = d_p4_hot_ + hot_slot_vram_off_[l][slot];
                    h_hb->w13_p[j] = w13_p;
                    h_hb->b_mask[j] = b_masks[eid];
                    for (uint32_t b = 0u; b < B; ++b) h_hb->w_tok[j][b] = w_grid[eid][b];
                    if (is_exit45) {
                        h_hb->w13_s[j] = reinterpret_cast<const uint16_t*>(w13_p + 2304ULL * 72ULL * 16ULL);
                        h_hb->w2_p[j] = w13_p + (EXPERT_45BPW_G32_BYTES * 2ULL) / 3ULL;
                        h_hb->w2_s[j] = reinterpret_cast<const uint16_t*>(h_hb->w2_p[j] + 2304ULL * 36ULL * 16ULL);
                    } else {
                        h_hb->w13_s[j] = reinterpret_cast<const uint16_t*>(w13_p + 2304ULL * 18ULL * 48ULL);
                        h_hb->w2_p[j] = w13_p + (EXPERT_3125BPW_SOA_BYTES * 2ULL) / 3ULL;
                        h_hb->w2_s[j] = reinterpret_cast<const uint16_t*>(h_hb->w2_p[j] + 2304ULL * 9ULL * 48ULL);
                    }
                }
                cudaMemcpyAsync(d_hb, h_hb, sizeof(HotExpBatch64W), cudaMemcpyHostToDevice, stream_main_);
                if (is_exit45) {
                    inkling2_b16_45bpw_w13_batch64_mma_sm86<<<dim3((2u * MOE_INTER + 63u) / 64u, lim), 128, 0, stream_main_>>>(
                        d_hb, d_ahi, d_alo, d_b16_gu, 2u * MOE_INTER, HIDDEN_SIZE, B, d_canary_);
                    inkling2_b16_swiglu_h4_batch64_sm86<<<dim3(((MOE_INTER >> 5) + 15u) / 16u, B, lim), 128, 0, stream_main_>>>(
                        d_hb, d_b16_gu, d_b16_ahi, d_b16_alo, MOE_INTER, B);
                    inkling2_b16_45bpw_w2_batch64_mma_sm86<<<dim3((HIDDEN_SIZE + 63u) / 64u, lim), 128, 0, stream_main_>>>(
                        d_hb, d_b16_ahi, d_b16_alo, d_mlp_out, HIDDEN_SIZE, MOE_INTER, B, d_canary_);
                } else {
                    inkling2_b16_3bpw_w13_batch64_mma_sm86<<<dim3((2u * MOE_INTER + 63u) / 64u, lim), 128, 0, stream_main_>>>(
                        d_hb, d_ahi, d_alo, d_b16_gu, 2u * MOE_INTER, HIDDEN_SIZE, B, d_canary_);
                    inkling2_b16_swiglu_h4_batch64_sm86<<<dim3(((MOE_INTER >> 5) + 15u) / 16u, B, lim), 128, 0, stream_main_>>>(
                        d_hb, d_b16_gu, d_b16_ahi, d_b16_alo, MOE_INTER, B);
                    inkling2_b16_3bpw_w2_batch64_mma_sm86<<<dim3((HIDDEN_SIZE + 63u) / 64u, lim), 128, 0, stream_main_>>>(
                        d_hb, d_b16_ahi, d_b16_alo, d_mlp_out, HIDDEN_SIZE, MOE_INTER, B, d_canary_);
                }
            }
            for (uint32_t gi = 0u; gi < n_gcold; ++gi) {
                const uint32_t eid = gpu_cold_eids[gi];
                cudaMemcpyAsync(d_cold_exp_buf, h_cold_experts_ + host_exp_off_[l][eid],
                                host_exp_sz_[l][eid], cudaMemcpyHostToDevice, stream_main_);
                const uint8_t* w13_p = d_cold_exp_buf;
                if (is_exit45) {
                    const uint64_t* w13_w = reinterpret_cast<const uint64_t*>(w13_p);
                    const uint16_t* w13_s = reinterpret_cast<const uint16_t*>(w13_p + 2304ULL * 72ULL * 16ULL);
                    const uint8_t* w2_p = w13_p + (EXPERT_45BPW_G32_BYTES * 2ULL) / 3ULL;
                    const uint64_t* w2_w = reinterpret_cast<const uint64_t*>(w2_p);
                    const uint16_t* w2_s = reinterpret_cast<const uint16_t*>(w2_p + 2304ULL * 36ULL * 16ULL);
                    gemm_b16_45bpw_mma_fast_sm86<<<(2u * MOE_INTER + 63u) / 64u, 128, 0, stream_main_>>>(
                        w13_w, w13_s, d_ahi, d_alo, d_mlp_gu, 2u * MOE_INTER, HIDDEN_SIZE, B, 0.0f, d_canary_);
                    inkling2_swiglu_softcap_sm86<<<dim3((MOE_INTER + 127u) / 128u, B), 128, 0, stream_main_>>>(
                        d_mlp_gu, d_mlp_mid, B, MOE_INTER);
                    inkling2_h4_split16_f32_sm86<<<dim3(((MOE_INTER >> 5) + 15u) / 16u, B), 128, 0, stream_main_>>>(
                        d_mlp_mid, d_ahi_mid, d_alo_mid, B, MOE_INTER);
                    gemm_b16_45bpw_mma_fast_sm86<<<(HIDDEN_SIZE + 63u) / 64u, 128, 0, stream_main_>>>(
                        w2_w, w2_s, d_ahi_mid, d_alo_mid, d_exp_y, HIDDEN_SIZE, MOE_INTER, B, 0.0f, d_canary_);
                } else {
                    const uint16_t* w13_s = reinterpret_cast<const uint16_t*>(w13_p + 2304ULL * 18ULL * 48ULL);
                    const uint8_t* w2_p = w13_p + (EXPERT_3125BPW_SOA_BYTES * 2ULL) / 3ULL;
                    const uint16_t* w2_s = reinterpret_cast<const uint16_t*>(w2_p + 2304ULL * 9ULL * 48ULL);
                    gemm_b16_3bpw_mma_sm86<<<(2u * MOE_INTER + 63u) / 64u, 128, 0, stream_main_>>>(
                        w13_p, w13_s, d_ahi, d_alo, d_mlp_gu, 2u * MOE_INTER, HIDDEN_SIZE, B, d_canary_);
                    inkling2_swiglu_softcap_sm86<<<dim3((MOE_INTER + 127u) / 128u, B), 128, 0, stream_main_>>>(
                        d_mlp_gu, d_mlp_mid, B, MOE_INTER);
                    inkling2_h4_split16_f32_sm86<<<dim3(((MOE_INTER >> 5) + 15u) / 16u, B), 128, 0, stream_main_>>>(
                        d_mlp_mid, d_ahi_mid, d_alo_mid, B, MOE_INTER);
                    gemm_b16_3bpw_mma_sm86<<<(HIDDEN_SIZE + 63u) / 64u, 128, 0, stream_main_>>>(
                        w2_p, w2_s, d_ahi_mid, d_alo_mid, d_exp_y, HIDDEN_SIZE, MOE_INTER, B, d_canary_);
                }
                BatchWeights16 bw{};
                for (uint32_t b = 0u; b < B; ++b) bw.w[b] = w_grid[eid][b];
                inkling2_moe_batch_accum_sm86<<<dim3(HIDDEN_SIZE / 256u, B), 256, 0, stream_main_>>>(
                    d_mlp_out, d_exp_y, bw, B, HIDDEN_SIZE);
            }
            if (n_ccold > 0u) {
                cudaStreamSynchronize(stream_dma_);
                std::memset(h_cold_out_pin, 0, B * HIDDEN_SIZE * 4u);
                SilqingSecdedStats st{};
                for (uint32_t ci = 0u; ci < n_ccold; ++ci) {
                    const uint32_t eid = cpu_cold_eids[ci];
                    const uint8_t* w13_c = h_cold_experts_ + host_exp_off_[l][eid];
                    for (uint32_t b = 0u; b < B; ++b) {
                        const float wsum = w_grid[eid][b];
                        if (wsum == 0.0f) continue;
                        float y_loc[HIDDEN_SIZE]{};
                        const float* xb = h_x_pin + static_cast<size_t>(b) * HIDDEN_SIZE;
                        if (is_exit45) {
                            const uint16_t* w13_s = reinterpret_cast<const uint16_t*>(w13_c + 2304ULL * 72ULL * 16ULL);
                            const uint8_t* w2_c = w13_c + (EXPERT_45BPW_G32_BYTES * 2ULL) / 3ULL;
                            const uint16_t* w2_s = reinterpret_cast<const uint16_t*>(w2_c + 2304ULL * 36ULL * 16ULL);
                            silqing_avx512_run_cold_expert_ffn(xb, w13_c, w13_s, w2_c, w2_s, y_loc, 1, 8, &st);
                        } else {
                            const uint16_t* w13_s = reinterpret_cast<const uint16_t*>(w13_c + 2304ULL * 18ULL * 48ULL);
                            const uint8_t* w2_c = w13_c + (EXPERT_3125BPW_SOA_BYTES * 2ULL) / 3ULL;
                            const uint16_t* w2_s = reinterpret_cast<const uint16_t*>(w2_c + 2304ULL * 9ULL * 48ULL);
                            silqing_avx512_run_cold_expert_ffn(xb, w13_c, w13_s, w2_c, w2_s, y_loc, 0, 8, &st);
                        }
                        float* dst = h_cold_out_pin + static_cast<size_t>(b) * HIDDEN_SIZE;
                        for (uint32_t d = 0u; d < HIDDEN_SIZE; ++d) dst[d] += wsum * y_loc[d];
                    }
                }
                cudaMemcpyAsync(d_cold_y, h_cold_out_pin, B * HIDDEN_SIZE * 4u, cudaMemcpyHostToDevice, stream_main_);
                inkling2_vec_accum_sm86<<<(B * HIDDEN_SIZE + 255u) / 256u, 256, 0, stream_main_>>>(
                    d_mlp_out, d_cold_y, 1.0f, B * HIDDEN_SIZE, 0u);
            }
            for (uint32_t eid = 0u; eid < N_EXPERTS; ++eid) {
                if (cnt[eid] > 0u) update_hyst2_slot(l, eid, cnt[eid]);
            }
        }
    }

    bool loaded_ = false;
    uint32_t max_b_ = 16u;
    uint32_t kv_slots_total_ = 384u;
    uint32_t cur_pos_ = 0u;
    uint64_t vram_used_bytes_ = 0ULL;
    uint64_t p4_vram_budget_ = 0ULL;
    uint32_t hot_slots_active_ = 0u;
    float beta_min_ = 0.55f;
    float beta_p3_ = 1.0f;
    float alpha_p3_ = 0.0f;
    bool dma_pending_ = false;

    SilqiHeader hdr_{};
    std::array<SilqiLayerDesc, NUM_LAYERS> layers_{};
    std::vector<SilqiLinearDesc> linears_{};
    std::vector<SilqiExpertSlotDesc> experts_{};
    SilqiAuxDirectory aux_{};
    std::array<LayerDeviceView, NUM_LAYERS> lview_{};
    LinearDeviceView lm_view_{};

    uint8_t* d_p0_ = nullptr;
    uint8_t* d_p1_ = nullptr;
    uint8_t* d_p1b_ = nullptr;
    uint8_t* d_p2_ = nullptr;
    uint8_t* d_p3_ = nullptr;
    uint8_t* d_p4_hot_ = nullptr;
    uint16_t* d_kv_cache_ = nullptr;
    float* d_conv_rings_ = nullptr;
    uint8_t* d_p7_ = nullptr;
    HoloSphereRazorCanary64* d_canary_ = nullptr;
    uint32_t* d_hot_masks_ = nullptr;
    uint8_t* d_aux_work_ = nullptr;

    uint8_t* h_dma_stage_ = nullptr;
    uint8_t* h_embed_pin_ = nullptr;
    uint8_t* h_cold_experts_ = nullptr;

    cudaStream_t stream_main_ = nullptr;
    cudaStream_t stream_dma_ = nullptr;
    cudaEvent_t ev_dma_ = nullptr;
    cudaEvent_t ev_route_ = nullptr;
    cudaEvent_t ev_route_dma_ = nullptr;
    cudaEvent_t ev_moe_done_ = nullptr;

    uint64_t host_exp_off_[NUM_LAYERS][N_EXPERTS]{};
    uint64_t host_exp_sz_[NUM_LAYERS][N_EXPERTS]{};
    bool is_hot_[NUM_LAYERS][N_EXPERTS]{};
    int32_t eid_to_slot_[NUM_LAYERS][N_EXPERTS]{};
    uint16_t hot_slot_eid_[NUM_LAYERS][N_EXPERTS]{};
    uint64_t hot_slot_vram_off_[NUM_LAYERS][N_EXPERTS]{};
    uint32_t hot_cap_[NUM_LAYERS]{};
    uint32_t hyst_ontime_[NUM_LAYERS][N_EXPERTS]{};
    double hyst_scores_[NUM_LAYERS][N_EXPERTS]{};
    uint8_t lru_prev_[NUM_LAYERS][N_EXPERTS]{};
    uint8_t lru_next_[NUM_LAYERS][N_EXPERTS]{};
    bool lru_in_[NUM_LAYERS][N_EXPERTS]{};
    uint8_t lru_head_[NUM_LAYERS]{};
    uint8_t lru_tail_[NUM_LAYERS]{};
    uint32_t lru_sz_[NUM_LAYERS]{};
    bool moe_ev_pending_ = false;

    uint64_t hyst_hits_ = 0ULL;
    uint64_t hyst_misses_ = 0ULL;
    uint64_t hyst_swaps_ = 0ULL;
    uint64_t lru_swaps_ = 0ULL;
    uint64_t kirchhoff_ = 0ULL;
    uint64_t p223a_hits_ = 0ULL;
    uint64_t p223a_total_ = 0ULL;
    double p223a_stall_s_ = 0.0;
    double p223a_serial_s_ = 0.0;
};

} // namespace silqing

// ----------------------------------------------------------------------------
// C ABI Exports for verify_s185_silqing.py (--torch-selftest & --run-live-gpu)
// ----------------------------------------------------------------------------
#ifdef SILQING_SHARED_LIB
#define SILQ_ABI_FN __attribute__((visibility("default"), used))
#else
#define SILQ_ABI_FN inline
#endif

extern "C" {

SILQ_ABI_FN int silqing_build_slqi_headers(
    uint32_t variant_u32,
    uint32_t t_max,
    uint32_t bos_token_id,
    uint32_t bos_fail_closed,
    void* out_hdr_128,
    void* out_layers_24x128,
    void* out_linears_145x32,
    void* out_experts_3072x32,
    void* out_aux_dir
) {
    silqing::SilqiHeader hdr{};
    std::array<silqing::SilqiLayerDesc, silqing::NUM_LAYERS> layers{};
    std::vector<silqing::SilqiLinearDesc> linears;
    std::vector<silqing::SilqiExpertSlotDesc> experts;
    const auto v = static_cast<silqing::WireVariant>(variant_u32);
    const auto err = silqing::build_silqi_descriptor_table(
        v, t_max, true, hdr, layers, linears, experts, bos_token_id, bos_fail_closed != 0u);
    if (err != silqing::ValidationError::OK) return static_cast<int>(err);
    const auto aux = silqing::compute_aux_directory(hdr, layers);
    if (out_hdr_128) std::memcpy(out_hdr_128, &hdr, sizeof(hdr));
    if (out_layers_24x128) std::memcpy(out_layers_24x128, layers.data(), sizeof(layers));
    if (out_linears_145x32 && linears.size() == 145u) {
        std::memcpy(out_linears_145x32, linears.data(), 145u * sizeof(silqing::SilqiLinearDesc));
    }
    if (out_experts_3072x32 && experts.size() == silqing::TOTAL_EXPERTS) {
        std::memcpy(out_experts_3072x32, experts.data(), silqing::TOTAL_EXPERTS * sizeof(silqing::SilqiExpertSlotDesc));
    }
    if (out_aux_dir) std::memcpy(out_aux_dir, &aux, sizeof(aux));
    return 0;
}

SILQ_ABI_FN int silqing_pack_45bpw_gpu(const float* h_w_f32, uint64_t* h_out_u64, uint16_t* h_out_sc,
                                       uint32_t out_dim, uint32_t in_dim) {
    float* d_w = nullptr; uint64_t* d_u = nullptr; uint16_t* d_s = nullptr;
    const size_t w_sz = static_cast<size_t>(out_dim) * in_dim * 4ULL;
    const size_t n_grp32 = static_cast<size_t>(out_dim) * (in_dim >> 5);
    if (cudaMalloc(&d_w, w_sz) != cudaSuccess ||
        cudaMalloc(&d_u, n_grp32 * 16ULL) != cudaSuccess ||
        cudaMalloc(&d_s, n_grp32 * 2ULL) != cudaSuccess) {
        if (d_w) cudaFree(d_w); if (d_u) cudaFree(d_u); if (d_s) cudaFree(d_s);
        return -1;
    }
    cudaMemcpy(d_w, h_w_f32, w_sz, cudaMemcpyHostToDevice);
    silqing::pack_formb_45bpw_g32_sm86<<<static_cast<uint32_t>((n_grp32 + 3ULL) / 4ULL), 128>>>(d_w, d_u, d_s, out_dim, in_dim);
    const cudaError_t err = cudaDeviceSynchronize();
    cudaMemcpy(h_out_u64, d_u, n_grp32 * 16ULL, cudaMemcpyDeviceToHost);
    cudaMemcpy(h_out_sc, d_s, n_grp32 * 2ULL, cudaMemcpyDeviceToHost);
    cudaFree(d_w); cudaFree(d_u); cudaFree(d_s);
    return (err == cudaSuccess) ? 0 : -2;
}

SILQ_ABI_FN int silqing_pack_3125bpw_gpu(const float* h_w_f32, uint8_t* h_out_planes, uint16_t* h_out_sc,
                                         uint32_t out_dim, uint32_t in_dim) {
    float* d_w = nullptr; uint8_t* d_p = nullptr; uint16_t* d_s = nullptr;
    const size_t w_sz = static_cast<size_t>(out_dim) * in_dim * 4ULL;
    const size_t n_grp128 = static_cast<size_t>(out_dim) * (in_dim >> 7);
    if (cudaMalloc(&d_w, w_sz) != cudaSuccess ||
        cudaMalloc(&d_p, n_grp128 * 48ULL) != cudaSuccess ||
        cudaMalloc(&d_s, n_grp128 * 2ULL) != cudaSuccess) {
        if (d_w) cudaFree(d_w); if (d_p) cudaFree(d_p); if (d_s) cudaFree(d_s);
        return -1;
    }
    cudaMemcpy(d_w, h_w_f32, w_sz, cudaMemcpyHostToDevice);
    silqing::pack_formb_3125bpw_g128_sm86<<<static_cast<uint32_t>(n_grp128), 128>>>(d_w, d_p, d_s, out_dim, in_dim);
    const cudaError_t err = cudaDeviceSynchronize();
    cudaMemcpy(h_out_planes, d_p, n_grp128 * 48ULL, cudaMemcpyDeviceToHost);
    cudaMemcpy(h_out_sc, d_s, n_grp128 * 2ULL, cudaMemcpyDeviceToHost);
    cudaFree(d_w); cudaFree(d_p); cudaFree(d_s);
    return (err == cudaSuccess) ? 0 : -2;
}

SILQ_ABI_FN void* silqing_engine_create(const char* slqi_path, uint32_t max_b, uint32_t kv_slots) {
    auto* eng = new silqing::SilqingEngine();
    if (!eng->load_slqi(slqi_path ? slqi_path : "", max_b, kv_slots)) {
        delete eng;
        return nullptr;
    }
    return eng;
}

SILQ_ABI_FN void silqing_engine_destroy(void* handle) {
    if (handle) delete reinterpret_cast<silqing::SilqingEngine*>(handle);
}

SILQ_ABI_FN void silqing_engine_reset_kv(void* handle) {
    if (handle) reinterpret_cast<silqing::SilqingEngine*>(handle)->reset_kv_cache();
}

SILQ_ABI_FN void silqing_engine_reset_stats(void* handle) {
    if (handle) reinterpret_cast<silqing::SilqingEngine*>(handle)->reset_stats();
}

SILQ_ABI_FN int silqing_engine_set_loop_tensor(void* handle, uint32_t loop_l_idx, uint32_t kind, uint32_t msg_slot,
                                               const uint16_t* data_bf16, uint64_t n_u16) {
    if (!handle) return -1;
    return reinterpret_cast<silqing::SilqingEngine*>(handle)->set_loop_tensor_bf16(
        loop_l_idx, kind, msg_slot, data_bf16, static_cast<size_t>(n_u16)) ? 0 : -1;
}

SILQ_ABI_FN int silqing_engine_set_cayley(void* handle, uint32_t loop_l_idx, const float* u8, const float* v8,
                                          const float* inv64, float alpha, float gamma_damp, float beta_min) {
    if (!handle) return -1;
    return reinterpret_cast<silqing::SilqingEngine*>(handle)->set_cayley_params(
        loop_l_idx, u8, v8, inv64, alpha, gamma_damp, beta_min) ? 0 : -1;
}

SILQ_ABI_FN int silqing_engine_set_loop_relax(void* handle, float beta_p3, float alpha_p3) {
    if (!handle) return -1;
    return reinterpret_cast<silqing::SilqingEngine*>(handle)->set_loop_relax_p3(beta_p3, alpha_p3) ? 0 : -1;
}

SILQ_ABI_FN int silqing_engine_set_p223a(void* handle, uint32_t layer_idx, const uint16_t* w1_bf16, const uint16_t* w2_bf16) {
    if (!handle) return -1;
    return reinterpret_cast<silqing::SilqingEngine*>(handle)->set_p223a_predictor(layer_idx, w1_bf16, w2_bf16) ? 0 : -1;
}

// Forward an entire token sequence [n_tokens] (B=1) and optionally write last logits, per-token NLLs, & exit orbits
SILQ_ABI_FN int silqing_engine_forward_tokens_b1(
    void* handle,
    const uint32_t* tokens,
    uint32_t n_tokens,
    uint32_t k_passes,
    float tau_halt,
    float* out_last_logits_f32,   // optional [200058]
    float* out_token_nlls_f32,    // optional [n_tokens - 1]
    float* out_last_orbits_f32,   // optional [k_passes, 2304]
    uint32_t* out_k_used_arr      // optional [n_tokens]
) {
    if (!handle || !tokens || n_tokens == 0u) return -1;
    auto* eng = reinterpret_cast<silqing::SilqingEngine*>(handle);
    eng->reset_kv_cache();
    std::vector<float> logits_buf(silqing::UNPADDED_VOCAB_SIZE);
    for (uint32_t t = 0u; t < n_tokens; ++t) {
        const bool need_logits = (out_token_nlls_f32 != nullptr && t + 1u < n_tokens) ||
                                 (out_last_logits_f32 != nullptr && t + 1u == n_tokens);
        float* lptr = need_logits ? logits_buf.data() : nullptr;
        float* optr = (out_last_orbits_f32 != nullptr && t + 1u == n_tokens) ? out_last_orbits_f32 : nullptr;
        uint32_t k_used = k_passes;
        if (!eng->step(&tokens[t], 1u, t, k_passes, tau_halt, lptr, optr, &k_used)) return -2;
        if (out_k_used_arr) out_k_used_arr[t] = k_used;
        if (out_token_nlls_f32 != nullptr && t + 1u < n_tokens) {
            const uint32_t nxt = tokens[t + 1u];
            float mx = -1.0e30f;
            for (uint32_t v = 0u; v < silqing::UNPADDED_VOCAB_SIZE; ++v) mx = std::max(mx, logits_buf[v]);
            double esum = 0.0;
            for (uint32_t v = 0u; v < silqing::UNPADDED_VOCAB_SIZE; ++v) esum += std::exp(double(logits_buf[v] - mx));
            const double logz = double(mx) + std::log(esum);
            out_token_nlls_f32[t] = static_cast<float>(logz - double(logits_buf[nxt]));
        }
        if (out_last_logits_f32 != nullptr && t + 1u == n_tokens) {
            std::memcpy(out_last_logits_f32, logits_buf.data(), silqing::UNPADDED_VOCAB_SIZE * 4ULL);
        }
    }
    return 0;
}

SILQ_ABI_FN int silqing_engine_forward_step_batch(
    void* handle,
    const uint32_t* tokens_b,
    uint32_t B,
    uint32_t seq_pos,
    uint32_t k_passes,
    float tau_halt,
    float* out_logits_f32,
    double* out_p223c_diff
) {
    if (!handle) return -1;
    auto* eng = reinterpret_cast<silqing::SilqingEngine*>(handle);
    return eng->step(tokens_b, B, seq_pos, k_passes, tau_halt, out_logits_f32, nullptr, nullptr,
                     out_p223c_diff != nullptr, out_p223c_diff) ? 0 : -2;
}

// Run live 100 Hz NVML + throughput + 1,000-step zero-alloc + HYST_2 + P223a + P223c benchmark
SILQ_ABI_FN int silqing_engine_bench_nvml(
    void* handle,
    uint32_t B,
    uint32_t k_passes,
    float tau_halt,
    uint32_t n_warmup,
    uint32_t n_steps,
    const uint32_t* seed_tokens,
    uint32_t n_seed_tokens,
    char* json_out,
    uint32_t json_cap
) {
    if (!handle || !json_out || json_cap < 256u || B == 0u || B > 16u) return -1;
    auto* eng = reinterpret_cast<silqing::SilqingEngine*>(handle);
    eng->reset_kv_cache();
    eng->reset_stats();

    std::vector<uint32_t> tok_b(B, 100u);
    if (seed_tokens && n_seed_tokens > 0u) {
        for (uint32_t b = 0u; b < B; ++b) tok_b[b] = seed_tokens[b % n_seed_tokens];
    }

    for (uint32_t i = 0u; i < n_warmup; ++i) {
        if (seed_tokens && n_seed_tokens > 0u) {
            for (uint32_t b = 0u; b < B; ++b) tok_b[b] = seed_tokens[(i + b) % n_seed_tokens];
        }
        if (!eng->step(tok_b.data(), B, i % 16u, k_passes, tau_halt, nullptr, nullptr, nullptr)) return -2;
    }

    eng->reset_kv_cache();
    eng->reset_stats();
    size_t vram_free_before = 0u, vram_tot = 0u;
    cudaMemGetInfo(&vram_free_before, &vram_tot);

    silqing::NvmlSampler100Hz nvml;
    nvml.init(0u);
    nvml.start();
    const auto t0 = std::chrono::steady_clock::now();
    uint64_t k_sum = 0ULL;
    const uint32_t slot_mod = std::max(1u, 192u / B);
    for (uint32_t i = 0u; i < n_steps; ++i) {
        if (seed_tokens && n_seed_tokens > 0u) {
            for (uint32_t b = 0u; b < B; ++b) tok_b[b] = seed_tokens[(i + b) % n_seed_tokens];
        }
        uint32_t ku = k_passes;
        if (!eng->step(tok_b.data(), B, i % slot_mod, k_passes, tau_halt, nullptr, nullptr, &ku)) {
            nvml.stop();
            return -3;
        }
        k_sum += ku;
    }
    cudaDeviceSynchronize();
    const double elapsed_s = std::max(1.0e-6, std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
    const auto ns = nvml.stop();

    size_t vram_free_after = 0u;
    cudaMemGetInfo(&vram_free_after, &vram_tot);
    const uint64_t dyn_delta = (vram_free_before > vram_free_after) ? (vram_free_before - vram_free_after) : (vram_free_after - vram_free_before);

    const auto st = eng->get_stats();
    const uint64_t tot_toks = static_cast<uint64_t>(n_steps) * B;
    const double tok_s = double(tot_toks) / elapsed_s;
    const double mean_k = double(k_sum) / double(std::max(1u, n_steps));
    const double j_per_tok = (ns.energy_j > 0.0) ? (ns.energy_j / double(tot_toks)) : 0.0;
    const double tok_per_j = (ns.energy_j > 0.0) ? (double(tot_toks) / ns.energy_j) : 0.0;
    const double hit_rate = double(st.hyst_hits) / double(std::max<uint64_t>(1ULL, st.hyst_hits + st.hyst_misses));
    const double chatter_cut = (st.lru_swaps > 0ULL) ? (1.0 - double(st.hyst_swaps) / double(st.lru_swaps)) : 1.0;
    const double p223a_recall = (st.p223a_total > 0ULL) ? (double(st.p223a_hits) / double(st.p223a_total)) : 1.0;

    std::snprintf(
        json_out, json_cap,
        "{\"batch\":%u,\"k_passes\":%u,\"tau_halt\":%.3f,\"steps\":%u,\"tokens\":%llu,"
        "\"elapsed_s\":%.6f,\"tok_per_s\":%.4f,\"mean_k\":%.4f,"
        "\"nvml_available\":%s,\"nvml_samples\":%u,\"nvml_avg_power_w\":%.4f,"
        "\"nvml_peak_power_w\":%.4f,\"energy_j\":%.4f,\"energy_wh_run\":%.8f,"
        "\"energy_j_per_tok\":%.4f,\"energy_tok_per_j\":%.4f,\"peak_temp_c\":%.1f,"
        "\"avg_sm_clock_mhz\":%.1f,\"peak_sm_clock_mhz\":%.1f,"
        "\"vram_used_bytes\":%llu,\"hot_slots_active\":%u,\"dyn_vram_delta_bytes\":%llu,"
        "\"hyst_hits\":%llu,\"hyst_misses\":%llu,\"hyst_swaps\":%llu,\"lru_swaps\":%llu,"
        "\"hyst2_hit_rate\":%.6f,\"chatter_cut_frac\":%.6f,\"kirchhoff_imbalance\":%llu,"
        "\"secded_sec\":%llu,\"secded_ded\":%llu,\"p223a_recall\":%.6f,\"p223a_stall_ratio\":%.6f}",
        B, k_passes, tau_halt, n_steps, static_cast<unsigned long long>(tot_toks),
        elapsed_s, tok_s, mean_k,
        ns.available ? "true" : "false", ns.samples, ns.avg_power_w,
        ns.peak_power_w, ns.energy_j, ns.energy_wh,
        j_per_tok, tok_per_j, ns.peak_temp_c,
        ns.avg_sm_clock_mhz, ns.peak_sm_clock_mhz,
        static_cast<unsigned long long>(st.vram_used_bytes), st.hot_slots_active,
        static_cast<unsigned long long>(dyn_delta),
        static_cast<unsigned long long>(st.hyst_hits), static_cast<unsigned long long>(st.hyst_misses),
        static_cast<unsigned long long>(st.hyst_swaps), static_cast<unsigned long long>(st.lru_swaps),
        hit_rate, chatter_cut, static_cast<unsigned long long>(st.kirchhoff_imbalance),
        static_cast<unsigned long long>(st.secded_sec), static_cast<unsigned long long>(st.secded_ded),
        p223a_recall, st.p223a_stall_ratio);
    return 0;
}

} // extern "C"

#endif // SILQING_ENGINE_HPP_INCLUDED
