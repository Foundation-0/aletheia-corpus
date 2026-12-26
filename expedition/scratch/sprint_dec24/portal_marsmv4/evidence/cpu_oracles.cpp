#include "othello8.h"
#include "marsv4_cpu_ref.h"
#include "mp2s_optimizer.h"
#include "exact_solver.h"

#include <bit>
#include <chrono>
#include <cmath>
#include <iostream>
#include <limits>
#include <numeric>
#include <string_view>

using namespace marsv4::cpu;
using namespace marsv4::othello8;

namespace trainer_test {
using namespace marsv4::cpu;
#define ForwardLossFp64V4 TrainerForwardLossFp64V4
#define RunQ15ParityV4 TrainerRunQ15ParityV4
#include "trainer_host_extract.h"
#undef RunQ15ParityV4
#undef ForwardLossFp64V4
}

bool parity() {
    const auto sp = V4Spec::Build(4);
    std::vector<float> weights(sp.total_params, 0.0f);
    for (int t = 0; t < 3; ++t)
        for (int h = 0; h < sp.H; ++h)
            weights[sp.off_tile + t * sp.D + h * 3 + 2] = 0.5f;
    const float bias = 0.121234f;
    weights[sp.off_bv2] = bias;
    const auto initial = Othello8State::Initial();
    Tier1Sample probe{};
    probe.my = initial.my;
    probe.opp = initial.opp;
    probe.legal_mask = initial.LegalMask();
    probe.best_sq = std::countr_zero(probe.legal_mask);

    const auto cpu = RunQ15ParityV4(sp, weights, {probe});
    const auto trainer = trainer_test::TrainerRunQ15ParityV4(sp, weights, {probe});
    const double expected = std::tanh(double(bias));
    const double q15 = std::tanh(std::round(32768.0 * bias) / 32768.0);
    std::printf("INT8 oracle=%.16f CPU=%.16f trainer_host=%.16f Q15=%.16f CPU_Q15=%.16f trainer_Q15=%.16f\n",
                expected, cpu.mae_int8, trainer.mae_int8, q15, cpu.mae_q15, trainer.mae_q15);
    return cpu.valid && trainer.valid
        && std::abs(cpu.mae_int8 - expected) < 1e-14
        && std::abs(trainer.mae_int8 - expected) < 1e-14
        && std::abs(cpu.mae_q15 - q15) < 1e-14
        && std::abs(trainer.mae_q15 - q15) < 1e-14
        && std::abs(cpu.mae_fp32 - expected) < 1e-14
        && std::abs(trainer.mae_fp32 - expected) < 1e-14;
}

bool decay() {
    using Slot = std::tuple<std::string, int, int, int, bool>;
    const std::vector<Slot> slots{{"decay", 0, 2, 2, true}, {"skip", 4, 2, 2, false}};
    cybernetics::Mp2sHybridOptimizer optimizer;
    optimizer.Init(9, {1,1,1,1,0,0,0,0,1}, slots);
    float weights[] = {1, -2, 3, 4, 1, -2, 3, 4, 1};
    const float zero[9]{};
    optimizer.Step(weights, zero, 0.1f, 0.2f);
    const float expected_decay = 1.0f - 0.1f * 0.2f;
    std::printf("zero gradient: matrix=%.9f excluded=%.9f scalar=%.9f target=%.9f\n",
                weights[0], weights[4], weights[8], expected_decay);

    cybernetics::Mp2sHybridOptimizer with_decay, no_decay;
    with_decay.Init(4, {1,1,1,1}, {slots.front()});
    no_decay.Init(4, {1,1,1,1}, {slots.front()});
    float w_decay[] = {1,2,3,4}, w_none[] = {1,2,3,4};
    const float grad[] = {0.25f, -0.3f, 0.12f, 0.5f};
    with_decay.Step(w_decay, grad, 0.1f, 0.2f);
    no_decay.Step(w_none, grad, 0.1f, 0.0f);
    double delta_error = 0.0;
    for (int i = 0; i < 4; ++i)
        delta_error = std::max(delta_error, std::abs(double(w_none[i]) - w_decay[i] -
                               (i + 1.0) * (1.0 - expected_decay)));
    std::printf("nonzero gradient: decoupled update residual=%.3g\n", delta_error);
    return weights[0] == expected_decay && weights[1] == -2 * expected_decay
        && weights[2] == 3 * expected_decay && weights[3] == 4 * expected_decay
        && weights[4] == 1 && weights[5] == -2 && weights[6] == 3 && weights[7] == 4
        && weights[8] == expected_decay && delta_error < 3e-7;
}

uint64_t coordinate_flips(uint64_t my, uint64_t opp, int square) {
    if ((my | opp) & (1ULL << square)) return 0;
    uint64_t result = 0;
    for (int dr : {-1, 0, 1}) for (int dc : {-1, 0, 1}) {
        if (dr == 0 && dc == 0) continue;
        uint64_t ray = 0;
        for (int r = square / 8 + dr, c = square % 8 + dc;
             r >= 0 && r < 8 && c >= 0 && c < 8; r += dr, c += dc) {
            const uint64_t next = 1ULL << (r * 8 + c);
            if (opp & next) ray |= next;
            else {
                if (my & next) result |= ray;
                break;
            }
        }
    }
    return result;
}

bool audit() {
    using Solver = marsv4_mac::ExactEndgameSolver;
    const auto sp = V4Spec::Build(4);
    const auto initial = Othello8State::Initial();
    const int starts[] = {sp.off_tile, sp.blk[0].mqk_abw, sp.blk[1].mqk_abw,
                          sp.off_wvc, sp.off_mtype, sp.off_vthin, sp.off_bpol, sp.total_params};
    const auto slots = trainer_test::BuildV4Mp2sMatrices(sp);
    int matrix_params = 0;
    for (const auto& [name, offset, rows, cols, dec] : slots)
        matrix_params += rows * cols;
    std::printf("schema H=%d D=%d K=%d+%d+%d params=%d f32_bytes=%d spans=%zu slots=%zu slot_params=%d\n",
                sp.H, sp.D, sp.K1, sp.K2, sp.Km, sp.total_params, 16 + 4 * sp.total_params,
                sp.spans.size(), slots.size(), matrix_params);
    std::printf("section parameter counts:");
    for (int i = 0; i < 7; ++i) std::printf(" %d", starts[i+1] - starts[i]);
    std::printf("\n  micro-attn/mix=%d/%d macro-attn/mix=%d/%d\n",
                sp.blk[0].pin - sp.blk[0].mqk_abw, sp.blk[1].mqk_abw - sp.blk[0].pin,
                sp.off_m_pin - sp.off_mtype, sp.off_vthin - sp.off_m_pin);

    double max_gerr = 0, max_mean = 0, max_ana_d4 = 0;
    for (int k = 0; k < kAnaOps; ++k) {
        for (int j = 0; j < kAnaOps; ++j) {
            double inner = 0;
            for (int p = 0; p < 4096; ++p) inner += h_ana64_f64[k][p] * h_ana64_f64[j][p];
            max_gerr = std::max(max_gerr, std::abs(inner / 4096 - (j == k)));
        }
        for (int j = 0; j < 64; ++j) {
            double sum = 0;
            for (int l = 0; l < 64; ++l) {
                sum += h_ana64_f64[k][64*j + l];
                for (int sym = 0; sym < 8; ++sym) {
                    const double t = h_ana64_f64[k][64*D4MapSq(sym,j) + D4MapSq(sym,l)];
                    max_ana_d4 = std::max(max_ana_d4, std::abs(t - h_ana64_f64[k][64*j + l]));
                }
            }
            max_mean = std::max(max_mean, std::abs(sum / 64));
        }
    }
    std::printf("11-basis: Gram residual %.3e, row mean %.3e, D4 residual %.3e\n",
                max_gerr, max_mean, max_ana_d4);

    unsigned max_ulp = 0;
    float at_x = 0;
    for (int i = -126 * 4096; i < 126 * 4096; i += 8) {
        alignas(32) float xs[8], ys[8];
        for (int l = 0; l < 8; ++l) xs[l] = (i + l) / 4096.0f;
        _mm256_store_ps(ys, avx2_exp2_ps(_mm256_load_ps(xs)));
        for (int l = 0; l < 8; ++l) {
            const auto ref = std::bit_cast<unsigned>(float(std::exp2(double(xs[l]))));
            const auto got = std::bit_cast<unsigned>(ys[l]);
            const unsigned ulp = ref > got ? ref - got : got - ref;
            if (ulp > max_ulp) { max_ulp = ulp; at_x = xs[l]; }
        }
    }
    std::printf("exp2 FP64 oracle rounded to FP32: max_ulp=%u at x=%.9g on 1032192 grid points\n", max_ulp, at_x);
    const bool optimizer_ok = cybernetics::VerifyMp2sAndDyadicGates();
    const double B[] = {0,0,1}, n[] = {1e-6,0,-std::sqrt(1.0 - 1e-12)}, s[] = {0,0,-1};
    double nf[3], sf[3];
    cybernetics::S2LlgDyadicF64(n,B,0.9,0.45,1.25,0,nf);
    cybernetics::S2LlgDyadicF64(s,B,0.9,0.45,1.25,0,sf);
    const double gain = std::hypot(nf[0]-sf[0], nf[1]-sf[1], nf[2]-sf[2]) /
                        std::hypot(n[0]-s[0], n[1]-s[1], n[2]-s[2]);
    std::printf("fixed-field antipode local gain=%.9f\n", gain);

    // A valid SPD C and SPD warm start Z can give indefinite sym(CZ).
    const double C[] = {4, 0, 0, 0.25}, Z0[] = {1, 0.9, 0.9, 1};
    std::vector<double> Z(Z0,Z0+4), P4{1,0,0,1}, t1(4), t2(4), t3(4), Y(4);
    cybernetics::mp2s_detail::RefreshP4AndQ(C,Z.data(),P4.data(),2,0,0,t1,t2,t3,Y);
    std::printf("SPD inputs sym(CZ): determinant=%+.9f\n", Y[0]*Y[3] - Y[1]*Y[2]);
    std::vector<double> warm{1,0,0,1};
    const double diag[] = {0.05, 0, 0, 1.95};
    cybernetics::mp2s_detail::RefreshP4AndQ(diag,warm.data(),P4.data(),2,2,2,t1,t2,t3,Y);
    std::vector<double> Q(4);
    cybernetics::mp2s_detail::ComputeExactQFromP4(P4.data(),Q.data(),2,t1);
    std::printf("finite refresh diag(0.05,1.95), two steps per stage, QC-I diag=(%+.9f,%+.9f)\n",
                Q[0]*diag[0]-1, Q[3]*diag[3]-1);

    std::mt19937 rng(20261226u);
    Solver solver(1);
    int boards = 0, bad_moves = 0, bad_sym = 0, bad_search = 0, exact_cases = 0, forced_passes = 0;
    for (int game = 0; game < 96; ++game) {
        auto state = initial;
        while (!state.IsTerminal()) {
            ++boards;
            uint64_t ref = 0;
            for (int q = 0; q < 64; ++q) {
                const auto f = coordinate_flips(state.my,state.opp,q);
                if (!f) continue;
                ref |= 1ULL << q;
                bad_moves += f != FlipsBitboard(state.my,state.opp,q);
                bad_moves += f != Solver::FlipsSimd(state.my,state.opp,q);
            }
            bad_moves += ref != state.LegalMask();
            bad_moves += ref != Solver::LegalMovesSimd(state.my,state.opp);
            for (int sym = 0; sym < 8; ++sym) {
                const auto m = D4MapMask(sym,state.my), o = D4MapMask(sym,state.opp);
                bad_sym += LegalMovesBitboard(m,o) != D4MapMask(sym,ref);
            }
            if (state.EmptyCount() == 7 && ref) {
                int val = 0;
                const int best = solver.SolveBestMove(state,val);
                const int true_val = Solver::RefMinimax(state.my,state.opp,-65,65,false);
                bad_search += val != true_val;
                const auto child = state.Apply(best);
                bad_search += -Solver::RefMinimax(child.my,child.opp,-65,65,false) != true_val;
                ++exact_cases;
            }
            if (!ref) ++forced_passes;
            state = state.Apply(PickRandomMove(state,rng));
        }
    }
    std::printf("SWAR/SIMD coordinate oracle: %d boards %d forced passes, move errors=%d, D4 errors=%d, seven-empty exact=%d errors=%d\n",
                boards,forced_passes,bad_moves,bad_sym,exact_cases,bad_search);
    std::printf("perft:");
    const uint64_t expected[] = {1,4,12,56,244,1396};
    bool perft_ok = true;
    for (int depth = 0; depth <= 8; ++depth) {
        const auto count = PerftOthello8(initial,depth);
        std::printf(" %llu", static_cast<unsigned long long>(count));
        if (depth <= 5 && expected[depth] != count) perft_ok = false;
    }
    std::printf("\n");

    CpuV4Model model;
    const auto params = sp.InitParams(20261226u);
    model.InitFromSpecParams(sp, params);
    const std::vector<double> params64(params.begin(), params.end());
    double dv = 0, dm = 0, dl = 0, symv = 0, symm = 0, syml = 0, norm = 0;
    auto st = initial;
    for (int k = 0; k < 20; ++k) {
        uint8_t board[64];
        PackBoardSym(st.my,st.opp,0,board);
        double vf, mf, l64[65], ne = 0;
        ForwardLossFp64V4(sp,params64,board,sp.K1,sp.K2,nullptr,nullptr,0,0,0,0,0,
                           l64,&vf,&mf,false,&ne);
        float mf32, l32[65];
        CpuV4Model::DumpTap tap{nullptr,nullptr,nullptr,nullptr,nullptr,&mf32,l32};
        const auto pv = model.Eval(st,1.0f,&tap);
        dv = std::max(dv,std::abs(vf-pv.value));
        dm = std::max(dm,std::abs(mf-mf32));
        norm = std::max(norm,ne);
        for (int p = 0; p < 65; ++p) dl = std::max(dl,std::abs(l64[p]-l32[p]));
        for (int sym = 1; sym < 8; ++sym) {
            const Othello8State transformed{D4MapMask(sym,st.my),D4MapMask(sym,st.opp),st.black_to_move,st.passed_last};
            float mmf, ll[65];
            CpuV4Model::DumpTap symtap{nullptr,nullptr,nullptr,nullptr,nullptr,&mmf,ll};
            const auto v = model.Eval(transformed,1.0f,&symtap).value;
            symv = std::max(symv,std::abs(double(v)-pv.value));
            symm = std::max(symm,std::abs(double(mmf)-mf32));
            for (int p = 0; p < 65; ++p)
                syml = std::max(syml,std::abs(double(ll[p==64 ? 64 : D4MapSq(sym,p)])-l32[p]));
        }
        for (int j = 0; j < 3 && !st.IsTerminal(); ++j) st = st.Apply(PickRandomMove(st,rng));
    }
    std::printf("20 synthetic boards full H4 AVX2 vs FP64: value=%.3e margin=%.3e logits=%.3e, FP64 norm residual=%.3e\n",dv,dm,dl,norm);
    std::printf("20x7 synthetic full H4 D4 AVX2 residuals: value=%.3e margin=%.3e logits=%.3e\n",symv,symm,syml);
    return perft_ok && bad_moves == 0 && bad_sym == 0 && bad_search == 0
        && max_gerr < 1e-10 && max_mean < 1e-10 && max_ana_d4 < 1e-10 && gain > 1
        && sp.total_params == 32666 && optimizer_ok;
}

int main(int argc, char** argv) {
    InitHostGeoTables();
    if (argc != 2) return 2;
    const std::string_view mode(argv[1]);
    if (mode == "parity") return parity() ? 0 : 1;
    if (mode == "decay") return decay() ? 0 : 1;
    if (mode == "audit") return audit() ? 0 : 1;
    return 2;
}
