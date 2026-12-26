# Bronze Dial v2 Pure-Systems Hardware Compiler & Exact `sm_86` Saturation-Queueing Theorem

**Domain Scope:** 100% PURE GPU ISA / PTX `cp.async` DMA Scheduling, Hardware Queueing Theory, Shared-Memory Bank-Conflict Combinatorics, and Formal Static Compiler Verification (`--scope systems`).
**Strict Rules:** CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), ZERO GPU runs, ZERO `lake build` (author `.lean` files cleanly for post-GPU verification), ZERO `git push`.

## Primary T0 Inputs (Real `sm_86` Silicon Cycle Measurements & Static Schedule Tables)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/KERNELS_STEP0_PR_RECEIPT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/step0_sm86_calibration/`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/step0b_static_cp_async/`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/dial_compiler_suite/`

## Headline Breakthrough Objectives
In our prior `sm_86` silicon calibration (`Moissanite-Labs/kernels#47`), static compile-time `cp.async.wait_group <K>` beat runtime `switch(k)` by **`2.165x`** and naive copies by **`3.602x`** (`294/294` static schedule wins across all cells!), while odd-stride shared-memory addressing beat software XOR swizzling by **`3.689x`** (`23.096` vs `85.201` cycles). However, the simple linear Step-0B analytical planner failed (`6.90%` median error, `1/404` order reversal) because physical silicon hits a sharp **copy-queue throughput saturation knee at `B_sat = 6`** (`N=64` lag `6/7/8/9` = `4506 / 4505 / 4490 / 4468` cycles).

Push this to a **landmark, publication-grade pure-systems & formal-compiler breakthrough** under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/bronze_dial_compiler_v2/`:

1. **Theorem 1 — Exact Saturated Copy-Queue Throughput Law (`(L, B_sat, r_issue, r_drain)`):**
   - Derive from first principles (Little's Law + finite hardware in-flight MSHR/copy-queue capacity `B_sat` + warp issue latency + L2/DRAM steady-state drain rate + tail flush) the exact analytical cycle model `T(N, B)` for pipelined `cp.async.wait_group <K>` DAGs.
   - Validate **strictly out-of-sample** (preregistered train/held-out `(N, B)` splits + leave-one-`N`-out + matched permutation nulls!) against the exact primary silicon measurements in `step0b_static_cp_async/` (ZERO data leakage, ZERO overfitting!).
   - Target: shatter the prior `6.90%` median error & `1/404` reversal -> achieve **`< 2.0%` held-out median error & `0/404` order reversals** (report honest Law-4 numbers including worst-case residual and exact minimal failure boundary if any!).
2. **Theorem 2 — Exact Hardware-Minimal Conflict-Free SRAM Bijection Theorem:**
   - Prove the exact algebraic characterization of bank-conflict-free index maps `f: Z_M x Z_W -> Z_{2^k}` on `2^k`-bank shared memory, and prove the PTX instruction-issue lower bound showing why affine odd-stride layouts (`gcd(s, 2^k) = 1`) strictly dominate XOR swizzling in warp issue slots (`23.096` vs `85.201` cycles on `sm_86`, `3.689x`), together with the exact memory-overhead vs ALU-latency Pareto frontier!
3. **Deliverable 3 — Zero-Branch `constexpr` C++20 PTX Schedule Synthesizer + Lean 4 Soundness Proof:**
   - Write a clean, self-contained C++20 `constexpr` template library (`branchless_ptx_synth.hpp`) that compiles arbitrary static copy DAGs `(N, B, tile_bytes, B_sat)` into provably optimal branchless `cp.async.wait_group <K>` immediate schedules (guaranteed `0` runtime `switch(k)` divergence, compile-time `static_assert` liveness & live-slot `<= B_sat` bounds) + compile & run a C++20 host unit test suite (`g++ -std=c++20 -O2 -Wall -Wextra -Werror`) validating 100% of schedules against `step0b_static_cp_async/`!
   - Author a clean, `0-sorry` Lean 4 formalization (`BronzeDialQueueTheorem.lean`, standard axioms only — do NOT run `lake build` yet!) proving: (a) the saturated queue throughput inequality & `B_sat` monotonicity/plateau theorem, (b) the odd-stride `gcd(s, 2^k) = 1` conflict-free bijection theorem, and (c) schedule liveness/safety of the emitted `wait_group <K>` sequence.
4. **Verification & Receipt:**
   - Verify all Python validation scripts in `3x` R4 modes (`python3 -I -B`, `-I -O -B`, `-I -B -W error`, `0` bare asserts, pure stdlib/`fractions.Fraction` exact arithmetic for combinatorics).
   - Write `THEOREM_AND_BENCHMARK_REPORT.md`, `SHA256SUMS`, and concise `<=25L` receipt `BRONZE_DIAL_V2_OPUS56_RECEIPT.md`.
