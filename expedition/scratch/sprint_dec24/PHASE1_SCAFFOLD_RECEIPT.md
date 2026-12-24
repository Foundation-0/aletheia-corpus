# PHASE1 SCAFFOLD RECEIPT — CrystalSpec Modal H200 Stage-1 Kill Gate (CPU-Only Authoring)

**Date:** 2026-12-24 · **Author:** Qwen Code (CPU-only code authoring session)
**Package:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phase1_modal_crystalspec/`

## Constraints honored
- NO `modal run` invoked; NO local GPU used (`CUDA_VISIBLE_DEVICES=""` on every test run);
  NO cloud credits spent; NO access to `chabi/`.
- Grounding read (bounded slices): `MASTER_INFERENCE_CEILING_BLUEPRINT_DEC24.md`,
  `BLUEPRINT_L1_NEON.md`, `BLUEPRINT_L2_ASTRA.md`, `BLUEPRINT_L3_MISTRAL.md`,
  verified V5 kernel `gpu_async_hardware_mcp/kernels_v5.py` (full 225-line read).
- Zero bare `assert`s in all five files (AST-verified by the suite itself).
- `modal` is NOT installed in the local venv; the app is verified via `py_compile` +
  source/AST structure only and is never imported by the CPU suite.

## Files + SHA-256

| File | Lines | SHA-256 |
|---|---:|---|
| `phase1_modal_crystalspec/preflight_gate.py` | 274 | `6d532040c76003c4fdfccb9057817d1629bda4567349d2fbae88d28a8783f54c` |
| `phase1_modal_crystalspec/astra_rank4_head.py` | 145 | `e71ace3b2dd9a7c425a3d0218a9ef0106d21fe3050a0baf9e6f32c355e6d8194` |
| `phase1_modal_crystalspec/w4_manifold_drafter.py` | 481 | `5ace565db0580abc3b3776ba2abbc00a126bbd2a2d68513f365034738c03346f` |
| `phase1_modal_crystalspec/modal_stage1_app.py` | 442 | `bd33279fe614d3939195c95144a89a3a47d5dadbade5bfdab7bab6105d61cbe0` |
| `phase1_modal_crystalspec/test_phase1_r4_cpu.py` | 520 | `8f3325ec099beb07622e2d96047429ec458c25828e9052a3cf9a2e8589940f29` |

## What each module implements
1. **`preflight_gate.py`** — kaizen-delta-7 hard-zeroing gate: `step1_loss <= 3*ln(V)`,
   `future_diff == 0.0`, `query_diff > 1e-4`, `wall_ratio <= 2.0`, greedy/coupled identity
   `0` mismatches, rank consistency, coverage. Plus the exact Astra two-row late-conditioned
   rollout scheduler (committed-KV invariant, EOS on every emission incl. prefill,
   final-slot handling) and RNG-coupled sampling keyed by `(seed, output_index)` so rejected
   draft rows consume zero randomness. Every violation raises `RuntimeError`.
2. **`astra_rank4_head.py`** — `z=SiLU(Au)`, `[b0..b3]=reshape(Cz,4,h)`, `b0+=h`,
   `c(y)=[1,tanh(F RMS(E0[y]))]`; BOTH contraction-first training
   (`E0 @ (c@b)`) and projection-first single-`E0`-read deployment (`[h,b0..b3] @ E0.T`,
   FP16 Z-store, FP32 contraction). Xavier init, C×0.1, F×0.5 per blueprint.
3. **`w4_manifold_drafter.py`** — W4A16_g128 clip-search quantization, exact uint32 K-major
   pack/unpack (V5 layout), exact V5 FP16 mantissa-deposit unpack (`0x6400`, −1031, zero
   rounding), exact 4-level Q2 unpack (`(c<<1)|0x6400` − 1027 → {−3,−1,+1,+3}), STE W4/Q2
   linears, 1-layer manifold-locked tree drafter (16K-pruned or full vocab + `vocab_map`),
   restricted-vocab distillation loss, `measure_tau`, exact 2×2 `Delta_lock` evaluator
   (bar +0.25), and the verbatim `astra-w6u` marginal-gain stopping certificate
   `Delta_E_{k+1} <= E[L]_k*(T_draft+Delta_T_ver)/(T_ver+k*T_draft)` (O(depth) scalars,
   provably equals global throughput argmax at `Delta_T_ver=0`).
4. **`modal_stage1_app.py`** — `modal.App("crystalspec-stage1")`, `gpu="H200"`,
   `timeout=1200`, `retries=0`, `max_containers=1`, `buffer_containers=0`, 2 CPU/16 GiB;
   rate $0.00144772/s → 1200 s lifecycle = $1.737264 ≤ $1.80 hard cap; in-worker
   `BudgetWatchdog` (1080 s + $1.80 accrued); Modal Volume `crystalspec-stage1-cache`
   for HF cache + outputs; NVML power/temp sampling + energy counter (mJ) with trapezoid
   fallback → `J/tok`; `STAGE1_VERDICT.json` flushed + `volume.commit()` BEFORE teardown;
   hard `memory_allocated() == 0` exit check; CLI `--target-mode {w4,q2_islands,both}`,
   `--draft-mode {rank4_shared_e0,w4_1l_tree,both}`, `--smoke-only` (tiny synthetic causal
   LM), `--seed`. Q2 islands {L0,L34,L35}+lm_head kept W4.
5. **`test_phase1_r4_cpu.py`** — 16 checks, 41 planted faults, zero bare asserts,
   deterministic seeds, `-O`/`-W` invariant.

## Exact 3× R4 CPU test outputs

Environment: `$HOME/.venvs/aletheia-gpu/bin/python3` = CPython **3.12.16**,
torch **2.15.0+cu132**, numpy **2.5.5**, `CUDA_VISIBLE_DEVICES=""`, `modal` not installed.
All three runs exited **0** and produced **byte-identical** stdout+stderr
(verified with `diff`):

### Mode 1: `python3 -I -B test_phase1_r4_cpu.py` (EXIT=0)
```
PASS test_no_bare_asserts_ast
PASS test_identity_fp32_exact
PASS test_identity_fp16_bounded
PASS test_greedy_induction_forced
PASS test_rng_coupled_identity
PASS test_preflight_gate_faults
PASS test_head_shape_faults
PASS test_w4_pack_unpack_exact
PASS test_q2_unpack_exact
PASS test_w6u_hand_certificate
PASS test_w6u_vs_static_heterogeneous
PASS test_delta_lock_evaluator
PASS test_drafter_train_and_ste
PASS test_measure_tau
PASS test_app_py_compile_and_structure
PASS test_planted_fault_coverage
R4 VERDICT: PASS — 16/16 checks, 41 planted faults caught
```

### Mode 2: `python3 -I -O -B test_phase1_r4_cpu.py` (EXIT=0)
```
PASS test_no_bare_asserts_ast
PASS test_identity_fp32_exact
PASS test_identity_fp16_bounded
PASS test_greedy_induction_forced
PASS test_rng_coupled_identity
PASS test_preflight_gate_faults
PASS test_head_shape_faults
PASS test_w4_pack_unpack_exact
PASS test_q2_unpack_exact
PASS test_w6u_hand_certificate
PASS test_w6u_vs_static_heterogeneous
PASS test_delta_lock_evaluator
PASS test_drafter_train_and_ste
PASS test_measure_tau
PASS test_app_py_compile_and_structure
PASS test_planted_fault_coverage
R4 VERDICT: PASS — 16/16 checks, 41 planted faults caught
```

### Mode 3: `python3 -I -B -W error test_phase1_r4_cpu.py` (EXIT=0)
```
PASS test_no_bare_asserts_ast
PASS test_identity_fp32_exact
PASS test_identity_fp16_bounded
PASS test_greedy_induction_forced
PASS test_rng_coupled_identity
PASS test_preflight_gate_faults
PASS test_head_shape_faults
PASS test_w4_pack_unpack_exact
PASS test_q2_unpack_exact
PASS test_w6u_hand_certificate
PASS test_w6u_vs_static_heterogeneous
PASS test_delta_lock_evaluator
PASS test_drafter_train_and_ste
PASS test_measure_tau
PASS test_app_py_compile_and_structure
PASS test_planted_fault_coverage
R4 VERDICT: PASS — 16/16 checks, 41 planted faults caught
```

## Verification coverage highlights
- FP32 identity `||E0(sum c_r b_r) − sum c_r (E0 b_r)||_inf < 1e-5` over 64 random draws
  (V=97, h=16) + batched contract-first vs projection-first equality; FP16 relative
  rounding ≤ 5e-3 incl. FP16 Z-store deployment path.
- Greedy induction: 4,896 streams (natural / forced-accept / forced-reject × 1,632 cases,
  incl. EOS and n_new=1..64 boundaries), ≥8,192 decisions per arm, 0 mismatches,
  0 cache-invariant failures. RNG-coupled: 640 streams, 0 mismatches.
- 41 planted faults all caught cleanly (17 preflight injections incl. step1-loss bomb,
  future_diff≠0, query_diff==0/boundary, rank mismatch; 8 head shape/rank faults;
  6 W4/Q2 geometry+code faults; 3 w6u cost/prob faults; 2 Delta_lock faults;
  2 drafter faults; 3 scheduling faults: unverified accept, stale verify context,
  off-by-one RNG key).
- w6u: exact rational hand-replay of the marginal rule; 200 random profiles where the
  marginal rule == exhaustive global argmax (Delta_T_ver=0); 240 heterogeneous profiles
  where adaptive ≥ static K=4 AND K=5 on every profile, mean gain ≥ 8% bar.
- W4 pack/unpack roundtrip exact; FP16 bitcast unpack error == 0.0; Q2 unpack exact
  {−3,−1,+1,+3}; STE gradient flow + distillation loss decrease verified on CPU.
- App: `py_compile` clean for all 5 files; AST confirms `.remote()` only inside the
  local entrypoint; structure needles (H200/1200 s/$1.80/Volume/NVML/verdict-flush/
  zero-leak/CLI choices) all present.

## Honest limitations (scaffold status)
- The app's `w4_1l_tree` gate currently uses a placeholder FP16-manifold null
  (`tau_fq = tau_qq − 0.3`); the REAL 2×2 manifold-vs-FP16 co-training and the 500-step
  KD-QAT / 400-step drafter fits are the paid Stage-1 work this scaffold gates.
- E2E Triton `BK=128` kernel benchmarking and Marlin/BF16 baselines are Stage-1 runtime
  work; the scaffold enforces their pass bars in the verdict structure.
- Nothing was executed on Modal or on the local GPU; runtime behavior of the app on
  H200 is unverified by design (CPU-only authoring commission).
