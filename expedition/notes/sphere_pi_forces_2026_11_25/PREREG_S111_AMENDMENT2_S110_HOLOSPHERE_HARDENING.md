# Preregistration Amendment 2 (`PREREG-S111-AMENDMENT2-S110-HOLOSPHERE-HARDENING`: `S110`-Informed Backbone Factor, Zero-Dead-Param Shell-3, Deterministic `sm_86` SDP, & Full `H11a–H11c` Harness)

- **Protocol ID:** `PREREG-S111-AMENDMENT2-S110-HOLOSPHERE-HARDENING`
- **Status:** `LOCKED_PREREGISTRATION_AMENDMENT_2` *(2026-11-25; immutable parent locks strictly untouched: `PREREG-S111` SHA `6174c5fbcf0e800a40822b1406931eaefaa335b976ea26bb0362d7af70f65747`, `PREREG-S111-AMENDMENT1` SHA `dc99c62f1ca55fd5f574bc3c22c07e7060e457a81e4bfa161b5e2189decc9397`)*
- **Empirical Anchors:**
  1. **`Track S110` (`42/42` Live RTX 3080 Runs, `track-s110-geosphere-net-gpu/REPORT_S110_GPU_EVAL.md`):** `H10a_Shell1_Cayley2x2` (`2.3033 ± 0.0266 BPB`) ranked `#1/14` (`-3.94%`, `z = +3.82`, `p_Holm = 0.000262` vs `Baseline_Loop`; beats all `4/4` `N0` baselines) while holding exact post-training Beltrami `[C, K] = 0` (`m0..m4` drift `<= 1.2e-7`), whereas `H10b_Geosphere_Full` (`2.6976 BPB`) was **`FALSIFIED`** (`0/4` LOSO positive; `DarcyEMA`, `BinghamProx`, and rank-quota `ACT` degraded primary BPB).
  2. **`Track S114` (`Project HoloSphere`) Surgical Boundary (`holosphere/research/S110_S111_SURGICAL_INTEGRATION.md` §3.1):** Shell-2 (`G_psi`) and Shell-3 (`NarrowPlateBank` + Composed Triple Gate + Shell-3 Merkle ledger) wrap frozen SHA-256-pinned Cores via `core_weights_sha256()` without mutating Core internals.
  3. **CPU Pre-Flight & Code Audit (`#3094`):** Identified 5 pre-GPU blockers (`B1–B5`) that MUST be closed before executing `EXP-Q12a..c` on RTX 3080.

All 6 mandatory pre-GPU overrides below govern `EXP-Q12a..c` (`H11a`, `H11b`, `H11c`):

---

## 1. Explicit Exclusion of Falsified `H10b_Geosphere_Full` Operators (Anti-Kitchen-Sink Law 5)
- **Mandatory Override:** `DarcyEMA`, `BinghamProx`, and rank-quota `ACT` are **banned from default Shell-1 Core backbones** in `Track S111`. Backbone validation (`validate_backbone()`) MUST fail closed on `"geosphere_full"`, `"darcy_ema"`, `"bingham_prox"`, and `"act_rank_quota"`.

## 2. Paired Param-Matched (`15.0M ± 0.5%`) & `CS-08` FLOP/Wall-Clock Logged Backbone Factor
All three Shell-1 Core backbones share identical Shell-3 (`2,999,040` P, `d_plate = 128`, `130` slots) and Shell-2 (`987,632` P, non-generative `G_psi`, `0` `lm_head`) plus exact `CS-08` analytical forward/backward FLOPs/token AND end-to-end wall-clock ms reporting:

| Arm | Backbone ID | Shell-1 Core Architecture (`6` Layers, `d=384, H=6`) | `d_ff` | `P_core` | `P_total` (`Δ vs 15M`) | Role |
| :--- | :--- | :--- | ---: | ---: | ---: | :--- |
| **`Arm S111-A`** | `swiglu` | Plain SwiGLU Transformer | `1008` | `11,002,752` | `14,989,424` (`-0.0705%`) | Original `PREREG-S111` baseline |
| **`Arm S111-B`** | `cayley2x2` | SwiGLU + `S110 #1` `CayleyBlock2x2SO` (`rank=16`, `+9,408` P/layer, `[C,K]=0`) | `1000` | `11,003,904` | `14,990,576` (`-0.0628%`) | Primary `S110`-informed surgical backbone |
| **`Arm S111-C`** | `holosphere` | `SU(2)` Holonomy QKV transport (`384 -> 288`, `+110,592` P/layer) + `CayleyBlock2x2SO` epilogue (`+9,408` P/layer) via `WeftAuditShell` contract (`core_weights_sha256()`) | `904` | `11,003,904` | `14,990,576` (`-0.0628%`) | Phase-2B `HoloSphere` convergence backbone |

- Matched `15M ± 0.5%` Controls (every arm wired live with exact parameter parity):
  - `Monolithic-FT-15M` & `Frozen-InContext-15M`: `15,008,448` P (`+0.0563%`).
  - `Online-SGD-LoRA-15M`: `6`-layer `q/v/o` rank-8 LoRA adapters across all 6 blocks (`15,008,448` P, `+0.0563%`).
  - `TTT-Linear-15M`: `6`-layer inner-loop linear fast-weight test-time update (`15,029,952` P, `+0.1997%`).

## 3. Zero Dead Shell-3 Parameters (`B2` Closure)
- **Defect Closed:** Previous `NarrowPlateBank` indexed only `[-1]` (`down_bridges[-1]`, `up_bridges[-1]`, `plate_norms[-1]`) and ignored `router_gate`, leaving `504,448` Shell-3 parameters (`16.8%`) permanently dead (`grad is None`).
- **Mandatory Override:** Wire all `6` layer bridges (`down_bridges[0..5]`, `up_bridges[0..5]`, `plate_norms[0..5]`) AND `router_gate` (`384 -> 32`, gating the `32` 4-channel `float4` groups of `d_plate = 128` per layer) into `NarrowPlateBank.apply_multilayer_plate(h_core, states, slot_idx)`. Initialize `pool_a` small non-zero (`std = 0.01`) and `pool_b` zero (exact zero initial delta, non-zero step-1 gradient on `pool_b[slot_idx]` and step-2 gradient on `pool_a[slot_idx]`). Pre-flight `gate_9` MUST assert `0` dead bridge/router parameters and non-zero gradients across all active Shell-3 tensors while Shell-1 Core and Shell-2 `G_psi` receive identically `0` gradients.

## 4. Deterministic `sm_86` SDPA Policy (`B3` Closure)
- **Defect Closed:** Simultaneously enabling `torch.backends.cuda.enable_flash_sdp(True)` and `torch.use_deterministic_algorithms(True, warn_only=False)` triggers non-deterministic backward failures on `sm_86` once backprop traverses Transformer attention layers.
- **Mandatory Override:** In deterministic Zone-B runs (`deterministic_sdp = True`, default), explicitly set `CUBLAS_WORKSPACE_CONFIG=:4096:8`, `enable_flash_sdp(False)`, `enable_mem_efficient_sdp(True)`, and `enable_math_sdp(True)` under `use_deterministic_algorithms(True, warn_only=False)`. Any optional FlashAttention throughput benchmark MUST explicitly pass `--sdp-mode flash_throughput` (stamping `sdp_backend_policy = "flash_throughput"` into the run receipt) and never conflate with deterministic Zone-B receipts.

## 5. Honest Full-Cost Feasibility Pre-Gate & Non-Tautological `d_int_95` (`B4` Closure)
- **Defects Closed:** Previous microbench omitted `Gate 3` (`A_gate` holdout evaluation), cumulative ledger updates, Merkle leaf restoration, KV invalidation, and multi-layer compiled `Online-SGD-LoRA`; and `teacher_d_int_95 <= 16` ran SVD on only `10` vectors (`rank <= 10 <= 16` tautology).
- **Mandatory Override:**
  1. `run_feasibility_microbench()` MUST time the full commit path: `G_psi` forward + FP32 nullspace projection + cumulative ledger (`cum_dw + dW`, composed `||sum dW||_F` & `C_row(sum dW)`) + `Gate 3` (`8`-probe `A_gate` forward pass) + slot commit + Shell-3 Merkle receipt; AND full rollback path: slot/ledger tensor restore + Merkle leaf restoration + KV-cache epoch invalidation + trace quarantine.
  2. `Online-SGD-LoRA` baseline MUST run multi-layer `6`-block LoRA backprop (with `torch.compile` enabled on CUDA when available, recording exact compile status in the receipt).
  3. Teacher intrinsic dimension `d_int_95` MUST be computed over **`N >= 64` (`>> K_dict = 16`)** real gradient-adapted task trajectories (`require_ok(n_teacher >= 64)`), so `d_int_95 <= 16` is genuinely falsifiable.

## 6. Complete Offline `T1..T10` Suite, Live `H11a/H11b/H11c` Runners, Rollback Error Safety, & R4 Determinism (`B1` & `B5` Closure)
- Implement deterministic byte-level (`vocab = 512`) offline task generators & exact verifiers for all `10` disjoint micro-harness schemas (`T1..T4` meta-train, `T5..T10` strictly unseen eval) bound to the `4` pairwise-disjoint SHA-256-sealed splits (`P_proj`, `A_gate >= 2,048`, `A_audit`, `meta_train`), plus a strictly frozen `0`-learnable-param raw-schema encoder (`FrozenRawSchemaEncoder`).
- Implement live PyTorch runners `--mode h11a`, `--mode h11b`, and `--mode h11c_live` (plus pure-stdlib `--mode h11c_stress`) supporting `--backbone {swiglu, cayley2x2, holosphere}` and fast CPU tiny-smoke verification (`--smoke`).
- Wrap `WeftGeosphereRuntime.apply_patch_through_triple_gate(..., project_nullspace=False)` orthogonality check in fail-closed `try/except S111Error -> reject()` so `NULLSPACE_BASIS_NOT_ORTHONORMAL` executes complete atomic rollback.
- Verify on-disk SHA-256 hashes of all 3 locked `PREREG_S111*.md` documents in `s111_cpu_preflight.py`, and exclude volatile `perf_counter_ns` wall-clock timings from `--with-torch` `report_sha256` so BOTH pure-stdlib and `--with-torch` modes are bit-identical across all 3 isolated `-I` runs.
