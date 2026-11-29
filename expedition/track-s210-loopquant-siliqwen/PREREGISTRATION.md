# Track S210 Preregistration (`EXP-Q105a`): Curing the Quantized-Loop Obstruction (`LoopQuant` + `xllm-loop`)

- **Track:** `S210`
- **Experiment ID:** `EXP-Q105a`
- **Status:** `LOCKED_BEFORE_LIVE_GPU`
- **Workspace:** `$HOME/Projects/expedition/track-s210-loopquant-siliqwen/`
- **Methodology Laws:** Laws 1-5, `K-06` Single-Loader Guard, 1-Pass GPU, Anti-HARKing (strict `cal/eval` separation), R5 Matched Adversarial Nulls.

## 1. Scientific Hypothesis & Context

Track S206 exposed a sharp **Quantized-Loop Obstruction** on held-out `N_eval = 1,164` (`ARC-Easy` `800` + `ARC-Challenge` `300` + `S200 MCQ` `64`):
- BF16 `Qwen/Qwen2.5-1.5B-Instruct` under `K=2` damped Euler on middle band `L12..L15` (`eta = 0.375`) improved `acc_norm` from `63.40% -> 66.67%` (`+3.27 pp`, `p = 0.00040`).
- Quantized `SiliQwen 2.0` (`siliqwen_2.0_u1_mxfp8.slqw`, `4.7304 bpw`, `U1_G32` 4-bit `Had.16.3` group-32 on `L01..L26`) achieved `64.18%` at `K=1` yet collapsed to `+0.17 pp` at `K=2` (`64.18% -> 64.35%`, `p = 0.44911`).
- Track S207 showed post-hoc `L27` `G*C^{-1}` editing recovered only `3.1%` of the `K=2` accuracy gap, pointing directly to loop-unaware quantization inside the recurrent block `L12..L15` and coherent error amplification across `k=1 -> k=2`.

**Wave-25 Steelman (`EXP-Q105a`):**
1. **`LoopQuant` (`arXiv:2610.16368`):** Re-quantize `L12..L15` (all 28 linears) into exact `U1_G32` 4-bit signed integer (`[-8, 7]`) + FP16 group-32 scale + `Had.16.3` format using `CLDC` (shared cross-loop diagonal canonicalizer calibrated on joint `k=1,2` `cal` activation RMS), joint `k=1,2` multi-step activation-Hessian GPTQ with MSE-optimal group-32 scale clipping, and lightweight static per-`(layer, step)` `LCTC` channelwise gain/bias + reduced-rank ridge residual transport (`< 0.01 bpw` total calibration table overhead), selected strictly on an in-`cal` validation split (`cal_fit` 75% / `cal_val` 25%, with `worse_mask` fallback).
2. **`xllm-loop` (`arXiv:2610.06833` `orthoinj`):** At `K=2` pass 2, extract the rank-32 signal-whitened `k=1` quantization-error orthonormal subspace `Q_l` (`||Q_l^T Q_l - I||_F < 1e-10`) strictly on `cal`, and apply strictly non-expansive Gram-Schmidt orthogonal damping against both `Q_l` and the normalized prelude state `u = h^(0) / (||h^(0)||_2 + eps)` with `cal`-tuned `(alpha_err, alpha_pre, eta_1, eta_2)`.
3. **`LoopQuant + xllm-loop` Combined:** Full steelman applying `xllm-loop` `orthoinj` on top of `LoopQuant`-calibrated `L12..L15` (with `Q_l` recomputed on `LoopQuant`'s own `cal` `k=1` residual error).
4. **Matched Adversarial Nulls (R5):**
   - `null_shuffled_hessian`: Exact same `U1_G32` bitwidth, rank, ridge, `eta`, and parameter count as `LoopQuant`, using channel-permuted `CLDC` scales, symmetrically channel-permuted loop Hessian `P H_loop P^T`, and token-shuffled `LCTC` targets.
   - `null_random_ortho`: Exact same `(r_err, alpha_err, alpha_pre, eta_1, eta_2)` as `xllm-loop`, replacing `Q_l` with seeded Haar-random orthonormal `Q_l^rand` and `u` with a seeded random unit vector `u_rand`.
   - `null_combined`: `null_shuffled_hessian` + Haar-random `Q_l^rand` and `u_rand` matching `LoopQuant + xllm-loop` parameter-for-parameter and FLOP-for-FLOP.

## 2. Strict Anti-Peeking & Hardware Contract

- **Zero Eval Peeking:** Every scale, Hessian, `CLDC` diagonal, `LCTC` table, error subspace `Q_l`, `(alpha_err, alpha_pre, eta_1, eta_2)`, and `cal_selected_treatment` is fitted/chosen strictly on `cal` (`N_cal = 224` MCQ + `32` WT2 validation sequences). Held-out `eval` (`N_eval = 1,164` MCQ + `32` WT2 test sequences) is evaluated exactly once per arm.
- **1-Pass GPU & `K-06`:** Single guarded run under `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.
- **VRAM & Energy:** Never hold BF16 and SiliQwen 2.0 full models on GPU simultaneously (`peak_vram_gib < 7.5 GiB` on 8 GiB RTX 3080). Record live post-`__exit__` NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, uncontrollable-variables disclaimer, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`). Enforce `torch.cuda.memory_allocated() == 0` and `nvidia-smi < 50 MiB` at teardown.
- **Verification Scope (`gate_verification_scope`):** `--check` deterministically re-derives `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` from `PREREGISTRATION.md` + `paired_outcomes.json` using pure stdlib (`3x -I` bit-identical SHA-256) and verifies AST/text hygiene; live GPU execution, NVML telemetry, and VRAM teardown are audited at run time and recorded immutably in `STAGE1_VERDICT.json`.

## 3. Kill Gates (`KG-1..KG-4`) & Decision Rule

Primary gated evaluation runs on `cal_selected_treatment` (chosen strictly on `cal` among `{slqw_loopquant, slqw_xllm_loop, slqw_loopquant_xllm}`), paired against its exact matched R5 null (`null_shuffled_hessian`, `null_random_ortho`, `null_combined`). Full per-arm tables (unadjusted `p` and Bonferroni `3x` `p_adj`) are reported for all three treatments.

- **`KG-1 (K=2 Loop Recovery):`** `acc_norm(T_k2) - acc_norm(T_k1) >= +0.0150` (`+1.50 pp`) with one-sided paired permutation `p < 0.01` (`10,000` perms), AND `acc_norm(T_k2) > acc_norm(slqw_base_k2)` (`p < 0.01`), AND `acc_norm(T_k2) > acc_norm(Null(T)_k2)` (`p < 0.01`).
- **`KG-2 (No K=1 or WT2 Regression):`** `acc_norm(T_k1) - acc_norm(slqw_base_k1) >= -0.0050` (`<= 0.50 pp` drop), AND `wt2_ppl(T_k1) - wt2_ppl(slqw_base_k1) <= +0.50`, AND `wt2_ppl(T_k2) - wt2_ppl(slqw_base_k2) <= +0.50`.
- **`KG-3 (Smooth L_ans & Quantization-Drift Reduction):`** Held-out `eval` looped-block exit cosine drift `drift(arm) = mean(1 - cos(h_15^(2)(arm), h_15^(2)(bf16_k2)))` (FP64) shrinks by `>= 25%` vs `slqw_base_k2`, AND smooth `L_ans` improves monotonically (`L_ans(T_k2) > L_ans(T_k1)`, one-sided paired permutation `p < 0.01`, `10,000` perms).
- **`KG-4 (VRAM / Energy / Clean Teardown):`** `peak_vram_gib < 7.5`, complete live NVML telemetry (`>= 10` samples, `>= 50 Hz`, disclaimer + `UNCONTROLLED_LAPTOP_NOT_CLAIMED`), `cuda_alloc_after_bytes == 0`, clean AST/text hygiene (`0` duplicates, bare asserts, leaks, or CRLF).
- **Verdict:**
  - `PROMOTE_TO_STAGE2`: `KG-1 and KG-2 and KG-3 and KG-4` (`overall_pass = true`).
  - `PARTIAL_UNLOCK`: `KG-4 and KG-2` and not all four pass, while (`KG-1` OR `KG-3` OR `drift_reduction_frac >= 0.25` OR any treatment beats both `slqw_base_k2` and its matched null on `eval` `acc_norm` at Bonferroni `p_adj < 0.05`) (`overall_pass = false`).
  - `FALSIFIED`: Otherwise (`overall_pass = false`).

## 4. Machine-Readable Locked Configuration

```json
{
  "arms": {
    "bf16": [
      "bf16_k1",
      "bf16_k2"
    ],
    "siliqwen2": [
      "slqw_base_k1",
      "slqw_base_k2",
      "slqw_loopquant_k1",
      "slqw_loopquant_k2",
      "slqw_xllm_loop_k2",
      "slqw_loopquant_xllm_k2",
      "null_shuffled_hessian_k1",
      "null_shuffled_hessian_k2",
      "null_random_ortho_k2",
      "null_combined_k2"
    ],
    "treatment_null_map": {
      "slqw_loopquant": {
        "k1_arm": "slqw_loopquant_k1",
        "k2_arm": "slqw_loopquant_k2",
        "null_k1_arm": "null_shuffled_hessian_k1",
        "null_k2_arm": "null_shuffled_hessian_k2"
      },
      "slqw_loopquant_xllm": {
        "k1_arm": "slqw_loopquant_k1",
        "k2_arm": "slqw_loopquant_xllm_k2",
        "null_k1_arm": "null_shuffled_hessian_k1",
        "null_k2_arm": "null_combined_k2"
      },
      "slqw_xllm_loop": {
        "k1_arm": "slqw_base_k1",
        "k2_arm": "slqw_xllm_loop_k2",
        "null_k1_arm": "slqw_base_k1",
        "null_k2_arm": "null_random_ortho_k2"
      }
    },
    "treatments": [
      "slqw_loopquant",
      "slqw_xllm_loop",
      "slqw_loopquant_xllm"
    ]
  },
  "benchmarks": {
    "arc_challenge": {
      "cal_items": 64,
      "cal_seed": 206003,
      "dataset": "allenai/ai2_arc",
      "dataset_revision": "210d026faf9955653af8916fad021475a3f00453",
      "eval_items": 300,
      "eval_seed": 206004,
      "test_parquet_bytes": 203808,
      "test_parquet_sha256": "62f03257e737aed263f55c6abf87c7bb0028a44a6bdd2a26eb1279eb42c1d1e9",
      "val_parquet_bytes": 55743,
      "val_parquet_sha256": "395a5c88d1580d69855fbaee9450270578df1ad5af6259771cd0a42c20e99f05"
    },
    "arc_easy": {
      "cal_items": 128,
      "cal_seed": 206001,
      "dataset": "allenai/ai2_arc",
      "dataset_revision": "210d026faf9955653af8916fad021475a3f00453",
      "eval_items": 800,
      "eval_seed": 206002,
      "test_parquet_bytes": 346257,
      "test_parquet_sha256": "4160597d618ae851c7eb04e281574f3f654776216ac6b6641588d64527b47177",
      "val_parquet_bytes": 86080,
      "val_parquet_sha256": "ed890ff1e4cef7a7140d3a30dcea3ed2c9d467c6458f447ad9ef0176d8dcbb74"
    },
    "s200_mcq": {
      "benchmark_seed": 200001,
      "cal_items": 32,
      "eval_items": 64,
      "format_conditions": [
        "canon"
      ],
      "null_shuffle_seed": 200003,
      "split_seed": 200002,
      "total_items": 96
    },
    "wikitext2": {
      "cal_seed": 207101,
      "cal_seqs": 32,
      "dataset": "Salesforce/wikitext",
      "dataset_revision": "b08601e04326c79dfdd32d625aee71d232d685c3",
      "eval_seed": 207102,
      "eval_seqs": 32,
      "seq_len": 128,
      "test_parquet_bytes": 732610,
      "test_parquet_sha256": "5f1bea067869d04849c0f975a2b29c4ff47d867f484f5010ea5e861eab246d91",
      "val_parquet_bytes": 657209,
      "val_parquet_sha256": "204929b7ff9d6184953f867dedb860e40aa69c078fc1e54b3baaa8fb28511c4c"
    }
  },
  "calibration": {
    "cal_val_mod": 4,
    "eta_grid": [
      0.25,
      0.375,
      0.5,
      0.625
    ],
    "k_passes": 2,
    "loopquant": {
      "cldc_clamp_max": 4.0,
      "cldc_clamp_min": 0.25,
      "cldc_gamma_grid": [
        0.0,
        0.25,
        0.5
      ],
      "gptq_block_size": 128,
      "gptq_clip_grid": [
        0.8,
        0.85,
        0.9,
        0.95,
        1.0
      ],
      "gptq_damp_frac": 0.01,
      "gptq_group_size": 32,
      "gptq_step2_weight": 1.0,
      "lctc_gain_max": 1.35,
      "lctc_gain_min": 0.75,
      "lctc_rank_grid": [
        0,
        8,
        16
      ],
      "lctc_ridge_grid": [
        0.1,
        1.0,
        10.0,
        100.0
      ],
      "lctc_target_modes": [
        "local_bf16",
        "traj_bf16"
      ],
      "max_overhead_bpw": 0.01,
      "null_hessian_seed": 210101,
      "null_lctc_seed": 210102
    },
    "middle_band": [
      12,
      13,
      14,
      15
    ],
    "selection_split": "cal",
    "wt_cal_max_ppl_delta": 0.5,
    "xllm_loop": {
      "alpha_err_grid": [
        0.5,
        1.0
      ],
      "alpha_pre_grid": [
        0.0,
        0.25,
        0.5
      ],
      "eta_pair_grid": [
        [
          0.375,
          0.375
        ],
        [
          0.375,
          0.5
        ],
        [
          0.5,
          0.5
        ]
      ],
      "null_ortho_seed": 210201,
      "null_combined_ortho_seed": 210202,
      "signal_ridge_frac": 0.1,
      "subspace_rank": 32
    }
  },
  "experiment": "EXP-Q105a",
  "immutable_anchors": {
    "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
    "explicit_bos_token_id": 151643,
    "nvml_min_hz": 50.0,
    "nvml_min_samples": 10,
    "require_cache_free_looping": true,
    "require_slqw_exact_dequant": true,
    "require_zero_backprop": true,
    "slqw_base_bpw": 4.7304,
    "slqw_rot_mode": 1
  },
  "kill_gates": {
    "KG-1": {
      "min_acc_norm_gain_pp": 1.5,
      "min_eval_items": 1164,
      "n_perm": 10000,
      "p_threshold": 0.01,
      "perm_seed_base": 210900
    },
    "KG-2": {
      "max_k1_acc_norm_drop_pp": 0.5,
      "max_wt2_ppl_delta": 0.5
    },
    "KG-3": {
      "min_cosine_drift_reduction_frac": 0.25,
      "n_perm": 10000,
      "p_threshold": 0.01,
      "perm_seed_base": 210950
    },
    "KG-4": {
      "max_vram_gib": 7.5,
      "require_nvml_telemetry": true,
      "require_zero_post_teardown_alloc": true
    }
  },
  "model": "Qwen/Qwen2.5-1.5B-Instruct",
  "model_snapshot": "989aa7980e4cf806f80c7fef2b1adb7bc71aa306",
  "safetensors_bytes": 3087467144,
  "safetensors_header_sha256": "eac4d0168b061b8290204e7b5fffebb8a9fc122137656d41bb60d24b95706948",
  "schema": "aletheia.prereg.w25.s210_loopquant_siliqwen.v1",
  "siliqwen2_slqw_bytes": 912714688,
  "siliqwen2_slqw_filename": "siliqwen_2.0_u1_mxfp8.slqw",
  "siliqwen2_slqw_sha256": "b3746ebdf3a2bc6849373938b5a1e354e10d192b60a210deb95838d3ef3a0564",
  "title": "Track S210 (EXP-Q105a): LoopQuant + xllm-loop Curing the S206 Quantized-Loop Obstruction on SiliQwen 2.0",
  "track": "S210"
}
```
