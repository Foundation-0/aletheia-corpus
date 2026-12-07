# Track S215 Preregistration (`U-1` Compositional Multiply of `S210` + `S214`): Smooth Contrastive `L_margin` `ZO-BOLT` + `Fixed-QuZO` on `SiliQwen 2.0` (`LoopQuant` `L12-15` + `L16-26` & `lm_head` Readout)

- **Track:** `S215`
- **Experiment ID:** `EXP-Q107a`
- **Status:** `LOCKED_BEFORE_LIVE_GPU`
- **Workspace:** `$HOME/Projects/expedition/track-s215-zobolt-margin-loop/`
- **Methodology Laws:** Laws 1-5, `K-06` Single-Loader Guard, 1-Pass GPU, Anti-HARKing (strict `cal/eval` separation), R5 Matched Adversarial Nulls.

## 1. Scientific Motivation & Falsifiable Hypothesis (`S206 -> S210 -> S214 -> S215`)

1. **`S206`** exposed the Quantized-Loop Obstruction on `N=1,164` ARC (`BF16 K=2` `+2.06..+3.27 pp` vs `SiliQwen 2.0` `+0.17..+0.60 pp`).
2. **`S210`** proved **`LoopQuant` (`CLDC + joint k=1,2 GPTQ U1_G32 + LCTC`) on `L12..L15`** cuts layer functional MSE by `50-79%` and `H15` recurrent cosine drift by `-28.73%` (`p=0.00010`), pinpointing the downstream 4-bit `L16..L26 + w_emb` readout tail (`18.92 dB`) as the exact remaining accuracy cap.
3. **`S214`** proved **`ZO-BOLT + Fixed-QuZO` (`Q-RGE2`)** adapts `L16..L26` `LoRA-XS` in `4.573 GiB` peak VRAM (`0 B` backprop) with `1,364.2x` matched-batch FD variance reduction and `4.7x` `Q-RGE2` vs `Q-RGE1` bias reduction, beating 1-bit `acc_01` (`SNR=0.000`) and shuffled null on `L_ans` at `p=0.00010` — AND pinpointed WHY `acc_norm` barely moved (`+0.34 pp`): optimizing `L_ans` + two-sided linear `WT2` raised all choice probabilities together, leaving decision margin `L_margin` completely flat (`+0.0000`).

**Core Falsifiable Hypothesis (`Track S215` — `U-1` Compositional Unlock):**
- **H1 (Contrastive `L_margin` Unlock):** Replacing pure `L_ans` with shift-invariant smooth contrastive decision margin
  $$L_{\text{margin}}(i) = s_{i, g_i} - \tau \log \sum_{j \neq g_i} \exp(s_{i, j} / \tau), \qquad s_{i, j} = \frac{\text{ll}_{i, j}}{\text{chars}_{i, j}}, \quad \tau = 1.0$$
  paired with a gentle `L_ans` anchor (`lambda_ans = 0.02`, preventing common-mode drowning of `L_margin`), a one-sided `WT2_cal` hinge guard (`wt_hinge_tol = 0.004`, `wt_lambda = 2.0`), and a compact readout adapter on **`L16..L26` (`o_proj`, `down_proj`, `r=6`) + `lm_head` (`r=8`)** (`d = 856` params, `+0.000009 bpw`, `0 B` backprop) directly lifts held-out `eval` `L_margin` AND discrete `acc_norm` over `Base K=2`, pure `L_ans`, 1-bit `acc_01`, and shuffled-margin null without hurting `WT2 PPL`.
- **H2 (`U-1` Compositional Multiply):** Composing **`S210 LoopQuant (L12..L15)`** (`-28.7%` `H15` recurrent drift) WITH **`ZO-BOLT + Fixed-QuZO (L_margin)` on `L16..L26 + lm_head`** super-additively recovers `SiliQwen 2.0`'s `K=2` ARC gain (`>= +1.25 pp` vs `Base K=1`, `p < 0.01`) and strictly beats `ZO-BOLT (L_margin)` alone on Base `SiliQwen 2.0`.

## 2. Locked Experimental Design (6 Preregistered Arms + 2x2 Factorial Anchor)

- **Strict `cal/eval` Separation:** ALL `LoopQuant` calibration (`CLDC + GPTQ U1_G32 + LCTC`), unsupervised `(U, V)` basis extraction (zero labels), BOLT difficulty weights, ZO steps, and `cal_val` checkpoint selection (`t in {0, 7, 14, 21, 28}`) occur strictly on `cal` (`N_cal = 224`: `cal_fit = 168`, `cal_val = 56`, `WT2_cal = 32x128`). Held-out `eval` (`N_eval = 1,164`: `ARC-Easy 800` + `ARC-Challenge 300` + `S200 64`, plus `WT2_eval = 32x128`) is scored exactly once per arm.
- **Arms (`K=2` damped Euler on `L12..L15` at `eta = 0.375`, identical `T=28, K=6, B_cal=28` query budget, `0 B` backprop `torch.inference_mode()`):**
  1. `slqw_base_k1` & `slqw_base_k2` (+ `slqw_loopquant_k2` factorial unadapted anchor, plus immutable `S210` `BF16 K=1/K=2` reference anchor).
  2. `zo_1bit_acc01` (Arm 2): `ZO-BOLT + Fixed-QuZO` on Base `SiliQwen 2.0` driven strictly by 1-bit `acc_01` reward (`SNR ~ 0` anchor).
  3. `zo_bolt_lans` (Arm 3): `ZO-BOLT + Fixed-QuZO` on Base `SiliQwen 2.0` driven strictly by pure `L_ans` (`beta_margin = 0.0, beta_ans = 1.0`, `S214` flat-margin anchor).
  4. `zo_bolt_lmargin_base` (Arm 4): `ZO-BOLT + Fixed-QuZO` on Base `SiliQwen 2.0` driven by smooth contrastive `L_margin` + gentle `L_ans` anchor (`lambda_ans = 0.02`) + one-sided `WT2_cal` guard on `L16..L26 + lm_head`.
  5. `u1_loopquant_zobolt_lmargin` (Arm 5 — `U-1` Composed Steelman): `S210 LoopQuant (L12..L15)` composed with `ZO-BOLT + Fixed-QuZO (L_margin)` on `L16..L26 + lm_head`.
  6. `r5_shuffled_margin` (Arm 6 — R5 Matched Adversarial Null): Identical to Arm 5 (same `LoopQuant L12..L15`, same unsupervised `(U, V)` bases, same `ZO-BOLT + Fixed-QuZO` budget & seeds) EXCEPT MCQ option labels are deterministically deranged (`shuf_idx != gold_idx`) during `cal_fit` training & `cal_val` selection (`r5_require_nonzero_step = true` so the null is a genuine non-zero perturbed checkpoint).
- **Anti-HARKing Primary Arm Selection:** `primary_lmargin_arm` is locked strictly on `cal_val` (`sel_score = L_margin + lambda_ans * L_ans`, subject to `wt_cal_ppl <= wt_cap`) between Arm 4 (`zo_bolt_lmargin_base`) and Arm 5 (`u1_loopquant_zobolt_lmargin`) BEFORE evaluating held-out `eval`. Both Arm 4 and Arm 5 are reported transparently in full.

## 3. Kill Gates (`KG-1..KG-4`) & Decision Rule

- **`KG-1 (Smooth L_margin Unlocks Decision Margin & Accuracy):`** `primary_lmargin_arm` achieves held-out `eval` `L_margin` gain `> +0.020` over ALL FOUR comparators (`slqw_base_k2`, `zo_bolt_lans`, `zo_1bit_acc01`, `r5_shuffled_margin`, all four one-sided paired sign-flip perm `p < 0.01`, `10,000` perms) AND beats BOTH `zo_bolt_lans` AND `r5_shuffled_margin` on held-out `eval` `acc_norm` (`mean_delta > 0`, one-sided paired perm `p < 0.05`, `10,000` perms).
- **`KG-2 (SiliQwen 2.0 K=2 Loop Recovery Without WT2 Regression):`** `primary_lmargin_arm` achieves `acc_norm(primary_lmargin_arm) - acc_norm(slqw_base_k1) >= +1.25 pp` (one-sided paired perm `p < 0.01`, `10,000` perms) AND `wt2_ppl(primary_lmargin_arm) - wt2_ppl(slqw_base_k2) <= +0.50`.
- **`KG-3 (U-1 Compositional Synergy Diagnosis):`** `u1_loopquant_zobolt_lmargin` (Arm 5) strictly beats `zo_bolt_lmargin_base` (Arm 4) on held-out `eval` `L_margin` (`mean_delta > 0`, `p < 0.05`) AND `acc_norm` (`mean_delta > 0`, `p < 0.05`, `10,000` paired perms). Exact 2x2 factorial compositional synergy `(Arm5 - BaseK2) - ((LoopQuantK2 - BaseK2) + (Arm4 - BaseK2))` is also logged and reported.
- **`KG-4 (0-Backprop VRAM / NVML / Clean Teardown):`** `backprop_bytes == 0`, `peak_vram_gib < 7.0`, complete post-`__exit__` live NVML telemetry (`nvml_samples >= 10`, `nvml_hz >= 50.0`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`, uncontrollable-variables disclaimer), `cuda_alloc_after_bytes == 0`, and clean AST/text hygiene (`0` duplicate defs, bare asserts, backprop calls, home leaks, or CRLF).
- **Verdict:**
  - `PROMOTE_TO_STAGE2`: `KG-1 and KG-2 and KG-3 and KG-4` (`overall_pass = true`).
  - `PARTIAL_UNLOCK`: `KG-4` and not all four pass, while (`KG-1` OR `KG-2` OR (`primary_lmargin_arm` beats `slqw_base_k2`, `zo_bolt_lans`, `zo_1bit_acc01`, and `r5_shuffled_margin` on held-out `eval` `L_margin` at `p < 0.01` with `wt2_ppl_delta <= +0.50` and pooled SNR `>= 5.0x` `zo_1bit_acc01`)) (`overall_pass = false`).
  - `FALSIFIED`: Otherwise (`overall_pass = false`).

## 4. Hardware, 1-Pass GPU & Verification Scope

- Single guarded GPU run via `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900` using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).
- **Two-Stage Single-Loader Memory Hygiene (`< 7.0 GiB`):** Phase 0 loads ONLY BF16 `w_emb` + `L0..L15` (`~1.8 GiB`) to capture exact `cal` trajectories & `L12..L15` reference weights on CPU, then frees GPU memory (`0 B`) before loading `SiliQwen 2.0` (`~3.1 GiB`) once for `LoopQuant` calibration, `ZO-BOLT` training, and shared-prefix `eval`.
- **Verification Scope (`gate_verification_scope`):** `--check` deterministically re-derives `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` from `PREREGISTRATION.md` + `paired_outcomes.json` in pure stdlib (`3x -I` bit-identical SHA-256) and audits AST/text hygiene; live GPU forward scores, `LoopQuant` calibration, zero-backprop trajectories, VRAM, and NVML telemetry are immutable live-GPU measurements recorded at run time.

## 5. Machine-Readable Locked Configuration

```json
{
  "arms": {
    "adapted": [
      "zo_1bit_acc01",
      "zo_bolt_lans",
      "zo_bolt_lmargin_base",
      "u1_loopquant_zobolt_lmargin",
      "r5_shuffled_margin"
    ],
    "all_eval": [
      "slqw_base_k1",
      "slqw_base_k2",
      "slqw_loopquant_k2",
      "zo_1bit_acc01",
      "zo_bolt_lans",
      "zo_bolt_lmargin_base",
      "u1_loopquant_zobolt_lmargin",
      "r5_shuffled_margin"
    ],
    "lmargin_candidates": [
      "zo_bolt_lmargin_base",
      "u1_loopquant_zobolt_lmargin"
    ],
    "reference": [
      "slqw_base_k1",
      "slqw_base_k2",
      "slqw_loopquant_k2"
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
  "experiment": "EXP-Q107a",
  "immutable_anchors": {
    "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
    "explicit_bos_token_id": 151643,
    "nvml_min_hz": 50.0,
    "nvml_min_samples": 10,
    "require_cache_free_looping": true,
    "require_slqw_exact_dequant": true,
    "require_zero_backprop": true,
    "s210_bf16_k1_acc_norm": 0.6357388316151202,
    "s210_bf16_k1_l_ans": -2.8122723199312714,
    "s210_bf16_k1_l_choice_margin": -1.1956,
    "s210_bf16_k1_wt2_ppl": 23.657360718966434,
    "s210_bf16_k2_acc_norm": 0.6563573883161512,
    "s210_bf16_k2_l_ans": -2.7649311359106528,
    "s210_bf16_k2_l_choice_margin": -1.1724,
    "s210_bf16_k2_wt2_ppl": 24.013693634473555,
    "s210_verdict_sha256": "7472b74e571a3819717864375c4255ab153b531f5ef00a87ecd242238d0aa8d7",
    "s214_verdict_sha256": "974ee27b379c28c5acb8c2e3a1e248ea6f213a6d9449188d275e97f4a8ec2076",
    "slqw_base_bpw": 4.7304,
    "slqw_rot_mode": 1
  },
  "kill_gates": {
    "KG-1": {
      "min_eval_items": 1164,
      "min_lmargin_gain": 0.02,
      "min_snr_ratio_vs_1bit": 5.0,
      "n_perm": 10000,
      "p_acc_threshold": 0.05,
      "p_margin_threshold": 0.01,
      "perm_seed_base": 215900
    },
    "KG-2": {
      "max_wt2_ppl_delta_vs_base_k2": 0.5,
      "min_acc_norm_gain_vs_base_k1_pp": 1.25,
      "n_perm": 10000,
      "p_vs_k1_threshold": 0.01,
      "perm_seed_base": 215930
    },
    "KG-3": {
      "n_perm": 10000,
      "p_synergy_threshold": 0.05,
      "perm_seed_base": 215960
    },
    "KG-4": {
      "max_vram_gib": 7.0,
      "require_nvml_telemetry": true,
      "require_zero_post_teardown_alloc": true
    }
  },
  "loop_config": {
    "eta_bf16_cal": 0.5,
    "eta_k2": 0.375,
    "k_passes": 2,
    "middle_band": [
      12,
      13,
      14,
      15
    ]
  },
  "loopquant_config": {
    "cal_val_mod": 4,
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
    "max_overhead_bpw": 0.01
  },
  "lora_config": {
    "alpha_rel": 0.15,
    "basis_delta_weight": 2.0,
    "basis_max_down_tokens": 512,
    "basis_opt_center_weight": 1.0,
    "basis_seed": 215011,
    "layers": [
      16,
      17,
      18,
      19,
      20,
      21,
      22,
      23,
      24,
      25,
      26
    ],
    "lm_head_alpha": 0.12,
    "lm_head_rank": 8,
    "projections": [
      "o_proj",
      "down_proj"
    ],
    "rank": 6,
    "trainable_params": 856
  },
  "model": "Qwen/Qwen2.5-1.5B-Instruct",
  "model_snapshot": "989aa7980e4cf806f80c7fef2b1adb7bc71aa306",
  "safetensors_bytes": 3087467144,
  "safetensors_header_sha256": "eac4d0168b061b8290204e7b5fffebb8a9fc122137656d41bb60d24b95706948",
  "schema": "aletheia.prereg.w26.s215_zobolt_margin_loop.v1",
  "siliqwen2_slqw_bytes": 912714688,
  "siliqwen2_slqw_filename": "siliqwen_2.0_u1_mxfp8.slqw",
  "siliqwen2_slqw_sha256": "b3746ebdf3a2bc6849373938b5a1e354e10d192b60a210deb95838d3ef3a0564",
  "title": "Track S215 (EXP-Q107a): U-1 Compositional Multiply of S210 LoopQuant (L12-15) + ZO-BOLT Fixed-QuZO Contrastive L_margin (L16-26 + lm_head) on SiliQwen 2.0",
  "track": "S215",
  "zo_config": {
    "alpha_grow": 1.15,
    "alpha_init": 0.35,
    "alpha_max": 1.5,
    "alpha_min": 0.02,
    "alpha_shrink": 0.65,
    "batch_items": 28,
    "beta_mom": 0.7,
    "beta_precond": 0.85,
    "bolt_gamma": 0.5,
    "bolt_w_max": 2.0,
    "bolt_w_min": 0.5,
    "cal_val_every": 7,
    "cal_val_mod": 4,
    "cal_val_wt_cap_delta": 0.35,
    "ddc_clip": 10.0,
    "diag_k_dirs": 18,
    "fd_mu": 0.02,
    "k_pairs": 6,
    "l2_weight": 0.005,
    "lambda_ans": 0.02,
    "margin_tau": 1.0,
    "max_theta_norm": 6.0,
    "n_steps": 28,
    "precond_max": 4.0,
    "precond_min": 0.25,
    "quzo_bits": 4,
    "quzo_seed_offset": 1000003,
    "r5_require_nonzero_step": true,
    "seed_base": 215100,
    "shuffle_label_seed": 215777,
    "wt_batch_seqs": 2,
    "wt_hinge_tol": 0.004,
    "wt_lambda": 2.0
  }
}
```
