# Track S217 Preregistration (Confirmatory Multi-Seed Replication & Mechanism Ablation of `S215` Post-Hoc Breakthrough): Zero-Backprop `ZO-BOLT (L_ans)` on `L16-26 + lm_head` Curing `SiliQwen 2.0`'s Quantized-Loop Wall

- **Track:** `S217`
- **Experiment ID:** `EXP-Q107b`
- **Status:** `LOCKED_BEFORE_LIVE_GPU`
- **Workspace:** `$HOME/Projects/expedition/track-s217-zobolt-lmhead-confirm/`
- **Methodology Laws:** Laws 1-5, `K-06` Single-Loader Guard, 1-Pass GPU, Anti-HARKing (strict `cal/eval` separation; fresh confirmatory replication of a post-hoc `S215` finding), R5 Matched-Parameterization Adversarial Nulls.

## 1. Scientific Motivation & Falsifiable Confirmatory Hypothesis

1. In **`Track S215`** (`$HOME/Projects/expedition/track-s215-zobolt-margin-loop/`, `EXP-Q107a`), our preregistered smooth contrastive `L_margin` hypothesis was honestly `FALSIFIED` (`SNR=0.61-0.64`), yet the matched **`ZO-BOLT (L_ans)`** arm equipped with **`L16..L26 (o_proj, down_proj, r=6) + lm_head (r=8)`** (`d=856` params, `+0.000009 bpw`, `0 B` backprop, `5.512 GiB` peak VRAM) unexpectedly jumped `SiliQwen 2.0 K=2` held-out `N=1,164` accuracy from `64.09% (K=1) / 64.35% (K=2)` to **`66.15%`** (`+2.06 pp` vs `K=1` `p=0.011`, `+1.80 pp` vs `K=2` `p=0.003`, `L_ans -2.839 -> -2.480`, `WT2 +0.24`), surpassing BF16 `Qwen2.5-1.5B K=2` (`65.64%`) with zero backpropagation.
2. Because that finding was post-hoc in `S215` (single seed `215100`, without a matched `Shuffled-L_ans` control or `K=1` / `lm_head`-only ablations), Laws 3-4 mandate a fresh, strictly preregistered confirmatory replication and mechanistic decomposition (`Track S217`).

**Core Falsifiable Hypotheses (`Track S217`):**
- **H1 (Unseen Multi-Seed Confirmatory Replication):** Across `3` completely unseen independent ZO seeds (`101, 202, 303`, disjoint by `505,000,000` from each other and `>721,000,000` from `S215`), Primary Arm 1 (`K=2 ZO-BOLT + Fixed-QuZO L_ans [L16..L26 r=6 + lm_head r=8]`, `d=856`, `0 B` backprop) reproducibly achieves `acc_norm >= Base K=1 + 1.25 pp` AND `acc_norm >= Base K=2 + 1.00 pp` on all `3/3` seeds (`p < 0.01` on 3-seed item-level mean, `p < 0.05` on `>=2/3` individual seeds), with `L_ans` gain `>= +0.20` (`p <= 0.0001`).
- **H2 (Anti-Artifact Semantic Specificity vs Matched `lm_head` Controls):** Primary Arm 1 strictly beats BOTH **`R5-1Bit (acc_01)`** AND **`R5-Shuffled-L_ans`** (which receive the **exact same `L16..L26 r=6 + lm_head r=8` parameterization** on Base `SiliQwen 2.0 K=2`, with `R5-Shuffled-L_ans` optimizing `L_ans` against deranged MCQ labels on `cal_fit` and `cal_val`) by `>= +1.00 pp` (`p < 0.01`) on `acc_norm` and `p <= 0.0001` on `L_ans`, ruling out any generic `lm_head` norm, logit-scale, or answer-prior drift artifact.
- **H3 (Mechanistic Attribution & WT2 Preservation):** Primary Arm 1 degrades held-out `WT2 PPL` by `<= +0.50` vs `Base K=2` across all `3/3` seeds, while paired `K=1` adapted (`Arm 2`), `lm_head`-only (`Arm 3`), and `S210 LoopQuant (L12..L15) + L_ans` (`Arm 4`) ablations cleanly decompose pure quantized-readout debiasing vs `K=2` recurrent-loop gain vs `L16..L26` tail adaptation vs `LoopQuant` composition.

## 2. Locked Experimental Design (3 Reference Anchors + 8 Adapted Runs)

- **Strict `cal/eval` Separation:** Identical frozen `S206/S210/S214/S215` split: ALL `LoopQuant` calibration (`CLDC + GPTQ U1_G32 + LCTC`), unsupervised `(U, V)` readout basis extraction (zero labels), BOLT difficulty weights, ZO steps (`T=28, K=6, B_cal=28`), and `cal_val` checkpoint selection (`t in {0, 7, 14, 21, 28}`, `wt_cal_ppl <= base + 0.35`) occur strictly on `cal` (`N_cal=224`: `cal_fit=168`, `cal_val=56`, `WT2_cal=32x128`). Held-out `eval` (`N_eval=1,164`: `ARC-Easy 800` + `ARC-Challenge 300` + `S200 64`, plus `WT2_eval=32x128`) is evaluated once per arm with zero peeking.
- **Reference Unadapted Anchors (3):**
  1. `slqw_base_k1`: Unadapted `SiliQwen 2.0` (`K=1`, single pass).
  2. `slqw_base_k2`: Unadapted `SiliQwen 2.0` (`K=2`, damped Euler `L12..L15` at `eta=0.375`).
  3. `slqw_loopquant_k2`: `S210 LoopQuant (L12..L15)` unadapted (`K=2`, `eta=0.375`).
- **Adapted Arms (8 runs, all `0 B` backprop `torch.inference_mode()`, identical `T=28, K=6` `ZO-BOLT + Fixed-QuZO` `Q-RGE2` budget):**
  1. **Arm 1 (`Primary — K=2 ZO-BOLT L_ans [L16-26 + lm_head]`, 3 unseen seeds):** `arm1_lans_k2_s101` (seed `101`), `arm1_lans_k2_s202` (seed `202`), `arm1_lans_k2_s303` (seed `303`) on Base `SiliQwen 2.0 K=2`, `d=856`.
  2. **Arm 2 (`Ablation — K=1 ZO-BOLT L_ans [L16-26 + lm_head]`):** `arm2_lans_k1_s101` (seed `101`) on Base `SiliQwen 2.0 K=1` with native `K=1` unlabeled readout basis (`d=856`, zero `K=2` leakage) — isolates `K=2` recurrent loop gain vs `K=1` quantized-readout recovery.
  3. **Arm 3 (`Ablation — K=2 ZO-BOLT L_ans [lm_head ONLY]`):** `arm3_lans_lmhead_only_s101` (seed `101`) on Base `SiliQwen 2.0 K=2` with `lm_head r=8` ONLY (`d=64`, frozen `L16..L27`, exact `H_final`-hoisted) — isolates `lm_head` vs `L16..L26` contribution.
  4. **Arm 4 (`Composition — S210 LoopQuant L12-15 + K=2 ZO-BOLT L_ans [L16-26 + lm_head]`):** `arm4_lq_lans_k2_s101` (seed `101`) on `LoopQuant L12..L15 K=2`, `d=856` — tests whether `LoopQuant` stacks positively with `L_ans + lm_head`.
  5. **Arm 5 (`R5 Control — K=2 ZO-1Bit acc_01 [L16-26 + lm_head]`):** `arm5_r5_1bit_acc01_s101` (seed `101`) on Base `SiliQwen 2.0 K=2`, `d=856`, driven strictly by 1-bit `acc_01`.
  6. **Arm 6 (`R5 Control — K=2 Shuffled-L_ans [L16-26 + lm_head]`):** `arm6_r5_shuffled_lans_s101` (seed `101`) on Base `SiliQwen 2.0 K=2`, `d=856`, optimizing `L_ans` with deterministically deranged option labels (`shuf_idx != gold_idx`, `shuffle_label_seed=217777`) on `cal_fit` and `cal_val` (`r5_require_nonzero_step=true`).

## 3. Kill Gates (`KG-1..KG-4`) & Decision Rule

- **`KG-1 (Multi-Seed Confirmatory Replication):`**
  - Across ALL `3/3` unseen seeds (`101, 202, 303`), `arm1_lans_k2_s*` achieves held-out `eval` `acc_norm >= Base K=1 + 1.25 pp` AND `acc_norm >= Base K=2 + 1.00 pp`.
  - One-sided paired sign-flip permutation (`10,000` perms, `N=1,164`) on the 3-seed item-level mean achieves `p < 0.01` vs `Base K=1` AND `p < 0.01` vs `Base K=2`; AND individual seeds achieve `p < 0.05` on `>= 2/3` seeds vs `Base K=1` AND `>= 2/3` seeds vs `Base K=2`.
  - Across ALL `3/3` seeds (and 3-seed mean), `L_ans` gain vs `Base K=2` is `>= +0.20` with `p <= 0.0001`.
- **`KG-2 (Beats Matched lm_head Controls — Anti-Artifact Gate):`**
  - BOTH the 3-seed Primary Arm 1 item-level mean AND matched-seed `arm1_lans_k2_s101` beat BOTH `arm5_r5_1bit_acc01_s101` AND `arm6_r5_shuffled_lans_s101` on held-out `eval` `acc_norm` by `>= +1.00 pp` (`p < 0.01`, `10,000` paired perms) AND on `L_ans` (`mean_delta > 0`, `p <= 0.0001`).
  - `arm6_r5_shuffled_lans_s101` must be a genuinely non-zero perturbed control (`best_theta_norm >= 0.50`, `best_lm_head_norm >= 0.05`).
- **`KG-3 (WT2 Preservation & K=2 vs K=1 / Mechanism Attribution):`**
  - Across ALL `3/3` Primary Arm 1 seeds, `wt2_ppl(arm1_s) - wt2_ppl(slqw_base_k2) <= +0.50`.
  - Complete `10,000`-perm paired attribution is computed and reported for: `K=2 vs K=1` adapted delta (`Arm 1 - Arm 2` + `2x2` loop x adaptation interaction), `lm_head`-only (`Arm 1 - Arm 3` + `Arm 3 - Base K=2`), and `LoopQuant + L_ans` (`Arm 4 - Arm 1` + `2x2` LoopQuant x `L_ans` synergy).
- **`KG-4 (0-Backprop VRAM / NVML / Clean Teardown):`**
  - `backprop_bytes == 0`, `peak_vram_gib < 7.0`, complete post-`__exit__` live NVML telemetry (`nvml_samples >= 10`, `nvml_hz >= 50.0`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`, uncontrollable-variables disclaimer), `cuda_alloc_after_bytes == 0`, and clean AST/text hygiene (`0` duplicate defs, bare asserts, backprop calls, home leaks, CRLF, pycache, or weight files).
- **Verdict Rule:**
  - `PROMOTE_TO_STAGE2`: `KG-1 and KG-2 and KG-3 and KG-4` (`overall_pass = true`).
  - `PARTIAL_UNLOCK`: `KG-4` and NOT all four pass, while `KG-3` passes AND 3-seed Primary Arm 1 mean beats `Base K=1`, `Base K=2`, `R5-1Bit`, and `R5-Shuffled-L_ans` on held-out `eval` `acc_norm` (all four `mean_delta > 0`, `p < 0.05`) with `L_ans` gain `>= +0.20` (`p <= 0.0001`) on `3/3` seeds (`overall_pass = false`).
  - `FALSIFIED`: Otherwise (`overall_pass = false`).

## 4. Hardware, 1-Pass GPU & Verification Scope

- Single guarded GPU run via `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1200` using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).
- **Two-Stage Single-Loader Memory Hygiene (`< 7.0 GiB`):** Phase 0 loads ONLY BF16 `w_emb` + `L0..L15` (`~1.8 GiB`) for `S210 LoopQuant` calibration references and frees GPU memory (`0 B`) before loading `SiliQwen 2.0` (`~3.1 GiB`) once for `LoopQuant`, basis extraction, hoisting, ZO training, and shared-prefix `eval`.
- **Verification Scope (`gate_verification_scope`):** `--check` deterministically re-derives `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` from `PREREGISTRATION.md` + `paired_outcomes.json` in pure stdlib (`3x -I` bit-identical SHA-256) and audits AST/text hygiene; live GPU forward scores, `LoopQuant` calibration, zero-backprop trajectories, VRAM, and NVML telemetry are immutable live-GPU measurements recorded at run time.

## 5. Machine-Readable Locked Configuration

```json
{
  "arms": {
    "adapted": [
      "arm1_lans_k2_s101",
      "arm1_lans_k2_s202",
      "arm1_lans_k2_s303",
      "arm2_lans_k1_s101",
      "arm3_lans_lmhead_only_s101",
      "arm4_lq_lans_k2_s101",
      "arm5_r5_1bit_acc01_s101",
      "arm6_r5_shuffled_lans_s101"
    ],
    "all_eval": [
      "slqw_base_k1",
      "slqw_base_k2",
      "slqw_loopquant_k2",
      "arm1_lans_k2_s101",
      "arm1_lans_k2_s202",
      "arm1_lans_k2_s303",
      "arm2_lans_k1_s101",
      "arm3_lans_lmhead_only_s101",
      "arm4_lq_lans_k2_s101",
      "arm5_r5_1bit_acc01_s101",
      "arm6_r5_shuffled_lans_s101"
    ],
    "primary_3seed": [
      "arm1_lans_k2_s101",
      "arm1_lans_k2_s202",
      "arm1_lans_k2_s303"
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
  "experiment": "EXP-Q107b",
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
    "s210_bf16_k1_wt2_ppl": 23.657360718966434,
    "s210_bf16_k2_acc_norm": 0.6563573883161512,
    "s210_bf16_k2_l_ans": -2.7649311359106528,
    "s210_bf16_k2_wt2_ppl": 24.013693634473555,
    "s210_verdict_sha256": "7472b74e571a3819717864375c4255ab153b531f5ef00a87ecd242238d0aa8d7",
    "s214_verdict_sha256": "974ee27b379c28c5acb8c2e3a1e248ea6f213a6d9449188d275e97f4a8ec2076",
    "s215_posthoc_lans_acc_norm": 0.6615120274914089,
    "s215_posthoc_lans_l_ans": -2.4799171048109963,
    "s215_posthoc_lans_wt2_ppl": 25.92094398399183,
    "s215_verdict_sha256": "9c1cb73c60339b1c87ca8216f060c65c00691e1710d2f23d049279e25da935fa",
    "slqw_base_bpw": 4.7304,
    "slqw_rot_mode": 1
  },
  "kill_gates": {
    "KG-1": {
      "min_acc_gain_vs_base_k1_pp": 1.25,
      "min_acc_gain_vs_base_k2_pp": 1.0,
      "min_eval_items": 1164,
      "min_indiv_seeds_sig": 2,
      "min_lans_gain_vs_base_k2": 0.2,
      "n_perm": 10000,
      "p_3seed_mean_threshold": 0.01,
      "p_indiv_threshold": 0.05,
      "p_lans_threshold": 0.0001,
      "perm_seed_base": 217900
    },
    "KG-2": {
      "min_acc_gain_vs_controls_pp": 1.0,
      "min_r5_shuf_lmhead_norm": 0.05,
      "min_r5_shuf_theta_norm": 0.5,
      "n_perm": 10000,
      "p_acc_threshold": 0.01,
      "p_lans_threshold": 0.0001,
      "perm_seed_base": 217930
    },
    "KG-3": {
      "max_wt2_ppl_delta_vs_base_k2": 0.5,
      "n_perm": 10000,
      "perm_seed_base": 217960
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
    "basis_seed": 217011,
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
    "lm_head_only_params": 64,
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
  "schema": "aletheia.prereg.w26.s217_zobolt_lmhead_confirm.v1",
  "siliqwen2_slqw_bytes": 912714688,
  "siliqwen2_slqw_filename": "siliqwen_2.0_u1_mxfp8.slqw",
  "siliqwen2_slqw_sha256": "b3746ebdf3a2bc6849373938b5a1e354e10d192b60a210deb95838d3ef3a0564",
  "title": "Track S217 (EXP-Q107b): Confirmatory 3-Seed Replication & Mechanism Ablation of Zero-Backprop ZO-BOLT (L_ans) on L16-26 + lm_head in SiliQwen 2.0",
  "track": "S217",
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
    "diag_k_dirs": 12,
    "fd_mu": 0.02,
    "k_pairs": 6,
    "l2_weight": 0.005,
    "margin_tau": 1.0,
    "max_theta_norm": 6.0,
    "n_steps": 28,
    "precond_max": 4.0,
    "precond_min": 0.25,
    "quzo_bits": 4,
    "quzo_seed_offset": 1000003,
    "r5_require_nonzero_step": true,
    "seed_base_offset": 217000000,
    "seed_base_stride": 5000000,
    "seeds": [
      101,
      202,
      303
    ],
    "shuffle_label_seed": 217777,
    "wt_batch_seqs": 2,
    "wt_hinge_tol": 0.004,
    "wt_lambda": 2.0
  }
}
```
