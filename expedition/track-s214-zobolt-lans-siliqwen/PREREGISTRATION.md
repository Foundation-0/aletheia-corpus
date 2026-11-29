# Track S214 Preregistration (`EXP-Q106c` + `PI #1` + `S210` Readout-Tail Cure): Zero-Backprop `ZO-BOLT` + Fixed `QuZO` with Smooth `L_ans` vs 1-Bit `acc_01` RLVR on `SiliQwen 2.0`

- **Track:** `S214`
- **Experiment ID:** `EXP-Q106c`
- **Status:** `LOCKED_BEFORE_LIVE_GPU`
- **Workspace:** `$HOME/Projects/expedition/track-s214-zobolt-lans-siliqwen/`
- **Methodology Laws:** Laws 1-5, `K-06` Single-Loader Guard, 1-Pass GPU, Anti-HARKing (strict `cal/eval` separation), R5 Matched Adversarial Nulls.

## 1. Scientific Hypothesis & Context

Track S200 showed that 1-bit `acc_01` zeroth-order ES collapses (`SNR = 0.000`) while smooth `L_ans` achieves `SNR = 11.834` (`p = 0.00060`), confirming **PI Insight #1** at Step 0. Track S206 exposed the Quantized-Loop Obstruction (`BF16 K=2` `+3.27 pp` vs `SiliQwen 2.0` `+0.17 pp`). Track S210 proved `LoopQuant` slashes `L12..L15` MSE by `50-79%` and `H15` cosine drift by `-28.7%` (`p = 0.00010`), pinpointing the remaining bottleneck: **the frozen 4-bit `L16..L26` readout tail (`18.92 dB`) washes out the refined `K=2` loop state**, capping `SiliQwen 2.0 K=2` at `64.60%` (`+0.60 pp` over `Base K=1 = 64.00%`, `L_ans = -2.8353` vs `-2.8259`, `WT2 PPL = 25.689` vs `25.206`) compared to `BF16 K=2` (`65.64%`, `+2.06 pp`, `p = 0.00490`, `L_ans = -2.7649`).

**Wave-25 Zero-Backprop Readout-Tail Steelman (`Track S214`):**
- Freeze `L0..L15` (with `S210` `K=2` damped Euler on `L12..L15`, `eta = 0.375`), `L27`, `final_nw`, and `w_emb` on quantized `SiliQwen 2.0` (`4.7304 bpw`, `rot_mode = 1`).
- Attach identical lightweight `LoRA-XS` readout adapters (`rank = 6`, `R_{l,p} in R^{6x6}`, initialized to `0`) to `4` readout projections (`q_proj, v_proj, o_proj, down_proj`) across all `11` readout-tail layers `L16..L26` (`44` linears, `d = 1,584` trainable parameters total, `+0.000016 bpw`), with unsupervised orthonormal bases `(U_{l,p}, V_{l,p})` built strictly from `cal` `K=2` and `K=2 - K=1` answer-position activations (zero labels, zero `eval` exposure).
- Train `5` matched zero-backprop arms (`0` `loss.backward()`, `torch.inference_mode()` throughout) strictly on `cal` (`cal_fit = 168` items + `cal_val = 56` items + `WT2_cal = 32` seqs) under identical query/FLOP budgets (`T = 28` steps, `K = 6` antithetic pairs/step, `B_cal = 28` items/minibatch), then evaluate once on held-out `N_eval = 1,164` (`ARC-Easy 800` + `ARC-Challenge 300` + `S200 64`) + `WT2_eval` (`32x128`):
  1. `slqw_base_k1` & `slqw_base_k2`: Unadapted `SiliQwen 2.0` `K=1` and `K=2` (`eta = 0.375`) references (paired with immutable `S210` `BF16 K=1/K=2` reference anchor).
  2. `zo_1bit_rlvr`: Standard 2-point antithetic MeZO driven strictly by binary 1-bit `acc_01` scalar reward on `cal_fit` (tests PI #1 1-bit collapse live).
  3. `zo_lans_mezo`: Standard 2-point antithetic MeZO (i.i.d. Rademacher directions, uniform weights, no momentum/orthogonalization/WT2 regularizer) driven by smooth `L_ans` feedback (isolates smooth `L_ans` vs 1-bit `acc_01`).
  4. `zo_bolt_fixed_quzo`: Variance-reduced `ZO-BOLT` (matched-minibatch `1/mu^2` noise cancellation, Boltzmann difficulty weights, `K=8` mutually orthogonal block-preconditioned directions, momentum `beta=0.70`, `QZO` `DDC` clipping) with **fixed independent-seed 4-bit `QuZO` (`Q-RGE2`, `s_1 != s_2`)** driven by smooth `L_ans + L_margin` + smooth `WT2_cal` loop-consistency regularization.
  5. `r5_buggy_quzo`: Identical to `zo_bolt_fixed_quzo` EXCEPT reproducing upstream `QuZO` (`trainer_zo_new.py:1027,1265`) same-seed stochastic rounding bug (`Q-RGE1`, `s_1 == s_2`, `u_2 = u_1`).
  6. `r5_shuffled_lans`: Identical to `zo_bolt_fixed_quzo` EXCEPT MCQ option labels are deterministically shuffled during `cal` training and `cal_val` checkpointing (R5 matched-norm semantic null).

## 2. Strict Anti-Peeking & Hardware Contract

- **Zero Eval Peeking:** Every unsupervised `(U, V)` basis, BOLT difficulty weight, ZO gradient step, adaptive step radius, and `cal_val` checkpoint (`t in {0, 7, 14, 21, 28}`) is determined strictly on `cal` (`N_cal = 224` MCQ + `32` `WT2_cal`). Held-out `eval` (`N_eval = 1,164` MCQ + `32` `WT2_eval`) is scored exactly once per arm.
- **1-Pass GPU & `K-06`:** Single guarded run under `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.
- **VRAM & Energy (`KG-4`):** Single `SiliQwen 2.0` model load (`peak_vram_gib < 7.5 GiB`, `backprop_bytes == 0 B`), live post-`__exit__` NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`, uncontrollable-variables disclaimer), `torch.cuda.memory_allocated() == 0` at teardown, `nvidia-smi < 50 MiB`.
- **Verification Scope (`gate_verification_scope`):** `--check` deterministically re-derives `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` from `PREREGISTRATION.md` + `paired_outcomes.json` using pure stdlib (`3x -I` bit-identical SHA-256) and verifies AST/text hygiene; live GPU execution, NVML telemetry, and VRAM teardown are audited at run time and recorded immutably in `STAGE1_VERDICT.json`.

## 3. Kill Gates (`KG-1..KG-4`) & Decision Rule

- **`KG-1 (Smooth L_ans Beats 1-Bit RLVR in Live Post-Training):`** `zo_bolt_fixed_quzo` strictly beats `zo_1bit_rlvr` AND `r5_shuffled_lans` on held-out `eval` `L_ans` (one-sided paired permutation `p < 0.01`, `10,000` perms) AND beats `zo_1bit_rlvr` on held-out `eval` `acc_norm` by `>= +1.00 pp` (`p < 0.05`), AND pooled split-half step-gradient SNR of `zo_bolt_fixed_quzo` is `>= 5.0x` higher than `zo_1bit_rlvr` (treating `0.0` denominator with `1e-9` floor).
- **`KG-2 (Loop Readout Recovery on SiliQwen 2.0):`** `zo_bolt_fixed_quzo` (`K=2`) achieves `acc_norm(zo_bolt_fixed_quzo) - acc_norm(slqw_base_k1) >= +1.50 pp` (`p < 0.01`, `10,000` paired perms) AND beats `slqw_base_k2` on `eval` `acc_norm` (`p < 0.05`) without hurting `WT2 PPL` (`wt2_ppl(zo_bolt_fixed_quzo) - wt2_ppl(slqw_base_k2) <= +0.50`).
- **`KG-3 (Fixed-QuZO vs Upstream Same-Seed Bug):`** Step-0 paired `QuZO` diagnostic confirms independent-seed `Q-RGE2` has strictly lower diagonal quantization bias than same-seed `Q-RGE1` (`|mean(u1.u2/d) - 1| < |mean(u1.u1/d) - 1|`) AND in live post-training `zo_bolt_fixed_quzo` achieves strictly lower `cal` step-to-step loss variance OR strictly higher held-out `eval` `L_ans` than `r5_buggy_quzo` (with exact paired `p`-value and BF16-adapter scale note always reported).
- **`KG-4 (VRAM / Energy / Clean Teardown):`** `peak_vram_gib < 7.5`, `backprop_bytes == 0`, complete live NVML telemetry (`>= 10` samples, `>= 50 Hz`, disclaimer + `UNCONTROLLED_LAPTOP_NOT_CLAIMED`), `cuda_alloc_after_bytes == 0`, clean AST/text hygiene (`0` duplicate defs, bare asserts, backprop calls, home leaks, or CRLF).
- **Verdict:**
  - `PROMOTE_TO_STAGE2`: `KG-1 and KG-2 and KG-3 and KG-4` (`overall_pass = true`).
  - `PARTIAL_UNLOCK`: `KG-4` and not all four pass, while (`KG-1` OR `KG-2` OR (`zo_bolt_fixed_quzo` beats both `zo_1bit_rlvr` and `r5_shuffled_lans` on `eval` `L_ans` at `p < 0.01` with `>= 5.0x` gradient SNR)) (`overall_pass = false`).
  - `FALSIFIED`: Otherwise (`overall_pass = false`).

## 4. Machine-Readable Locked Configuration

```json
{
  "arms": {
    "adapted": [
      "zo_1bit_rlvr",
      "zo_lans_mezo",
      "zo_bolt_fixed_quzo",
      "r5_buggy_quzo",
      "r5_shuffled_lans"
    ],
    "all_eval": [
      "slqw_base_k1",
      "slqw_base_k2",
      "zo_1bit_rlvr",
      "zo_lans_mezo",
      "zo_bolt_fixed_quzo",
      "r5_buggy_quzo",
      "r5_shuffled_lans"
    ],
    "reference": [
      "slqw_base_k1",
      "slqw_base_k2"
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
  "experiment": "EXP-Q106c",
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
    "slqw_base_bpw": 4.7304,
    "slqw_rot_mode": 1
  },
  "kill_gates": {
    "KG-1": {
      "min_acc_norm_gain_vs_1bit_pp": 1.0,
      "min_eval_items": 1164,
      "min_snr_ratio_vs_1bit": 5.0,
      "n_perm": 10000,
      "p_acc_threshold": 0.05,
      "p_lans_threshold": 0.01,
      "perm_seed_base": 214900
    },
    "KG-2": {
      "max_wt2_ppl_delta_vs_base_k2": 0.5,
      "min_acc_norm_gain_vs_base_k1_pp": 1.5,
      "n_perm": 10000,
      "p_vs_k1_threshold": 0.01,
      "p_vs_k2_threshold": 0.05,
      "perm_seed_base": 214930
    },
    "KG-3": {
      "n_perm": 10000,
      "perm_seed_base": 214960,
      "require_step0_bias_cut": true
    },
    "KG-4": {
      "max_vram_gib": 7.5,
      "require_nvml_telemetry": true,
      "require_zero_post_teardown_alloc": true
    }
  },
  "loop_config": {
    "eta_k2": 0.375,
    "k_passes": 2,
    "middle_band": [
      12,
      13,
      14,
      15
    ]
  },
  "lora_config": {
    "alpha_rel": 0.1,
    "basis_max_down_tokens": 512,
    "basis_seed": 214011,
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
    "projections": [
      "q_proj",
      "v_proj",
      "o_proj",
      "down_proj"
    ],
    "rank": 6,
    "trainable_params": 1584
  },
  "model": "Qwen/Qwen2.5-1.5B-Instruct",
  "model_snapshot": "989aa7980e4cf806f80c7fef2b1adb7bc71aa306",
  "schema": "aletheia.prereg.w25.s214_zobolt_lans_siliqwen.v1",
  "siliqwen2_slqw_bytes": 912714688,
  "siliqwen2_slqw_filename": "siliqwen_2.0_u1_mxfp8.slqw",
  "siliqwen2_slqw_sha256": "b3746ebdf3a2bc6849373938b5a1e354e10d192b60a210deb95838d3ef3a0564",
  "title": "Track S214 (EXP-Q106c + PI #1 + S210 Readout-Tail Cure): Zero-Backprop ZO-BOLT + Fixed QuZO with Smooth L_ans vs 1-Bit acc_01 RLVR on SiliQwen 2.0",
  "track": "S214",
  "zo_config": {
    "alpha_grow": 1.15,
    "alpha_init": 0.3,
    "alpha_max": 1.2,
    "alpha_min": 0.02,
    "alpha_shrink": 0.65,
    "batch_items": 28,
    "beta_ans": 0.5,
    "beta_margin": 1.0,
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
    "fd_mu": 0.015,
    "k_pairs": 6,
    "l2_weight": 0.01,
    "max_theta_norm": 6.0,
    "n_steps": 28,
    "precond_max": 4.0,
    "precond_min": 0.25,
    "quzo_bits": 4,
    "quzo_seed_offset": 1000003,
    "seed_base": 214100,
    "shuffle_label_seed": 214777,
    "wt_batch_seqs": 2,
    "wt_lambda": 1.5
  }
}
```
