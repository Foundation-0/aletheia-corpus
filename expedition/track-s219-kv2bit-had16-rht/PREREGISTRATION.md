# Track S219 Preregistration (`EXP-Q105b` + `S216` `U-1` Composition): `2.0625 bpw` `Sloane Had.16.3 * D * H_16` vs Sylvester `H_128` vs Unrotated `2-bit` KV-Cache on Live RTX 3080 (`Qwen2.5-1.5B` & `SiliQwen 2.0`)

- **Track:** `S219`
- **Experiment ID:** `EXP-Q105b` (composed with `Track S216` `EXP-Q99b` `U-1` Anti-Collapse RHT)
- **Status:** `LOCKED_BEFORE_LIVE_GPU`
- **Workspace:** `$HOME/Projects/expedition/track-s219-kv2bit-had16-rht/`
- **Methodology Laws:** Laws 1-5, `K-06` Single-Loader Guard (`host_resource_guard.py`), 1-Pass GPU, Strict `cal/eval` Separation (zero peeking at `WT2` test, eval passkeys, or eval ARC), True 2-Bit Bit-Packing Verification (`33 B` per `128`-dim KV head vector = `2.0625 bpw`, `7.7576x` vs BF16), R5 Broken-Rotation/Wrong-Inverse Decoy, Live NVML Telemetry (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`), and Clean VRAM Teardown (`0 B`).

## 1. Scientific Motivation & Core Falsifiable Hypotheses

1. **Wave-25 (`EXP-Q105b`, `inkling-1m-mlx` `2611.29092`):** Compressing LLM KV caches to **`2.0625 bpw` (`7.76x` vs BF16)** via orthogonal Hadamard/SRFT rotation + `2-bit` quantization promises massive long-context memory savings, but standard Sylvester Hadamard (`H_128`) suffers catastrophic Walsh-row collapse on coherent inputs.
2. **Track S216 (`PROMOTE_TO_STAGE2`, `$HOME/Projects/expedition/track-s216-had16-avx512-rht/`):** Proved in exact pure-Q arithmetic and C11/AVX-512 that **`Sloane Had.16.3 * D * H_16`** eliminates Sylvester Walsh-row collapse (`valD(Had.16.3, S_0) = -3/7 < -1/3`, `+12.57 dB` in 16D, `+14.44 dB` in 256D INT4).
3. **128-D Lift for `Qwen2.5-1.5B` (`head_dim = 128 = 8 * 16`, `num_kv_heads = 2`, `num_layers = 28`):**
   $$R_{\text{Had.16.3},128}^{(l,m)} = \left(\frac{H_8}{\sqrt{8}} \otimes \frac{\text{Had.16.3}}{4}\right) D_{128}^{(l,m)} \left(I_8 \otimes \frac{H_{16}}{4}\right)$$
   where `SLOANE_HAD_16_3_INT` is the exact `16x16` Sloane class-3 matrix from `Track S216`, `H_8` and `H_16` are exact Sylvester Hadamard matrices, and `D_128^{(l,m)}` is a deterministic `SplitMix64`-seeded Rademacher diagonal (`+-1`) per `(layer l, cache kind m in {K, V})`. Every transform satisfies exact orthogonality `R^T R = R R^T = I_128`.
4. **Exact Bitwidth & Bit-Packing Accounting (`2.0625 bpw`, `7.7576x` vs BF16):**
   - Group size `g = 128` (one full KV head vector along `head_dim`).
   - `128` 2-bit symmetric Lloyd-Max codes packed `4` per `uint8` byte = `32` bytes (`2.0000 bpw`).
   - `1` positive least-squares scale quantized to exact IEEE/PyTorch `float8_e5m2` (`uint8`, exponent range `[6.1e-5, 57344.0]`) = `1` byte (`8 / 128 = 0.0625 bpw`).
   - Total per `128`-dim KV head vector: **`33 bytes`** vs `256 bytes` in BF16 -> exact **`2.0625 bpw`** (`256 / 33 = 7.757576x` compression!).
   - All `28` layers' `K` and `V` tensors are quantized, bit-packed to `uint8`, unpacked, dequantized, and inverse-rotated on **100% of tokens** (zero unquantized sink or residual-window exemptions!).
   - Symmetric 4-level Lloyd-Max centroids `(-c_hi, -c_lo, +c_lo, +c_hi)` (2 scalars per `K` and 2 per `V`, `128` bits static per arm -> `0.0000 bpw` per token) are calibrated strictly on `WT2_cal` (`validation-00000-of-00001.parquet`) independently for EVERY 2-bit arm (including Unrotated, giving every baseline its optimal steelman codebook with zero peeking at `WT2` test, eval passkeys, or eval ARC).

## 2. Locked Experimental Arms (9 Total Across BF16 `Qwen2.5-1.5B` & `SiliQwen 2.0`)

**Phase 1 — `BF16 Qwen2.5-1.5B-Instruct` (`6` arms, loaded once via `SafeTensorsPreReader`, freed to `0 B` VRAM before Phase 2):**
1. `bf16_kv` *(Arm 1 — Reference)*: Uncompressed `BF16` KV cache (`16.0 bpw`, `1.00x`).
2. `unrot_2bit_kv` *(Arm 2 — Unrotated 2-bit Baseline)*: `2.0625 bpw`, `R = I_128`, `WT2_cal`-calibrated Lloyd-Max 2-bit + FP8 E5M2 scale.
3. `sylvester_h128_2bit_kv` *(Arm 3a — Plain Sylvester `H_128` WHT Baseline, QuaRot online style)*: `2.0625 bpw`, `R = (H_8 x H_16) / sqrt(128)`.
4. `sylvester_rht_2bit_kv` *(Arm 3b — Randomized Sylvester RHT `H_128 * D_128` Steelman Baseline, `inkling-1m-mlx` style)*: `2.0625 bpw`, `R = H_128 * D_128^{(l,m)}`.
5. `had163_rht_2bit_kv` *(Arm 4 — Primary `S216` Anti-Collapse `Sloane Had.16.3 * D * H_16` lifted to `128D`)*: `2.0625 bpw`, `R = (H_8 x Had.16.3) * D_128^{(l,m)} * (I_8 x H_16)`.
6. `r5_decoy_2bit_kv` *(Arm 6 — R5 Adversarial Control: Broken Non-Orthogonal Forward + Wrong-Inverse Decoy)*: `2.0625 bpw`, non-orthogonal broken `R_fwd` (duplicated row + flipped sign) paired with row-permuted mismatched `R_inv`, proving exact inverse rotation is load-bearing and ruling out silent unquantized fallback.

**Phase 2 — `SiliQwen 2.0` (`4.7304 bpw` Weights + `2.0625 bpw` KV-Cache Composition, `3` arms, loaded once after Phase 1 `0 B` teardown):**
7. `slqw_bf16_kv` *(SiliQwen 2.0 Reference)*: `SiliQwen 2.0` (`siliqwen_2.0_u1_mxfp8.slqw`) + uncompressed `BF16` KV cache.
8. `slqw_unrot_2bit_kv` *(SiliQwen 2.0 Unrotated Control)*: `SiliQwen 2.0` + `Unrotated 2.0625 bpw` KV cache.
9. `slqw_had163_2bit_kv` *(Arm 5 — Full Weight + 2-Bit KV Composition)*: `SiliQwen 2.0` (`4.7304 bpw`) + `Sloane Had.16.3 * D * H_16` `2.0625 bpw` KV cache inside `< 5.5 GiB` VRAM.

## 3. Held-Out Evaluation Suite (Deterministic Seeds, `HF_HUB_OFFLINE=1`)

1. **Long-Context WikiText-2 Test PPL (`L = 2048`):** `16` held-out non-overlapping `2048`-token windows (`32,768` tokens, explicit BOS `151643`) from `wikitext-2-raw-v1/test-00000-of-00001.parquet`.
2. **Needle-in-a-Haystack / Passkey Retrieval (`N = 40` held-out 6-digit passkeys):** `20` items at `L = 1024` + `20` items at `L = 2048`, stratified evenly across `5` depths (`10%, 30%, 50%, 70%, 90%`, `4` items per depth per length). Executed via TRUE incremental prefill + live bit-packed `uint8` KV-cache autoregressive greedy decode (`max_new_tokens = 12`, strict 6-digit exact match).
3. **Real 28-Layer KV Tensor SQNR + Adversarial Walsh-Coherent KV Stress Probe:**
   - Exact FP64 SQNR (dB), cosine similarity, and mean crest factor on held-out `WT2_eval` (`4 x 2048 = 8,192` tokens) across ALL `28` layers for `K` and `V` separately.
   - Transform-agnostic Adversarial Walsh-Coherent KV Stress Probe (`global_walsh_128`, `block_walsh_16`, `real_kv_plus_walsh_outlier`, and `s216_unsigned_2stage_collapse`) comparing `Unrotated`, `Sylvester H_128`, `Sylvester RHT (H_128*D)`, and `Sloane Had.16.3 * D * H_16`.
4. **Held-Out ARC-Challenge (`N = 300`, exact S206/S210/S217 `eval_seed = 206004`):** `acc_norm` and `L_ans` across all `9` arms (`BF16` + `SiliQwen 2.0`) with full 28-layer KV quantization active.

## 4. Kill Gates (`KG-1..KG-4`) & Decision Rule

- **`KG-1 (2-Bit RHT Rescues KV Collapse):`**
  - Exact `bpw <= 2.25` (`2.0625 bpw`) and bit-packed compression ratio `>= 7.1x` (`7.7576x`).
  - `had163_rht_2bit_kv` cuts `WT2` (`L = 2048`) PPL degradation vs `bf16_kv` by `>= 50.0%` relative to `unrot_2bit_kv` (`unrot_2bit_kv` degradation `> 0`).
  - `had163_rht_2bit_kv` beats `unrot_2bit_kv` on held-out Passkey Retrieval (`N = 40`) by `>= +20.0 pp` with `p < 0.01` on BOTH exact one-sided McNemar binomial test AND `10,000`-perm paired sign-flip test.
  - `had163_rht_2bit_kv` beats `r5_decoy_2bit_kv` catastrophically (`r5_decoy` `WT2 PPL > 100.0`, `r5_decoy` Passkey `<= 5.0%`, `had163 - r5_decoy >= +50.0 pp`, `p < 0.0001`).
- **`KG-2 (Sloane Had.16.3 vs Sylvester H_128 Honest Comparison):`**
  - On real `BF16 Qwen2.5-1.5B` held-out eval, `had163_rht_2bit_kv` achieves parity or improvement vs `sylvester_h128_2bit_kv`: `WT2 PPL <= sylvester_h128_ppl + 0.15` AND `Passkey >= sylvester_h128_passkey` (with exact deltas vs BOTH `sylvester_h128_2bit_kv` and `sylvester_rht_2bit_kv` honestly reported).
  - On the Adversarial Walsh-Coherent KV Stress Probe (composite mean across `global_walsh_128`, `block_walsh_16`, `real_kv_plus_walsh_outlier`), `had163_rht_2bit_kv` strictly beats `sylvester_h128_2bit_kv` by `>= +5.0 dB` SQNR.
- **`KG-3 (SiliQwen 2.0 Full Weight + 2-Bit KV Composition):`**
  - `slqw_bf16_kv` Passkey baseline `>= 50.0%` (valid reference check), AND `slqw_had163_2bit_kv` retains `>= 80.0%` of `slqw_bf16_kv` Passkey accuracy (`passkey(slqw_had163) >= 0.80 * passkey(slqw_bf16)`).
  - `slqw_had163_2bit_kv` `WT2 PPL` (`L = 2048`) overhead vs `slqw_bf16_kv` is `<= +1.50`.
  - Phase-2 `SiliQwen 2.0` peak VRAM is `< 5.5 GiB`.
- **`KG-4 (VRAM / Live NVML / Clean Teardown / Hygiene):`**
  - Overall peak VRAM `< 7.0 GiB` on RTX 3080, `backprop_bytes == 0`.
  - Post-`__exit__` live NVML telemetry (`nvml_samples >= 10`, `nvml_hz >= 50.0`, `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`, and exact uncontrollable-variables disclaimer).
  - Clean VRAM teardown: `cuda_alloc_after_phase1_bytes == 0`, `cuda_alloc_after_bytes == 0`, clean AST/text hygiene (`0` duplicate defs, bare asserts, backprop calls, home leaks, CRLF, pycache, or weight files).
- **Verdict Rule:**
  - `PROMOTE_TO_STAGE2`: `KG-1 and KG-2 and KG-3 and KG-4` (`overall_pass = true`).
  - `PARTIAL_UNLOCK`: `KG-4 and KG-1` and NOT all four pass (`overall_pass = false`).
  - `FALSIFIED`: Otherwise (`overall_pass = false`).

## 5. Verification Scope (`gate_verification_scope`)

- `--check` deterministically re-derives `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` from `PREREGISTRATION.md` + `paired_outcomes.json` in pure stdlib (`3x -I` bit-identical SHA-256), verifies exact `Had.16.3` integer orthogonality, exact bit-packing `bpw` arithmetic, McNemar + `10,000`-perm paired statistics, `KG-1..KG-4`, and AST/text hygiene.
- Live GPU KV calibration, 28-layer real KV SQNR, Walsh stress SQNR, `WT2` (`L = 2048`) NLL, incremental Passkey retrieval, `ARC-Challenge` (`N = 300`), peak VRAM, `0 B` teardown, and live NVML telemetry are immutable live-GPU measurements recorded in `paired_outcomes.json`.

## 6. Machine-Readable Locked Configuration

```json
{
  "arms": {
    "all": [
      "bf16_kv",
      "unrot_2bit_kv",
      "sylvester_h128_2bit_kv",
      "sylvester_rht_2bit_kv",
      "had163_rht_2bit_kv",
      "r5_decoy_2bit_kv",
      "slqw_bf16_kv",
      "slqw_unrot_2bit_kv",
      "slqw_had163_2bit_kv"
    ],
    "bf16_phase": [
      "bf16_kv",
      "unrot_2bit_kv",
      "sylvester_h128_2bit_kv",
      "sylvester_rht_2bit_kv",
      "had163_rht_2bit_kv",
      "r5_decoy_2bit_kv"
    ],
    "slqw_phase": [
      "slqw_bf16_kv",
      "slqw_unrot_2bit_kv",
      "slqw_had163_2bit_kv"
    ]
  },
  "benchmarks": {
    "arc_challenge": {
      "dataset": "allenai/ai2_arc",
      "dataset_revision": "210d026faf9955653af8916fad021475a3f00453",
      "eval_items": 300,
      "eval_seed": 206004,
      "test_parquet_bytes": 203808,
      "test_parquet_sha256": "62f03257e737aed263f55c6abf87c7bb0028a44a6bdd2a26eb1279eb42c1d1e9"
    },
    "passkey_niah": {
      "context_lengths": [
        1024,
        2048
      ],
      "depths_pct": [
        10,
        30,
        50,
        70,
        90
      ],
      "items_per_depth_per_len": 4,
      "max_new_tokens": 12,
      "passkey_digits": 6,
      "seed": 219501,
      "total_items": 40
    },
    "wikitext2": {
      "cal_seed": 219101,
      "cal_seq_len": 1024,
      "cal_seqs": 8,
      "dataset": "Salesforce/wikitext",
      "dataset_revision": "b08601e04326c79dfdd32d625aee71d232d685c3",
      "eval_seed": 219201,
      "eval_seq_len": 2048,
      "eval_seqs": 16,
      "sqnr_eval_seqs": 4,
      "test_parquet_bytes": 732610,
      "test_parquet_sha256": "5f1bea067869d04849c0f975a2b29c4ff47d867f484f5010ea5e861eab246d91",
      "val_parquet_bytes": 657209,
      "val_parquet_sha256": "204929b7ff9d6184953f867dedb860e40aa69c078fc1e54b3baaa8fb28511c4c"
    }
  },
  "experiment": "EXP-Q105b",
  "immutable_anchors": {
    "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
    "explicit_bos_token_id": 151643,
    "nvml_min_hz": 50.0,
    "nvml_min_samples": 10,
    "require_slqw_exact_dequant": true,
    "require_true_2bit_packing": true,
    "require_zero_backprop": true,
    "slqw_base_bpw": 4.7304,
    "slqw_rot_mode": 1
  },
  "kill_gates": {
    "KG-1": {
      "max_bpw": 2.25,
      "max_r5_passkey_acc": 0.05,
      "min_compression_vs_bf16": 7.1,
      "min_passkey_gain_vs_r5_pp": 50.0,
      "min_passkey_gain_vs_unrot_pp": 20.0,
      "min_r5_wt2_ppl": 100.0,
      "min_wt2_degradation_cut_frac": 0.5,
      "n_perm": 10000,
      "p_r5_threshold": 0.0001,
      "p_threshold": 0.01,
      "perm_seed_base": 219900
    },
    "KG-2": {
      "max_ppl_above_sylvester_h128": 0.15,
      "min_passkey_delta_vs_sylvester_h128": 0.0,
      "min_walsh_stress_sqnr_gain_db": 5.0
    },
    "KG-3": {
      "max_slqw_vram_gib": 5.5,
      "max_slqw_wt2_ppl_overhead": 1.5,
      "min_slqw_bf16_passkey_anchor": 0.5,
      "min_slqw_passkey_retention": 0.8
    },
    "KG-4": {
      "max_vram_gib": 7.0,
      "require_nvml_telemetry": true,
      "require_zero_post_teardown_alloc": true
    }
  },
  "kv_quant_config": {
    "bf16_bytes_per_head_vec": 256,
    "bits_per_elem": 2,
    "d_seed_base": 219100,
    "exact_bpw": 2.0625,
    "exact_bytes_per_head_vec": 33,
    "group_size": 128,
    "lloyd_max_init": [
      -1.5104176,
      -0.45278,
      0.45278,
      1.5104176
    ],
    "lloyd_max_iters": 16,
    "opt_scale_iters": 2,
    "quantize_all_tokens_incl_bos": true,
    "r5_seed": 219777,
    "scale_bits": 8,
    "scale_format": "float8_e5m2",
    "walsh_stress_n": 512,
    "walsh_stress_real_alpha": 2.0,
    "walsh_stress_seed": 219601
  },
  "model": "Qwen/Qwen2.5-1.5B-Instruct",
  "model_snapshot": "989aa7980e4cf806f80c7fef2b1adb7bc71aa306",
  "safetensors_bytes": 3087467144,
  "safetensors_header_sha256": "eac4d0168b061b8290204e7b5fffebb8a9fc122137656d41bb60d24b95706948",
  "schema": "aletheia.prereg.w26.s219_kv2bit_had16_rht.v1",
  "siliqwen2_slqw_bytes": 912714688,
  "siliqwen2_slqw_filename": "siliqwen_2.0_u1_mxfp8.slqw",
  "siliqwen2_slqw_sha256": "b3746ebdf3a2bc6849373938b5a1e354e10d192b60a210deb95838d3ef3a0564",
  "title": "Track S219 (EXP-Q105b + S216 U-1): 2.0625 bpw Sloane Had.16.3 * D * H_16 vs Sylvester H_128 vs Unrotated 2-bit KV-Cache on Qwen2.5-1.5B & SiliQwen 2.0",
  "track": "S219"
}
```
