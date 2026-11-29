# Track S223 Preregistration (`S222` `SOP-22` Full-128D Unlock): `H_8_Had16_3 = (H_8 ⊗ I_16) · diag(s) · (I_8 ⊗ Had.16.3)` Full-128D Orthogonal RHT (`3bK/2bV` `2.5625 bpw` & `3bK/3bV` `3.0625 bpw`) on `Qwen2.5-1.5B` & `SiliQwen 2.0`

- **Track:** `S223`
- **Experiment ID:** `EXP-Q105f` (`S222` `SOP-22` Full-128D `H_8 x Had.16.3` Flat-Entry Orthogonal Unlock + `3bK/3bV` Near-Lossless Ceiling)
- **Status:** `LOCKED_BEFORE_LIVE_GPU`
- **Workspace:** `$HOME/Projects/expedition/track-s223-kv-full128-had16/`
- **Methodology Laws:** Laws 1-5, `K-06` Single-Loader Guard (`host_resource_guard.py`), 1-Pass GPU, Strict `WT2_cal`-Only Centroid Calibration (zero peeking at `WT2_test`, Passkey, or ARC), True Live Bit-Packed `3-bit` & `2-bit` KV Verification (exact `2.5625 bpw` / `6.2439x` for `3bK/2bV` and exact `3.0625 bpw` / `5.2245x` for `3bK/3bV`, ZERO sink, ZERO residual buffer), Exact `0-bpw` Linear-RoPE `k_bias` Separation, Exact-Length Zero-Pad ARC Batching, Dual-Phase `R5` Wrong-Sign/Wrong-Inverse Decoys (`BF16` & `SiliQwen 2.0`), Hardened `AUDIT-S220-R1` Verifier Gates from Day 1, Live NVML Telemetry (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`), and Clean VRAM Teardown (`0 B`).

## 1. Scientific Motivation & Exact Formulation (Closing S222's Exact `SOP-22` Gap)

1. **Prior Empirical & Algebraic Diagnosis (`S222`):**
   - **Track S222 (`$HOME/Projects/expedition/track-s222-kv-asym-k3v2-had16/`):** Proved streaming `3b K / 2b V` (`sink = 0`, `0-bpw` Linear-RoPE `k_bias`-sep, exact `2.5625 bpw` / `6.2439x`) reaches `100.0% (40/40)` Passkey on BOTH `BF16 Qwen2.5-1.5B` and `SiliQwen 2.0` (`3.560 GiB` VRAM).
   - **Why S222's Block-16 `Had.16.3` Trailed Sylvester `H_128 RHT` (`WT2 12.251 vs 11.819`, `ARC 39.0% vs 44.7%`):**
     - S222's operator $Q_{\text{S222}} = (H_8 \otimes \mathrm{Had.16.3}) \cdot \mathrm{diag}(d) \cdot (I_8 \otimes H_{16})$ multiplied two dense `16 x 16` Hadamard transforms (`Had.16.3` and `H_16`) on the same `16`-channel sub-block with a random diagonal in between. That broke entry flatness (`1/sqrt(128)`): entries span `{-3,-2,-1,0,1,2,3} / (4 sqrt(8))` with **single-channel spike crest factor up to `3.000`** (`-9.2 dB` on 3-bit spikes and `-11.1 dB` on 2-bit spikes vs flat `crest = 1.000` Hadamard transforms), degrading real LLM `2-bit V` outlier spreading (`V SQNR 9.36 vs 9.42 dB`) and costing `+0.432 WT2` and `-5.7 pp ARC` vs `Sylvester H_128 RHT`.
2. **Exact Full-128D `H_8_Had16_3` Construction & RHT Formulation:**
   - Define the exact full-128D orthogonal non-Sylvester Hadamard matrix:
     $$H_{8,\mathrm{Had16.3}} = (H_8 \otimes I_{16}) \cdot \mathrm{diag}(s) \cdot (I_8 \otimes \mathrm{Had.16.3}), \quad s \in \{\pm 1\}^{128}$$
   - Because $(I_8 \otimes \mathrm{Had.16.3})$ acts on the `16`-dim intra-block axis and $(H_8 \otimes I_{16})$ acts on the orthogonal `8`-dim inter-block axis, **every single entry of $H_{8,\mathrm{Had16.3}}$ has exact magnitude $1/\sqrt{128}$** (`H^T H = H H^T = I_128`, exact integer `(sqrt(128) H)^T (sqrt(128) H) = 128 I_128`, **exact spike crest = `1.000`**!).
   - Because `SLOANE_HAD_16_3` shares `9/16` rows (`0..8`) with Sylvester `H_16`, bare $H_{8,\mathrm{Had16.3}}$ without input sign randomization still partially collapses Walsh rows `0..8` (`+3.4 dB` 3b / `+2.1 dB` 2b over plain `H_128`). Pairing $H_{8,\mathrm{Had16.3}}$ with a per-layer/kind input Rademacher diagonal $\mathrm{diag}(d)$ — in exact 1:1 apples-to-apples symmetry with Arm 3 `Sylvester H_128 RHT` ($H_{128} \cdot \mathrm{diag}(d)$) — yields the **Full-128D `H_8_Had16_3` RHT**:
     $$Q_{\text{full128}} = H_{8,\mathrm{Had16.3}} \cdot \mathrm{diag}(d) = (H_8 \otimes I_{16}) \cdot \mathrm{diag}(s) \cdot (I_8 \otimes \mathrm{Had.16.3}) \cdot \mathrm{diag}(d)$$
     which preserves exact orthogonality $Q^T Q = Q Q^T = I_{128}$, exact flat entries $\pm 1/\sqrt{128}$ (**spike crest = `1.000`**, `~+9.2 dB` 3b / `~+11.1 dB` 2b over S222 on single-channel outliers), zero extra multiplications ($O(N \log N)$ fast transform), AND beats plain `H_128` by **`> +8 dB`** on both 3-bit and 2-bit Walsh stress. Both `h8_had163_bare_ref` (no `diag(d)`) and `primary_full128_h8had163_k3v2` (full RHT with `diag(d)`) are transparently evaluated in the stress suite.
3. **Exact Streaming Bit-Width & Byte-Packing Accounting (`sink = 0`, ZERO Residual Buffer, `--cpu-selftest` Pure-Q Verified):**
   - **Arm 2, 3, 4, 6a, R5 (`3b K / 2b V`, `sink = 0`):**
     - `K`: `48 B` packed 3-bit codes (`16 x 3 B`) + `1 B` `FP8_E4M3FN` scale = **`49 B/tok/head` (`49/16 = 3.0625 bpw`)**.
     - `V`: `32 B` packed 2-bit codes + `1 B` `FP8_E5M2` scale = **`33 B/tok/head` (`33/16 = 2.0625 bpw`)**.
     - **Combined `KV = 82 B` vs `512 B` BF16 = exact `41/16 = 2.5625 bpw` (`256/41 = 6.243902x`)** (`167,936 B/head` at `L=2048`; `168,838 B/head` at `L=2059`).
   - **Arm 5, 6b (`3b K / 3b V` Near-Lossless Ceiling, `sink = 0`):**
     - `K`: `48 B` packed 3-bit codes + `1 B` `FP8_E4M3FN` scale = **`49 B/tok/head` (`3.0625 bpw`)**.
     - `V`: `48 B` packed 3-bit codes + `1 B` `FP8_E4M3FN` scale = **`49 B/tok/head` (`3.0625 bpw`)**.
     - **Combined `KV = 98 B` vs `512 B` BF16 = exact `49/16 = 3.0625 bpw` (`256/49 = 5.224490x`)** (`200,704 B/head` at `L=2048`; `201,782 B/head` at `L=2059`).

## 2. Locked Experimental Arms (10 Total Across `BF16 Qwen2.5-1.5B` & `SiliQwen 2.0`)

**Phase 1 — `BF16 Qwen2.5-1.5B-Instruct` (`6` arms, loaded once via `SafeTensorsPreReader`, freed to `0 B` VRAM before Phase 2):**
1. `bf16_kv` *(Arm 1 — Reference)*: Uncompressed `BF16` KV cache (`16.0000 bpw`, `1.0000x`, `sink=0`).
2. `s222_blk16_had163_k3v2` *(Arm 2 — S222 Block-16 Had.16.3 Anchor)*: S222's `(H_8 ⊗ Had.16.3) · diag(d) · (I_8 ⊗ H_16)` streaming `3b K / 2b V` + `0-bpw k_bias`-sep, `sink=0` (`2.5625 bpw`, `6.2439x`).
3. `sylv_rht_h128_k3v2` *(Arm 3 — Sylvester `H_128` RHT Baseline)*: `H_128 · diag(d)` streaming `3b K / 2b V` + `0-bpw k_bias`-sep, `sink=0` (`2.5625 bpw`, `6.2439x`).
4. `primary_full128_h8had163_k3v2` *(Arm 4 — PRIMARY)*: **Full-128D `H_8_Had16_3 RHT` = `(H_8 ⊗ I_16) · diag(s) · (I_8 ⊗ Had.16.3) · diag(d)`** streaming `3b K / 2b V` + `0-bpw k_bias`-sep, `sink=0` (`2.5625 bpw`, `6.2439x`).
5. `ceiling_full128_h8had163_k3v3` *(Arm 5 — Near-Lossless Ceiling)*: **Full-128D `H_8_Had16_3 RHT`** streaming `3b K / 3b V` + `0-bpw k_bias`-sep, `sink=0` (`3.0625 bpw`, `5.2245x`).
6. `r5_wrong_inv_decoy_k3v2` *(BF16 R5 Decoy)*: `3b K / 2b V` with `bias_sign = -1.0` (`-RoPE_t(b_k)`) and broken non-orthogonal forward + row-permuted wrong inverse (`2.5625 bpw`, `sink=0`). Rules out silent BF16 fallback.

**Phase 2 — `SiliQwen 2.0` (`4.7304 bpw` Weights + Full-128D `H_8_Had16_3` KV Composition, `4` arms, loaded once after Phase 1 `0 B` teardown):**
7. `slqw_bf16_kv` *(SiliQwen 2.0 Reference)*: `SiliQwen 2.0` (`siliqwen_2.0_u1_mxfp8.slqw`) + uncompressed `BF16` KV cache (`16.0000 bpw`).
8. `slqw_primary_full128_h8had163_k3v2` *(Arm 6a — SiliQwen 2.0 + Arm 4)*: `SiliQwen 2.0` + Full-128D `H_8_Had16_3 RHT` `3b K / 2b V` + `0-bpw k_bias`-sep, `sink=0` (`2.5625 bpw`, `6.2439x`) inside `< 4.0 GiB` VRAM.
9. `slqw_ceiling_full128_h8had163_k3v3` *(Arm 6b — SiliQwen 2.0 + Arm 5)*: `SiliQwen 2.0` + Full-128D `H_8_Had16_3 RHT` `3b K / 3b V` + `0-bpw k_bias`-sep, `sink=0` (`3.0625 bpw`, `5.2245x`) inside `< 4.0 GiB` VRAM.
10. `slqw_r5_wrong_inv_decoy_k3v2` *(Arm 6c — SiliQwen 2.0 R5 Decoy)*: `SiliQwen 2.0` + `3b K / 2b V` wrong-sign/wrong-inverse decoy (`2.5625 bpw`, `sink=0`). Rules out silent BF16 fallback in Phase 2.

## 3. Held-Out Evaluation Suite (`HF_HUB_OFFLINE=1`)

1. **Strict `WT2_cal` Centroid Calibration:** `8` validation sequences (`1024` tokens each, `validation-00000-of-00001.parquet`) used exclusively to calibrate symmetric 8-level (`3-bit`) and 4-level (`2-bit`) Lloyd-Max centroids per arm (16 iters; zero eval peeking).
2. **Long-Context WikiText-2 Test PPL (`L = 2048`):** `16` held-out non-overlapping `2048`-token windows (`32,768` tokens, explicit BOS `151643`) from `wikitext-2-raw-v1/test-00000-of-00001.parquet`.
3. **Needle-in-a-Haystack / Passkey Retrieval (`N = 40` held-out 6-digit passkeys):** `20` items at `L = 1024` + `20` items at `L = 2048`, stratified evenly across `5` depths (`10%, 30%, 50%, 70%, 90%`), via TRUE incremental prefill + live bit-packed `PackedKVCache` greedy decode (`max_new_tokens = 12`), with byte-exact live cache verification at `L = 2048` prefill AND `L = 2059` final.
4. **Held-Out ARC-Challenge (`N = 300`, exact S206/S219/S220/S221/S222 `eval_seed = 206004`):** `acc_norm` and `L_ans` across all `10` arms grouped by **exact sequence length** (`0` right-padding BOS tokens).
5. **Per-Layer `L0..L27` Real K/V SQNR + Dual-Width Walsh & Spike Outlier Stress (`3b K` & `2b V`):**
   - Exact FP64 SQNR (dB) on held-out `WT2_eval` (`4 x 2048 = 8,192` tokens) across ALL `28` layers (`L0..L27`) for `K_full`, `K_signal` (`k_sig`), and `V` (full `t >= 0` and body `t >= 4`).
   - **Dual-Width Adversarial Walsh + Single-Channel Spike Stress Suite** (`512` vectors: `global_walsh_128`, `block_walsh_16`, `real_kv_plus_walsh_outlier`, `coord_spike_128`, `real_kv_plus_spike_outlier`) across `6` operators (`unrot_k3v2_ref`, `sylvester_h128_plain_ref`, `h8_had163_bare_ref`, `s222_blk16_had163_k3v2`, `sylv_rht_h128_k3v2`, `primary_full128_h8had163_k3v2`) at BOTH `3-bit K` (`FP8_E4M3FN` scale) and `2-bit V` (`FP8_E5M2` scale).

## 4. Strict Kill Gates (`KG-1..KG-4`) & Decision Rule

- **`KG-1 (Primary Full-128D `H_8 x Had.16.3` `3bK/2bV` `2.5625 bpw` on BF16):`**
  - `primary_full128_h8had163_k3v2` achieves exact live `bpw == 2.5625` (`6.2439x`) at `L=2048` prefill and `L=2059` final (`sink=0`, ZERO residual).
  - `primary_full128_h8had163_k3v2` achieves `WT2 L=2048 PPL <= 11.85`, `Passkey == 100.0%` (`40/40`), and `ARC-Challenge acc_norm >= 0.425` (`42.5%`).
  - `primary_full128_h8had163_k3v2` strictly beats `s222_blk16_had163_k3v2` on BOTH `WT2 L=2048 PPL` (paired `10,000`-perm sign-flip `p < 0.01`) AND `ARC-Challenge acc_norm` (`primary_arc > s222_blk16_arc`), AND strictly beats `r5_wrong_inv_decoy_k3v2` on `WT2` (`p < 0.01`) and `Passkey` (exact one-sided McNemar `p < 0.01`, with `r5_decoy` `WT2 > 100.0` and `Passkey <= 5.0%`).
- **`KG-2 (Near-Lossless `3bK/3bV` `3.0625 bpw` Ceiling & `SiliQwen 2.0` Full Stack `< 4.0 GiB` VRAM):`**
  - Exact live `bpw == 3.0625` (`5.2245x`) for `ceiling_full128_h8had163_k3v3` and `slqw_ceiling_full128_h8had163_k3v3`, and `2.5625 bpw` (`6.2439x`) for `slqw_primary_full128_h8had163_k3v2` at `L=2048` and `L=2059`.
  - On `BF16`: `ceiling_full128_h8had163_k3v3` achieves `WT2 L=2048 PPL <= 10.75`, `Passkey == 100.0%` (`40/40`), `ARC >= 0.420`, and strictly beats `primary_full128_h8had163_k3v2` on `WT2` (`p < 0.01`).
  - On `SiliQwen 2.0` (Phase-2 peak VRAM `< 4.0 GiB`): `slqw_bf16_kv` anchor `Passkey >= 90.0%`; `slqw_primary_full128_h8had163_k3v2` achieves `WT2 <= 12.50`, `Passkey == 100.0%` (`40/40`), `ARC >= 0.420`, strictly beating `slqw_r5_wrong_inv_decoy_k3v2` on `WT2` (`p < 0.01`) and `Passkey` (McNemar `p < 0.01`, decoy `WT2 > 100.0` and `Passkey <= 5.0%`); `slqw_ceiling_full128_h8had163_k3v3` achieves `WT2 L=2048 PPL <= 11.20`, `Passkey == 100.0%` (`40/40`), `ARC >= 0.425`, strictly beating `slqw_primary_full128_h8had163_k3v2` on `WT2` (`p < 0.01`).
- **`KG-3 (Walsh Stress `>= +5 dB` vs `H_128`, Spike Anti-Collapse Fix vs S222 & Real Parity vs `Sylvester H_128 RHT`):`**
  - On **Walsh stress** (composite across `global_walsh_128`, `block_walsh_16`, `real_kv_plus_walsh_outlier`): `primary_full128_h8had163_k3v2` beats plain `sylvester_h128_plain_ref` by `>= +5.0 dB` on `3-bit K` composite AND by `>= +5.0 dB` on `2-bit V` composite.
  - On **Single-channel spike stress** (`coord_spike_128`): `primary_full128_h8had163_k3v2` beats `s222_blk16_had163_k3v2` by `>= +5.0 dB` on `3-bit K` AND by `>= +5.0 dB` on `2-bit V` (verifying flat `crest = 1.000` fix over S222's `crest = 3.000`).
  - On **real held-out benchmarks**: `primary_full128_h8had163_k3v2` matches `sylv_rht_h128_k3v2` within `<= +0.15` `WT2 L=2048` PPL AND within `<= 2.5 pp` (`pk_primary >= pk_sylv_rht - 0.025`) on Passkey.
- **`KG-4 (VRAM / Live NVML / Clean Teardown / Hardened Hygiene):`**
  - Overall peak VRAM `< 6.5 GiB` on RTX 3080, `backprop_bytes == 0`.
  - Post-`__exit__` live NVML telemetry (`nvml_samples >= 10`, `nvml_hz >= 50.0`, `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`, exact uncontrollable-variables disclaimer, formula consistency verified).
  - Clean VRAM teardown (`cuda_alloc_after_phase1_bytes == 0`, `cuda_alloc_after_bytes == 0`), plus full `AUDIT-S220-R1` hardened AST/text/ELF/symlink/pycache hygiene.
- **Verdict Rule:**
  - `PROMOTE_TO_STAGE2`: `KG-1 and KG-2 and KG-3 and KG-4` (`overall_pass = true`).
  - `PARTIAL_UNLOCK`: `KG-4` and (`primary_wt2_ppl < s222_blk16_wt2_ppl - 0.15` or `ceiling_wt2_ppl <= 10.75`) and `primary_passkey_acc >= 0.95` and NOT all four pass (`overall_pass = false`).
  - `FALSIFIED`: Otherwise (`overall_pass = false`).

## 5. Verification Scope (`gate_verification_scope`)

- `--check` deterministically re-derives `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` from `PREREGISTRATION.md` + `paired_outcomes.json` in pure stdlib (`3x -I` bit-identical SHA-256), validates schema/anchors/`ARM_CONFIG_TABLE`/all-arm `quant_calls`/live `L=2048` & `L=2059` bytes/raw vectors/SQNR/Walsh+Spike stress/NVML formulas with strict non-bool typing, proves exact pure-Q RoPE linearity, exact `128D` integer orthogonality + flat `±1` entry check (`spike crest = 1.0`) for `H_8_Had16_3` & `H_8_Had16_3 RHT` alongside S222 `Had.16.3 * D * H_16` orthogonality (`spike crest = 3.0`), exact `3b/2b` (`41/16`) & `3b/3b` (`49/16`) bit-packing byte arithmetic, McNemar + `10,000`-perm paired statistics, `KG-1..KG-4`, and compound-AST + recursive/ELF directory hygiene.
- Live GPU calibration, 28-layer (`L0..L27`) real K/V SQNR, dual-width Walsh & spike stress SQNR, `WT2` (`L = 2048`) NLL, incremental live-cache Passkey retrieval, exact-length `ARC-Challenge` (`N = 300`), peak VRAM, `0 B` teardown, and live NVML telemetry are immutable live-GPU measurements recorded in `paired_outcomes.json`.

## 6. Machine-Readable Locked Configuration

```json
{
  "arms": {
    "all": [
      "bf16_kv",
      "s222_blk16_had163_k3v2",
      "sylv_rht_h128_k3v2",
      "primary_full128_h8had163_k3v2",
      "ceiling_full128_h8had163_k3v3",
      "r5_wrong_inv_decoy_k3v2",
      "slqw_bf16_kv",
      "slqw_primary_full128_h8had163_k3v2",
      "slqw_ceiling_full128_h8had163_k3v3",
      "slqw_r5_wrong_inv_decoy_k3v2"
    ],
    "bf16_phase": [
      "bf16_kv",
      "s222_blk16_had163_k3v2",
      "sylv_rht_h128_k3v2",
      "primary_full128_h8had163_k3v2",
      "ceiling_full128_h8had163_k3v3",
      "r5_wrong_inv_decoy_k3v2"
    ],
    "slqw_phase": [
      "slqw_bf16_kv",
      "slqw_primary_full128_h8had163_k3v2",
      "slqw_ceiling_full128_h8had163_k3v3",
      "slqw_r5_wrong_inv_decoy_k3v2"
    ]
  },
  "benchmarks": {
    "arc_challenge": {
      "dataset": "allenai/ai2_arc",
      "dataset_revision": "210d026faf9955653af8916fad021475a3f00453",
      "eval_items": 300,
      "eval_seed": 206004,
      "exact_length_batching": true,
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
  "experiment": "EXP-Q105f",
  "immutable_anchors": {
    "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
    "explicit_bos_token_id": 151643,
    "nvml_min_hz": 50.0,
    "nvml_min_samples": 10,
    "require_slqw_exact_dequant": true,
    "require_true_bit_packing": true,
    "require_zero_backprop": true,
    "s222_bf16_ref_wt2_ppl": 10.303,
    "s222_blk16_had163_arc": 0.39,
    "s222_blk16_had163_wt2_ppl": 12.251,
    "s222_sylv_rht_arc": 0.4467,
    "s222_sylv_rht_wt2_ppl": 11.819,
    "slqw_base_bpw": 4.7304,
    "slqw_rot_mode": 1
  },
  "kill_gates": {
    "KG-1": {
      "exact_primary_bpw": 2.5625,
      "exact_primary_compression": 6.24390243902439,
      "max_primary_wt2_ppl": 11.85,
      "max_r5_decoy_passkey_acc": 0.05,
      "min_primary_arc_acc_norm": 0.425,
      "min_primary_passkey_acc": 1.0,
      "min_r5_decoy_wt2_ppl": 100.0,
      "n_perm": 10000,
      "p_threshold": 0.01,
      "perm_seed_base": 223900
    },
    "KG-2": {
      "exact_ceiling_bpw": 3.0625,
      "exact_ceiling_compression": 5.224489795918367,
      "max_bf16_ceiling_wt2_ppl": 10.75,
      "max_r5_decoy_passkey_acc": 0.05,
      "max_slqw_ceiling_wt2_ppl": 11.2,
      "max_slqw_primary_wt2_ppl": 12.5,
      "max_slqw_vram_gib": 4.0,
      "min_bf16_ceiling_arc_acc_norm": 0.42,
      "min_bf16_ceiling_passkey_acc": 1.0,
      "min_r5_decoy_wt2_ppl": 100.0,
      "min_slqw_bf16_passkey_anchor": 0.9,
      "min_slqw_ceiling_arc_acc_norm": 0.425,
      "min_slqw_ceiling_passkey_acc": 1.0,
      "min_slqw_primary_arc_acc_norm": 0.42,
      "min_slqw_primary_passkey_acc": 1.0,
      "p_threshold": 0.01
    },
    "KG-3": {
      "max_full128_vs_sylv_pk_drop": 0.025,
      "max_full128_vs_sylv_wt2_delta": 0.15,
      "min_k3_comp_gain_vs_sylv_h128_db": 5.0,
      "min_k3_spike_gain_vs_s222_db": 5.0,
      "min_v2_comp_gain_vs_sylv_h128_db": 5.0,
      "min_v2_spike_gain_vs_s222_db": 5.0
    },
    "KG-4": {
      "max_vram_gib": 6.5,
      "require_nvml_telemetry": true,
      "require_zero_post_teardown_alloc": true
    }
  },
  "kv_quant_config": {
    "bf16_bytes_per_head_vec": 256,
    "ceiling_kv_bpw": 3.0625,
    "ceiling_kv_bytes_per_head_tok": 98,
    "d_seed_base": 219100,
    "k3_bytes_per_head_vec": 49,
    "k3_scale_format": "float8_e4m3fn",
    "k_bias_extra_bpw": 0.0,
    "k_group_size": 128,
    "lloyd_max_2b_init": [
      -1.5104176,
      -0.45278,
      0.45278,
      1.5104176
    ],
    "lloyd_max_3b_init": [
      -2.1519927,
      -1.3439093,
      -0.7560053,
      -0.2450942,
      0.2450942,
      0.7560053,
      1.3439093,
      2.1519927
    ],
    "lloyd_max_iters": 16,
    "opt_scale_iters": 2,
    "primary_kv_bpw": 2.5625,
    "primary_kv_bytes_per_head_tok": 82,
    "r5_seed": 223777,
    "ref_context_len": 2048,
    "ref_decode_appends": 11,
    "s_seed_base": 223100,
    "scale_bits": 8,
    "stress_n": 512,
    "stress_real_spike_alpha": 10.0,
    "stress_real_walsh_alpha": 2.0,
    "stress_seed": 223601,
    "v2_bytes_per_head_vec": 33,
    "v2_scale_format": "float8_e5m2",
    "v3_bytes_per_head_vec": 49,
    "v3_scale_format": "float8_e4m3fn",
    "v_group_size": 128
  },
  "model": "Qwen/Qwen2.5-1.5B-Instruct",
  "model_snapshot": "989aa7980e4cf806f80c7fef2b1adb7bc71aa306",
  "safetensors_bytes": 3087467144,
  "safetensors_header_sha256": "eac4d0168b061b8290204e7b5fffebb8a9fc122137656d41bb60d24b95706948",
  "schema": "aletheia.prereg.w26.s223_kv_full128_had16.v1",
  "siliqwen2_slqw_bytes": 912714688,
  "siliqwen2_slqw_filename": "siliqwen_2.0_u1_mxfp8.slqw",
  "siliqwen2_slqw_sha256": "b3746ebdf3a2bc6849373938b5a1e354e10d192b60a210deb95838d3ef3a0564",
  "title": "Track S223 (EXP-Q105f / S222 SOP-22 Full-128D Unlock): H_8_Had16_3 = (H_8 kron I_16) . diag(s) . (I_8 kron Had.16.3) Full-128D Orthogonal RHT (3bK/2bV 2.5625 bpw & 3bK/3bV 3.0625 bpw) on Qwen2.5-1.5B & SiliQwen 2.0",
  "track": "S223"
}
```
