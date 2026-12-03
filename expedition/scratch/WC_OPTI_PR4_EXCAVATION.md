# Deep Excavation Report: `Foundation-0/wc-opti` PR `#4` (`analysis/r04-rotation-sensitivity`) & Round 05 Convergence Map

- **Scout:** `@scout-wc-opti-pr4` (`profiles/scout.md`, strictly read-only on GitHub & `$HOME/Projects/wc-opti`, CPU-only `CUDA_VISIBLE_DEVICES=""`, `0` weight pulls, `0` Modal spend, `0` non-ZDR calls)
- **Repository Privacy Verified:** `Foundation-0/wc-opti` (`isPrivate: true`, `defaultBranchRef: main`)
- **PR URL:** `https://github.com/Foundation-0/wc-opti/pull/4`
- **Novelty Classification (`Law 4`):** `N0` (read-only PR/branch/code excavation, isolated CPU verification on PR `#4` + merge test with `main@ec0ba764ecfa`, statistical/precision audit of Round 04 Arm C, and `SOP-19`/`SOP-22` Round 05 convergence synthesis)

---

## 1. PR `#4` Metadata, Repository Topology & Merge Hygiene (`SOP-9`, `SOP-18`)

| Field | Verified Value |
|---|---|
| PR Number & State | `#4` (`OPEN`, created `2026-12-03T18:05:03Z`, relates to Issue `#2`) |
| Title | `Measure the U64 rotation increment at fixed quarter-power ZCA` |
| PR Author | `43therean` (`aetherean`) |
| Head Branch & OID | `analysis/r04-rotation-sensitivity` @ `24b67c5eb3169890eedb2a633028c27b595f5388` |
| PR Base OID vs Live `main` | PR base `f2e79f536443d2a2bd2cba33866b2535844c2feb` (`1` commit behind `main` @ `ec0ba764ecfa1a9c3e8c76c5e26b0d9b563c95de`) |
| Commit Metadata | `24b67c5` (`Isolate rotation effects at fixed quarter-power preconditioning`, author `ahraz`, co-author `Qualia`) |
| Changed Files & Diff Stats | `1` file added (`scripts/paired_round04_rotation.py`, `+51 / -0` lines, `57`-line git diff, `0` edits to `experiments/round_01..04/`) |
| Branches / PRs / Issues Inventory | `2` branches (`main`, `analysis/r04-rotation-sensitivity`); `1` PR (`#4` open, `0` closed); `3` open issues (`#1`, `#2`, `#3`) |
| Reviews / Comments / Checks | `0` reviews, `0` PR comments, `statusCheckRollup = []` |
| Mergeability | GitHub `mergeable = MERGEABLE`, `mergeStateStatus = CLEAN`; local isolated `git merge` onto `main@ec0ba764ecfa` succeeded cleanly via `ort` (`0` conflicts) |

---

## 2. Code Walkthrough, Verified Outputs & Isolated CPU Execution

### 2.1 What `scripts/paired_round04_rotation.py` Does
- Reads `$HOME/Projects/wc-opti/experiments/round_04_h4had16_bw16_nvfp4/results.json` (`arm_c` block) using `json.loads(..., parse_float=Decimal)` for exact decimal pairing.
- Validates per model (`gemma4_31b`, `qwen3_14b`):
  1. `rec['n_test_prompts'] == arm['test_prompt_count']` (`8`).
  2. Exact `12`-projection grid `{L{layer}_{down,gate,o,q}_proj}` matching `rec['projection_count']`.
  3. Consistency between the `12`-projection Decimal mean and stored `summary[key][codec]['mean_rel_out_l2']` within `UNIT = Decimal('0.000001')` for both `CANDIDATE = 'w_white_zca64_opt_u64'` and `CONTROL = 'w_white_zca64_opt'`.
- Computes paired projection deltas `delta[p] = candidate[p] - control[p]` (`< 0` favorable), counts `improved / tied / worse`, computes `mean_delta`, `median_delta`, leave-one-layer-out mean range (`omit_one_layer_min`, `omit_one_layer_max`), `worst_projection`, and `worst_delta`, writing CSV formatted to `.7f` on `stdout`.

### 2.2 Replayed CSV Output (`3x -I -B` Bit-Identical in Isolated Clone)
Identical output across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`:

```csv
model,codec,n,improved,tied,worse,mean_delta,median_delta,omit_one_layer_min,omit_one_layer_max,worst_projection,worst_delta
gemma4_31b,nvfp4_g16,12,9,0,3,-0.0007429,-0.0001585,-0.0012101,-0.0003398,L30_o_proj,0.0005340
gemma4_31b,nvfp4_g64,12,11,0,1,-0.0033547,-0.0028795,-0.0039915,-0.0026649,L2_o_proj,0.0003410
qwen3_14b,nvfp4_g16,12,9,0,3,0.0001952,-0.0001540,-0.0003046,0.0005301,L2_gate_proj,0.0181860
qwen3_14b,nvfp4_g64,12,11,0,1,-0.0037382,-0.0028655,-0.0041831,-0.0031994,L2_gate_proj,0.0180080
```

### 2.3 Isolated CPU Verification Matrix (PR `#4` Merged onto `main@ec0ba764ecfa`)
All checks ran inside the isolated temporary clone `$HOME/.cache/aletheia-snaps/wc_opti_pr4/repo` (`CUDA_VISIBLE_DEVICES=""`, `nice -n 10`, `0` local GPU, `0` edits to `$HOME/Projects/wc-opti`):
- `python3 -I -B scripts/paired_round04_rotation.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **3/3 BIT-IDENTICAL** (`diff -u` empty).
- `python3 -I -B experiments/round_04_h4had16_bw16_nvfp4/verify.py`: **PASS** (`engineering_integrity_passed: true`, `3/7 PROMOTE`, `4/7 FALSIFIED`, `0.0509 s`, `25.97 MiB` RSS).
- `python3 -I -B experiments/round_04_h4had16_bw16_nvfp4/test_round4.py`: **PASS** (`10/10 OK` in `1.104 s`, on merged `main@ec0ba764ecfa`).
- `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B -m pytest -q -p no:cacheprovider tests`: **PASS** (`22/22 passed` in `2.98 s` post-merge; `2.98 s` / `3.14 s` pre-merge).
- `python3 -I -B scripts/check_submission_readiness.py --repo ...`: **PASS** (`status=PASS`, `files=78`, `total_bytes=1690306`, `manifests=2`, `errors=0`).
- `aletheia audit-check .../scripts/paired_round04_rotation.py --safety-scan --include-host-hygiene --strict-ancestors`: **PASS** (`0` leaks, `0` safety findings, `0` CRLF, `0` bare `assert`s).

---

## 3. Deep Audit Findings: Subtle Bugs, Numerical Traps & Structural Diagnostics

### 3.1 Code & Numerical Findings in PR `#4` (`scripts/paired_round04_rotation.py`)
1. **`out_sqnr_db` Metric Polarity Flip Hidden by `rel_out_l2`-Only Output:**
   PR `#4` tracks only `rel_out_l2`. Re-computing paired `out_sqnr_db` deltas (`w_white_zca64_opt_u64 - w_white_zca64_opt`) from `results.json` exposes a major asymmetry on `qwen3_14b`:
   - `qwen3_14b nvfp4_g16`: **`mean ΔSQNR = -0.6788 dB`** (`median +0.0278 dB`, `9/12` positive), driven by `L2_gate_proj` plunging **`-10.2142 dB`** (`41.8150 -> 31.6007 dB`, `3.24x` L2 surge from `0.008114 -> 0.026300`).
   - `qwen3_14b nvfp4_g64`: despite `11/12` L2 wins (`mean ΔL2 = -0.0037382`), **`mean ΔSQNR = -0.0167 dB`** (`median +0.3405 dB`) because `L2_gate_proj` plunges **`-8.1547 dB`** (`38.7366 -> 30.5819 dB`).
   - `gemma4_31b`: strictly positive on both codecs (`nvfp4_g16`: **`+0.2820 dB`** mean / `+0.0349 dB` median, `9/12`; `nvfp4_g64`: **`+0.8505 dB`** mean / `+0.4805 dB` median, `11/12`; worst `L2_o_proj` `-0.1255 / -0.1651 dB`).
2. **`L2` Dipole Masked by Layer-Level Omission (`omit_one_layer_min/max`):**
   Omitting entire layers (`4` projections at once) cancels opposite-sign effects inside `qwen3_14b L2`:
   - `L2_down_proj` (`median_act_kappa64 = 379,429,931.69`) is `qwen3_14b`'s **largest `U_64` gain** (`-0.012820` `g16`, `-0.033119` `g64`), rescuing unrotated `w_white_zca64_opt` (`0.076925 / 0.103125`, which actually trailed `identity` `0.071290 / 0.088238`), while pure `u64` wins `#1` (`0.053906 / 0.059976`).
   - `L2_gate_proj` (`median_act_kappa64 = 164.04`) is `qwen3_14b`'s **single catastrophic regression** (`+0.018186` `g16`, `+0.018008` `g64`), where ANY block rotation (`block_h16`: `0.025517`, `u64`: `0.027864`, `w_white_zca64_opt_u64`: `0.026300` on `g16`) more than doubles error vs `identity` (`0.013010`) and `w_white_zca64_opt` (`0.008114`).
   - Omitting only `L2_gate_proj` (`11/12` remaining) yields **`mean ΔL2 = -0.0014404`** on `qwen3_14b nvfp4_g16` and **`-0.0057151`** on `nvfp4_g64`.
3. **Omission of `w_white_diag_half_u64` (`diag(Σ)^{1/4} + U_64`) & `block_h16` Comparators:**
   - Zero-overhead `w_white_diag_half_u64` beats `w_white_zca64_opt` on `qwen3_14b` (`-0.0005035` `g16`, `-0.0044569` `g64`, winning `#1` overall) and scores `0.012803` (`g16`) / `0.015387` (`g64`) on `L2_gate_proj` — avoiding `w_white_zca64_opt_u64`'s `3.24x` spike (note in `infra/modal_round4_h200.py:915,933`, diagonal whitening uses `1e-4 * mean` ridge vs `1e-3 * evals.mean` on ZCA-64).
   - Against `block_h16` (`G6`'s baseline), `w_white_zca64_opt_u64` wins **`12/12`** on `gemma4_31b` (`-0.0186758` `g16`, `-0.0205635` `g64`) and **`10/12`** on `qwen3_14b` (`-0.0063748` `g16`, `-0.0067073` `g64`; failing only on `L2_down_proj` and `L2_gate_proj`).
4. **Decimal Rounding, Robustness & Repo-Style Minor Traps:**
   - `format(v, '.7f')` rounds both `mean_delta` (`÷ 12`, repeating) and `omit_one_layer_min/max` (`÷ 8`, exact only at `<= 9` decimals, e.g. `-0.000304625 -> -0.0003046` via `ROUND_HALF_EVEN`), introducing `<= 5e-8` rounding display drift.
   - Verified `max |mean(proj_values) - summary['mean_rel_out_l2']| = 5e-7 <= UNIT (1e-6)` across all `12` Arm C methods; `verify.py:543` uses looser `abs_tol = 2e-5`.
   - Unlike `verify.py`, `paired_round04_rotation.py` calls bare `json.loads` (no duplicate-key/`NaN`/`Inf`/`-0.0`/CRLF guard), assumes `len(layers) > 1` (`rem` generator in `mean()`), assumes non-empty `models` (`rows[0]`), omits `# SPDX-License-Identifier: Apache-2.0` header used by sibling `scripts/`, and has no dedicated unit test in `tests/`.
   - **Zero `round_01..04/` overlap:** PR `#4` does not touch `experiments/round_01..04/`, leaving all sealed artifacts and Round 04's `ec0ba764ecfa` audit fixes intact.

### 3.2 Underlying Round 04 Traps Confirmed Relevant for Round 05 (`eval_arm_c_projection` & `G1..G7`)
- **Shared Test-Prompt Dependence:** As PR `#4` notes, all `12` projections per model share the same `8` test prompts (`1,024` tokens), so projection-level counts (`9/12`, `11/12`) are paired descriptive checks, not independent CIs.
- **FP32 vs BF16 Mismatch & `g16` Scale Dilution:** In `infra/modal_round4_h200.py`, `G3` failed both `U_64/GSR-64` bandwidth (`0.8699x < 1.25x` standalone HBM-bound) and `triton_vs_dense_f32_max_abs = 0.015526 > 1e-5` (BF16 Triton kernel vs FP32 cuBLAS), while `G1` failed on `NVFP4_g16` micro-block dilution (`-0.048..-0.093 dB` for `U_64`).
- **Sequential Kernel Timing Exposure:** Round 04 Arm A kernel microbenchmarks timed kernels sequentially (`>= 2.2 s` steady NVML windows), leaving cross-kernel thermal/boost drift uncancelled (`P393` `ABBA` / `Thue-Morse` co-timing target).

---

## 4. `SOP-19` & `SOP-22` Convergence Map: PR `#4` × Round 03 × Round 04 × `EXP-SIGMA-QUARTER` × `P393/P396/P399` -> Round 05

### 4.1 Offline `SOP-19` & `SOP-22` Gate Receipts
- **`portal_ingest_interpose.py` (`7` pillars, `epistemic_rag.sqlite`):** Hit `3/7` pillars (`optimization_quantization` score `3`, `architecture_silicon` score `1`, `physical_engineering` score `1`), surfacing exact verified companions `track-s72b-two-level-saddle-point-lean4` (`ppr_score_q=17099/1000000`), `track-s104-kronecker-factored-embeddings-and-triple-gate`, `track-s73`, `Moissanite-Labs/silikernels`, and `Moissanite-Labs/holosphere`.
- **`forward_unlock_explorer.py --live-wave22`:** Self-test (`13/13` R5 killed, `0` float constants, `0` `ast.Div`, `0` bare `assert`s) and live expansion (`1,065` cards, `623` paths across `U-1..U-5`).

### 4.2 Exact Round 05 Convergence Stack & Compositional Multiplication (`U-1..U-5`)

| Unlocked Component | Exact Anchor & Verified Result | Round 05 Action & Compositional Synergy (`U-1`) |
|---|---|---|
| **1. Calibration-Frozen Selector (`PR #4` × `EXP-SIGMA-QUARTER`)** | PR `#4` proves `qwen3_14b L2_gate_proj` alone drives `G6`'s `+0.00020` miss (`+0.018186` L2, `-10.2142 dB`); `EXP-SIGMA-QUARTER` (`PREREGISTRATION.md`, `Spec.lean`) proves `Phi(Sigma^{1/4}) < Phi(I) <= Phi(Sigma^{1/2})`, weight-aware `D^* ∝ Sigma^{1/4} |W|^{-1/2}` (`H-A1`), and `Had.16.3` (`g16`) vs `U_64` (`g64`) block-commensurability (`H-B2`, `H-B3` scale cancellation). | Evaluate `{Identity, Sigma^{1/4}+Id, diag^{1/4}+U_64, Sigma^{1/4}+Had.16.3, Sigma^{1/4}+U_64, D^*}` strictly on `16` **calibration** prompts (`X_cal`), **freeze** the per-shape/per-layer policy (`L2_gate_proj` excludes rotation), and test on untouched prompts (`U-2` / `U-3`). Offline pair selector improves `qwen3_14b` L2 `0.0586 -> 0.0571` (`g16`, `-12.2%` vs `Block-H16`) and `0.0653 -> 0.0638` (`g64`, `-11.4%`). |
| **2. E2E NVFP4 Systems Stack (`Round 03` × `Round 04` Arm D)** | Round 03: **`2.4836x`** `8192x1` NVFP4 (`3,443.67` vs `1,386.55` tok/s, **`-52.82%`** J/step), **`16384x1` `<80 GiB` / `<48 GiB` unlock** (`68.270 GiB` full stack, `46.297 GiB` Tier-0, vs `125.992 GiB` BF16 OOM), **`57.222x`** `24L` (`77.794 ms`), **`5.6567x`** `16T` Rayon (`2.01–2.52 M tok/s`). Round 04 Arm D: **`8/8`** `mxfp8` row-0/`K=1152` `Δ=0.0`, **`37.473x`** independent-cache steady `24L` (`77.766 ms`, `239.926 tok/J`). | Fuse `U_64` / `Had.16.3` + `Sigma^{1/4}` inline into `frozen_bank_k128` NVFP4/MXFP8 quant/dequant epilogue (`U-1`), eliminating the `462 MB` standalone HBM round-trip that bottlenecked Round 04 `G3` (`0.8699x` vs cuBLAS dense GEMM) and matching Hopper's `206 FLOPs/B` ridge point. Also test `BW_16^int` (`+0.0535..+0.0644 dB` at `10.13..14.20σ`, `0.000 dB` `Q_16` invariance) vs `NVFP4_g16` (`+1.50..+1.61 dB` clipped) in fused lookup/decode. |
| **3. `P393` Co-Timed `ABBA` / `Thue-Morse` Harness** | `EXP-P393` proved sequential `A-then-B` fails (`21.9%` null / `27.4%` winner inversion), `ABBA` cancels linear thermal drift (`0/1` residual), and 8-slot `Thue-Morse` (`ABBABAAB`) cancels quadratic drift (`0/1` residual). | Replace Round 04's sequential Arm A/Arm D kernel microbench loops with **co-timed `ABBA` / 8-slot `Thue-Morse`** interleaving (`U-1`), and add a true FP32-output Triton kernel before re-testing `G3`'s `<= 1e-5` FP32 parity gate. |
| **4. `P396` `192D = 3 × 64` Operator & `Tree-MSA` Parity** | `EXP-P396` certified `M_192 = I_3 ⊗ (H_4 ⊗ Had.16.3)` (`0` padding vs `H_256`'s `33.3%` overhead, `0.0` bit-exact BF16 orthogonality, `2x` tighter Walsh coherence `<= 32`). | Directly supports `head_dim = 192` / `3 * 64` projections (`U-2`) inside `U_64` Triton kernels with zero padding waste; pair with FlexAttention/block-mask tree attention to close Round 03's `P3` `Qwen3-4B` `36L` BF16 `max|Δlogp| = 0.2130` gap (`<= 5e-4`). |
| **5. `P399` `TangentOnly` & `donated_buffer=False`** | `P399` (`SBM`, `MIT`) introduces `TangentOnlyLinear`/`Conv2d` (`~50%` forward-AD GEMM cut), Hopper `fa3_jvp.py` dual Triton kernels, and `torch._functorch.config.donated_buffer = False` for `torch.compile` + `retain_graph=True`. | Transfer `donated_buffer = False` stability fix and `TangentOnly` dual-GEMM elimination (`U-1`) to `wc-opti` `torch.compile` paths on `PyTorch 2.11`. |

### 4.3 Explicit Law-5 Obstructions (`NO_FORCED_BRIDGE`) & Ranked Round 05 Stage-1 Kill Gates
- **`NO_FORCED_BRIDGE` Walls:**
  - `P396` `CISPO` / `GRPO` dead-zone objective & `PE-10` Muon (`[10^-5, 1]`) belong to RL policy optimization (`wc-spec`), **NOT** `wc-opti`'s `FrozenBank` / `P2a` / `SFT` parity tracks (`loss_rel_diff <= 0.5%`, `batch_digests = exact`).
  - `P393` `CGLS` Krylov & `P395` / `BW_16` lattice geometry do **NOT** bridge to `S102` connectomes or `OptiFab` physical solvers without an explicit shared operator.
- **Ranked Round 05 Stage-1 Falsification Gates (`U-1..U-5`, pure-$\mathbb{Q}$ priority order):**
  1. **Gate `R5-1` (Cal-Frozen `Sigma^{1/4} × {Had.16.3, U_64}` Policy):** **KILL IF** calibration-frozen per-projection selector fails to beat `Block-H16`, `U_64`, AND `Sigma^{1/4}` alone on held-out `NVFP4_g16` and `NVFP4_g64` across `2/2` models (`Qwen3-14B` + `Gemma-4-31B-it`) without regressing `L2_gate_proj`.
  2. **Gate `R5-2` (Epilogue-Fused `U_64` Quant/Dequant):** **KILL IF** fusing `U_64` + `Sigma^{1/4}` inside `frozen_bank_k128` fails `>= 1.25x` co-timed `Thue-Morse` speedup over unfused `Sigma^{1/4} + GSR-64` or exceeds `<= 2e-2` BF16 / `<= 1e-5` FP32 parity.
  3. **Gate `R5-3` (`Had.16.3` Sub-Gaussian vs `U_64` `g16`/`g64` Crossover):** **KILL IF** `Sigma^{1/4} + Had.16.3` fails to beat `Sigma^{1/4} + U_64` on intra-block-dominated `NVFP4_g16` sub-Gaussian blocks while `Sigma^{1/4} + U_64` fails on inter-block-heterogeneous blocks (`H-B2`/`H-B3`).
  4. **Gate `R5-4` (`ABBA`/`Thue-Morse` Co-Timed NVML Re-Benchmark):** **KILL IF** `8`-slot `Thue-Morse` (`ABBABAAB`) shows `> 1%` drift residual or fails `sample_count >= 35` (`poll_fail == 0`, `thr_fail == 0`).
  5. **Gate `R5-5` (PR `#4` Hardening Follow-Up):** Before or alongside merging PR `#4`, add `out_sqnr_db` + `w_white_diag_half_u64` columns, `len(layers) > 1` guard, `# SPDX-License-Identifier: Apache-2.0` header, and a `tests/` regression check.

---

## 5. Mandatory Energy Disclaimer & Cleanup Receipt
> *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*

- Temporary clone `$HOME/.cache/aletheia-snaps/wc_opti_pr4/` targeted for immediate removal (`SNAP_GONE=1`).
- `$HOME/Projects/wc-opti` and GitHub `Foundation-0/wc-opti` remained **100% read-only** throughout excavation.
