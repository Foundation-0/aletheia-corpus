# Brief: opti-r4-h4had16-llm (`Foundation-0/wc-opti` Round 04 — `(1/2) H_4 ⊗ Had.16.3` + `BW_16^int` + `W_white` on Real `14B–31B` Weights & NVFP4 + `mxfp8` Backlog)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.

## Goal & Scientific Hypothesis (7-Pillar Exact-Operator Convergence on Live `1x H200`)
Our verified exact-math breakthroughs (`studies/p387_bw16_had16` [58 Lean thms, R3 `PASS 0|0|0`], `studies/p387_h4_had16_lift` [102 Lean thms, R2 `PASS 0|0|2`], and `EXP-TI-SCALE-01` [R2 `PASS`]) proved synthetically & formally that:
1. **`U_64 = (1/2) H_4 ⊗ Had.16.3`** (`BF16 ortho=0.0`, non-involutive → exact inverse `U_64^T`, `2x` tighter Walsh cross-coherence `<=8`) closes `98.085%` of `Had.16.3 -> GSR-64` 4-bit outlier SQNR and cuts covariance spectral drift `-9.5%` to `-65.4%`, avoiding the 3-tier obstruction of `H_64 = (1/8)(H_4 ⊗ H_16)`.
2. **`BW_16^int = 2D_16 + RM(1,4)`** is an index-2 sublattice of `2Z^16 + RM(1,4)` (`128x` density, `4,320` vs `32` kissing) with **`Q_16 = (1/4) H_16` as an exact automorphism** (while `2Z^16 + RM(1,4)` breaks `Q_16` symmetry!).
3. **`W_white`** closed `90.85%` cross-family gauge gap across `Qwen3-14B` <-> `Gemma-4-26B-A4B-it` <-> `Gemma-4-31B-it`.

Now test all three on **REAL frontier LLM weights & real NVFP4 (`FP4 E2M1`) / INT4 quantization + CUDA/Triton throughput** on Modal `1x H200` (`$0` model re-download — `Qwen3-14B`, `gemma-4-26B-A4B-it`, `gemma-4-31B-it` are already cached on Modal Volume `wc-spec-scale-cache`!), PLUS close `wc-opti` R03's `mxfp8` row-0/`K=1152` & steady-window NVML P2 backlog!

## Execution Plan (`Foundation-0/wc-opti/experiments/round_04_h4had16_bw16_nvfp4/`)
1. **Inspect `wc-opti` Round 03 structure & `studies/p387_*` exact operators** (`<=120L` slices via `rg -n`; NEVER modify `experiments/round_01..03/`!). Verify `isPrivate == true` on `Foundation-0/wc-opti`.
2. **Preregister FIRST (`PREREGISTRATION.md`, SHA-256 locked BEFORE any GPU run!):**
   Define explicit quantitative kill gates (`G1..G7`), matched nulls, and R5 negative controls across 4 arms:
   - **Arm A (Real `14B/26B/31B` Weight Rotation × NVFP4 `E2M1` [block-16 & block-64] & INT4):**
     On deterministic stratified layers (early/mid/late `q/k/v/o_proj` & `gate/up/down_proj`) of `Qwen3-14B`, `gemma-4-26B-A4B-it`, and `gemma-4-31B-it`, benchmark **7 operators**: `Identity`, `Block-H4`, `Block-H16`, `Block-H64 = (1/8)(H_4 ⊗ H_16)`, `Had.16.3`, **`U_64 = (1/2) H_4 ⊗ Had.16.3` (`U^T` inverse)**, and Haar `GSR-64` ceiling, PLUS **R5 Bug-Trap (`U` instead of `U^T` inverse — MUST fail dramatically!)** & **Channel-Shuffled Null**.
     Measure exact: SQNR (dB), relative Frobenius error, covariance spectral drift `||ΔΣ||_2 / ||Σ||_2`, `cr_peak`, kurtosis, BF16 ortho roundtrip error, and **real H200 GPU throughput (ms & GB/s)** comparing fused Kronecker `(1/2) H_4 ⊗ Had.16.3` vs `Block-H16` vs `Block-H64` vs dense `GSR-64`!
   - **Arm B (`BW_16^int` vs `2Z^16+RM(1,4)` vs `NVFP4` Lattice Quantization on Real Weights + `Q_16` Automorphism Test):**
     Exact nearest-lattice-point quantization on normalized 16-blocks of real `Qwen3-14B` & `Gemma-4-31B` weights: prove on real weights whether `BW_16^int = 2D_16 + RM(1,4)` beats `2Z^16 + RM(1,4)` and verify exact `Q_16 = (1/4) H_16` automorphism invariance (`SQNR(W) == SQNR(Q_16 W)` to FP precision on `BW_16^int`, broken on `2Z^16 + RM(1,4)`)!
   - **Arm C (`W_white` ⊗ `U_64` Activation-Aware Layer-Output Test):**
     Run real calibration prompts through sampled layers of `Qwen3-14B` & `Gemma-4-31B` (`H200`, `BF16` reference) and test whether composing exact `W_white` scaling + `U_64` rotation reduces real layer-output MSE `||W_q x - W x||_F / ||W x||_F` under NVFP4 vs `U_64` alone, `W_white` alone, and `Block-H16` (honestly record `PROMOTE` or `FALSIFIED`!).
   - **Arm D (`mxfp8` Row-0 / `K=1152` & Steady-Window NVML Backlog Closure):**
     Benchmark `mxfp8` row-0 & `K=1152` kernel accuracy/speed + steady-window NVML energy (`nvml_avg_power_w`, `tok/J`) on the same H200 session!
3. **Local CPU Preflight FIRST (`0` local GPU!):**
   - Build clean Modal harness + standalone offline `verify.py` (strict JSON parsing, `type(x) is int`, zero bare `assert`s, `r4=1/1`, `>=15` R5 adversarial controls, `3x -I -B` bit-identical, single-thread BLAS, RSS/wall to `stderr`).
   - Run `--cpu-selftest` locally on synthetic/small weights and verify `0` bugs before launching Modal.
4. **Single Clean Modal `1x H200` Run (Hard Cost Cap: `$2.50` / `<=25 min`!):**
   - Mount `wc-spec-scale-cache` (read-only for cached weights!) + `wc-opti-cache`, save raw JSON telemetry (`modal_raw.json`), download cleanly, verify GPU memory teardown, and log exact Modal wall time & USD cost.
5. **Rigorous Report, Mutation Gate, Commit & Team Post:**
   - Write `experiments/round_04_h4had16_bw16_nvfp4/{PREREGISTRATION.md, REPORT.md, results.json, verify.py, test_round4.py}` (honestly reporting BOTH wins and any falsifications — zero cherry-picking!), update `experiments/INDEX.md` and root `README.md`.
   - Run `3x -I -B` on `verify.py` & `test_round4.py`, `aletheia mutate` (`100%` kill rate target on `verify.py`!), and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/wc-opti/experiments/round_04_h4had16_bw16_nvfp4" --safety-scan --prereg-check` (`0` findings, `WEIGHTS=0`).
   - Commit & push `Foundation-0/wc-opti` (`git -C "$HOME/Projects/wc-opti" push origin main` standalone), post crisp 5–8 line link-only summary comment on `Foundation-0/wc-opti#2`, and write `$HOME/Projects/expedition/scratch/WC_OPTI_R04_RECEIPT.md`.

## Done Contract
Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, headline metrics per Arm A/B/C/D, Modal USD, commit SHA, `mutate` + `audit-check` receipt, receipt path + SHA-256) and `swarm_wait(since=<head>)` in the SAME final turn.
