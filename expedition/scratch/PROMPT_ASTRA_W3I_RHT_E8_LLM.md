# Wave 3I · `SOP-25` Inversion on Real `SmolLM2-135M`: Hadamard-Rotated `E8` (`RHT-E8-LDLQ`) + `8T` AVX-512 VNNI Thread-Scaling Fix

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3i-rht-e8-llm` (fresh local git repo; NO remotes, NO pushes, NO PRs, NO Lean/Lake builds, NO GPU, NO paid APIs, NO weights committed to Git!). Keep peak RSS <= 800 MiB and run strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`).

## Context (Exact `SOP-25` Surprises Uncovered by Wave 3B)
Inspect READ-ONLY `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3b-e8-real-llm` (`a2d01ee5`) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/REPORT_ASTRA_W3B_E8_REAL_LLM_DEC11.md` (plus `[REDACTED_SECRET:unix_home_path]/Projects/astra-w2b-silikernels` `1a1d3e191c` READ-ONLY).
Wave 3B proved two striking facts on real `SmolLM2-135M` (`FP32 PPL = 37.8968`, WikiText-2 test `32×128 = 4,096` tok, pinned SHA-256 `1d570a1d9282cf0d...`):
1. `E8` already crushes `Q2_K` (`3.281 bpw`, PPL `9,050.78`) by **`13.3×`** at **`1.66×` fewer bytes** (`E15-weight-ws` `1.977 bpw`, PPL **`679.41`**) and crushes equal-byte scalar (`Mix15w` PPL `28.6M`) by **`42,104×`**.
2. **TWO `SOP-25` Expectation-Mismatch Surprises to Invert & Solve:**
   - **Surprise A (Accuracy Gap `679.4` vs `37.9` FP32 + Ridge Inversion):** Stronger ridge $a$ (`0.01 -> 0.15 -> 0.5`) lowered F-MSE (`0.00447 -> 0.00413`) yet **raised OOD error and nearly doubled PPL** (`2,319.9 -> 3,972.7 -> 4,593.3`), AND zero-escape beat cost-escape! Standard-basis axis-aligned outliers force `91,200` overrides because `E8` wasn't paired with **orthogonal Fast Walsh-Hadamard incoherence rotation ($H_B$)**, optimal low-ridge / exact-Gram $H_a$, or **1-pass block-Cholesky `E8`-LDLQ error feedback** across 8-column blocks!
   - **Surprise B (`8T` VNNI Slowdown on Small Shapes):** `1T linear` `E12-cost-ws` **`74.80 tok/s`** crushed `Q2_K` (`33.23`) and `INT2 WS` (`56.38`), yet **`8T linear` DROPPED to `43.05 tok/s`** (`E15` dropped `60.63 -> 24.85`) while `INT2 WS` scaled UP (`56.38 -> 73.66`) and `Q2_K` scaled UP (`33.23 -> 51.02`)!

## Scientific & Engineering Mission (Reuse EXACT Same Pinned `SmolLM2-135M` & WikiText-2 SHA-256 Splits!)
Reuse the EXACT SAME cached `SmolLM2-135M` weights (`revision 93efa2f097d58c2a...`, safetensors SHA-256 `80521b40...`) and EXACT SAME calibration (`3ad26b10...`) and test (`1d570a1d...`) token arrays from `astra-w3b-e8-real-llm` (verify SHA-256 match!). Zero extra downloads!

### 1. Accuracy Breakthrough — Orthogonal Hadamard Incoherence + `E8`-LDLQ + Optimal Ridge $a^*$
Run controlled, apples-to-apples equal-byte ablations on ALL `210` linear projections (`FP32` activations first, then native `A8` INT8 activations):
- **R1 — Exact Ridge & Centering Inversion Sweep:** Sweep $a \in \{10^{-5}, 10^{-4}, 10^{-3}, 10^{-2}, 0.05, 0.15\}$ on `E15-weight-ws` (and `E15-cost-ws`) and verify exact OOD Hessian-shift ridge trade-off equation!
- **R2 — Blockwise Fast Walsh-Hadamard Transform (FWHT, $H_{64}$ / $H_{128}$ with deterministic Rademacher sign flips $D_s$, zero extra stored weight bytes beyond 1 seed bit/sign mask!):**
  - Apply **right-side (input) FWHT** $W' = W (D_s H_B)$ and test **double-sided (input + output) FWHT** $W'' = (H_{B_o} D_{s_o}) W (D_{s_i} H_{B_i})$ (verifying exact mathematical orthogonality $\|W' x' - W x\|_\infty < 10^{-5}$ before quantization!).
  - Quantize $W'$ (and $W''$) into **`E12`** (`~1.55 bpw`) and **`E15` / `E8-2bit`** (`~1.92–2.00 bpw`), WITH and WITHOUT **block-Cholesky `E8`-LDLQ (`8`-column block Schur/Cholesky error compensation)** and per-group optimal scale refinement!
  - Report exact `Linear B`, `Total B`, `bpw`, `PPL`, `Δ vs FP32`, `OOD MSE`, and `A8 PPL` — and compare directly against `FP32` (`37.90`), Wave 3B `E15-weight-ws` (`679.41`), `Q2_K` (`9,050.78`, `3.281 bpw`), and equal-byte RHT-INT2 / RHT-5trit controls (so we cleanly separate **RHT gain** vs **`E8` lattice gain** vs **LDLQ error-feedback gain**!).

### 2. Systems Breakthrough — Diagnose & Cure the `8T` AVX-512 VNNI Slowdown + Fused C11 FWHT
1. Profile/instrument the exact root cause of Wave 3B's `8T` slowdown on `SmolLM2-135M`'s `210` small GEMVs (OpenMP barrier/fork overhead, cache-line false sharing, LUT pressure, or thread count > optimal for `576×576` / `576×1536`).
2. Build a clean, zero-false-sharing, persistent-pthreads (or adaptive tile-dispatched) C11 AVX-512 VNNI runtime that **fuses the $O(d \log B)$ FWHT (`H_64`) directly into activation quantization** (amortized once per layer input — `q/k/v` share 1 FWHT, `gate/up` share 1 FWHT!) and benchmarks **`1T`, `2T`, `4T`, `8T` linear AND full-model `ms/tok` & `tok/s`** against `INT2 WS` and `Q2_K`!
3. Prove **`0` bit mismatch / `0` ULP** between C11 fused FWHT+VNNI (`1T` and `8T`) and independent NumPy reference across all `210` projections, ASan+UBSan clean!

## Verification Rigor (Mandatory)
- Zero bare `assert`s in Python (`if not ...: raise ...`).
- `3x` isolated Python verification (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical stdout!
- R5 mutation testing: `>= 15` mutants (wrong FWHT normalization, sign mismatch, LDLQ sign flip, LUT corruption, thread-race / tile boundary off-by-one) — `100%` killed!
- Honest Law-4 reporting: report every ablation (including any variant that worsens PPL or runtime!), exact shared-host timing variance (IQR), peak RSS, and zero weight files tracked in Git.
- Commit cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3i-rht-e8-llm`, generate `SHA256SUMS` (`sha256sum -c SHA256SUMS`), and write a crisp `<=35`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3I_RHT_E8_LLM_DEC11.md`.
