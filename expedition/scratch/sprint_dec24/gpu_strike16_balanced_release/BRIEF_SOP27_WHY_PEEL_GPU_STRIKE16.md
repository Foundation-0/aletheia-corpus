# SOP-25 x SOP-27 Recursive Why-Peel & False-Bedrock Sieve: Zero-FLOP Multi-Band Scale Deconvolution (`GPU_STRIKE16`)

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/ASTRA_GPU_STRIKE16_REPORT.md` and the measurement JSONs in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/results/` (read-only analysis — ZERO GPU runs, ZERO edits to staged files!).

## Goal
Apply **SOP-25 (Expectation-Mismatch Inversion)** and **SOP-27 (Retrodictive Future-Back Inversion & Recursive "Why?" Peeling)** with the mandatory **Four-Test False-Bedrock Sieve (`T1`–`T4`)** to EVERY surprising or non-obvious finding in the Strike 13 -> 16 zero-FLOP Multi-Band Scale Deconvolution campaign:

1. **Surprise 1 (Teacher Paradox):** Why does the BF16 teacher have *higher* perplexity (`5.2102` GSM8K, `9.3638` ARC) than the 4-bit LUT4 student A (`5.1309` GSM8K, `9.3441` ARC), whereas on WikiText-2 BF16 has *lower* perplexity (`20.5191` vs `21.0163`), and why does zero-FLOP `norm.weight` folding flip PPL below A (`5.1321` / `9.2530` / `20.9537`) without altering Layer-38 recurrent RMSE?
2. **Surprise 2 (KL vs Greedy Continuation Divergence):** Why did `M+NormFold` crush forward KL (`-31.10%` / `-28.34%` / `-19.83%`, `24/24` window wins, `0/24` Null) and beat A on greedy 16-token continuation (`77/128` vs `70/128` GSM8K, `69/128` vs `60/128` ARC), yet trail `P 16K-Prose` (`94/128`, `73/128`) and `2K adjacent` (`101/128`, `83/128`) on greedy continuation? Is this a real metric/temperature-calibration trade-off (forward KL mode-covering vs argmax stability under norm scaling), or `2K adjacent` overlap, or a hidden basis effect?
3. **Surprise 3 (Non-Monotonic Code-Mix Curve):** In the clean 2×2 matched ablation (`2K->16K`, `0%->25%->50%` code), why did `2K -> 16K` spaced prose deliver huge KL drops across all 3 splits (`-0.00496 / -0.00330 / -0.00042`), `25%` code help OOD GSM8K/ARC (`-0.00020 / -0.00054`) at modest WikiText-2 cost (`+0.00179`), and `50%` code degrade ALL THREE splits (`+0.00237 / +0.00023 / +0.00053`)? Peel to the exact operator-level conditioning / Hessian covariance spectrum of the 64-column Walsh-Hadamard group scales!
4. **Surprise 4 (Recurrent Cavity vs Scalar Instability & 8192-Tile Determinism):** Why did multi-band per-group deconvolution across all 231 mixer projections + 4-pass joint recurrent cavity succeed (`-31%/-28%/-20%` KL) where scalar deconvolution across all 231 projections *destabilized* linear-attention gates (`+16%..+30%` worse KL)? And what does the `9,216`-row vs `8,192`-row tile determinism catch in `v_proj` reveal about exact-operator floating-point non-associativity in quantized GEMV?
5. **Future-Back Inversion & Next `+EV` Unlock (`SOP-22` / `SOP-27`):** Standing in a future where zero-byte, zero-FLOP scale-manifold deconvolution is standard post-quantization physics across EVERY quantized architecture (hybrid linear-attention + softmax transformers, Apple Silicon MLX/Metal, CUDA SM86/SM89/SM90):
   - What is the **bare-form operator** (`Stage A -> Stage B`, zero jargon)?
   - Which next concrete, falsifiable experiments (e.g., joint `scales_f16` + logit-temperature/margin-preserving argmax regularization, cross-architecture transfer to Qwen4/Llama/MLX Apple Silicon via `orda-aska`, or exact closed-form ridge regularization from activation spectrum) unlock the next `2×` KL or greedy-match gain at `0 B` / `0 FLOPs`?

## Required Output Format
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/SOP27_WHY_PEEL_GPU_STRIKE16.md` (<= 85 lines, crisp, mathematical, zero handwaving) containing:
- Layer-by-layer recursive `Why?` peel for Surprises 1–4,
- Explicit `T1` (prototype/capacity/bug split), `T2` (basis/metric/representation swap), `T3` (dual/quotient/inversion flip), and `T4` (true-bedrock certificate OR explicit `FALSE_BEDROCK_SUSPECT` open boundary — never fake a bedrock!),
- Bare-form operator statement (`Stage A -> Stage B`),
- 3 ranked, falsifiable next-wave experiments with explicit kill gates.
