You are running `GPT 6.3 Astra` (`ultra` effort) on **Wave 3B: First End-to-End Real-LLM Perplexity & AVX-512 VNNI Decode Shootout of `E8-12 / E8-15 × Wishart × Schur × 240-Root` at Equal Bytes**.

CONTEXT ON DISK (READ-ONLY SOURCES — DO NOT MODIFY THESE DIRECTORIES):
- Wave 1A (`Moissanite-Labs/pc-wsc#8`, `[REDACTED_SECRET:unix_home_path]/Projects/astra-w1-pcwsc/studies/e8-wishart-strataflux`) proved `E12-cost-ws` (`~1.53 bpw`) and `E15-cost-ws` (`~1.91 bpw`) beat 5-trit and INT2 by `55.4%–56.4%` H-MSE on synthetic Wishart matrices (`221/221 []` Lean theorems).
- Wave 2B (`Moissanite-Labs/silikernels`, `[REDACTED_SECRET:unix_home_path]/Projects/astra-w2b-silikernels`, commit `1a1d3e191c`) JUST proved AVX-512 VNNI `E12`/`E15` hits `12.1–13.1 GB/s` cold DRAM bandwidth (`371–521` est tok/s, beating `IQ2_XXS` `1.5×–3.6×` and beating `Q2_K` on `7/8` 8T cold cases, `0` ULP mismatches across `44M` outputs, `101 []` Lean theorems).
- **The single remaining proof gap (flagged in your own Strategic Opinion):** Neither Wave 1A nor Wave 2B yet measured **real held-out language-model perplexity (PPL)** and **end-to-end token decode speed** on an **actual pretrained Transformer checkpoint** with **real calibration & held-out activation Hessians**!

MISSION & WORKSPACE:
- Create a fresh local workspace `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3b-e8-real-llm` (local git repo; ZERO pushes, ZERO PRs, ZERO new GitHub repos; do NOT modify `astra-w1-pcwsc` or `astra-w2b-silikernels`).
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES=""` (CPU-only!) and strict peak RSS `<1.5 GiB`.
- **Model Selection (Small Real Pretrained Transformer, Zero Multi-GB Bloat):**
  - Check local caches first (`~/.cache/huggingface/hub`, `[REDACTED_SECRET:unix_home_path]/hf-releases/`) or fetch ONE small public Apache-2.0/MIT pretrained FP16/FP32 checkpoint `<=300 MB` (e.g. `HuggingFaceTB/SmolLM2-135M` ~`270 MB` or `openai-community/gpt2` ~`500 MB`, preferring `SmolLM2-135M` for modern RoPE + SwiGLU + GQA architecture!). Save model weights ONLY under `$HOME/.cache/huggingface/` (NEVER commit weights to git!).
- **Strict Equal-Byte Real-Weight Protocol (Zero Cheating, Out-of-Sample Calibration vs Held-Out Eval!):**
  1. **Disjoint Calibration & Held-Out Eval Corpora:** Use a real held-out text split (e.g., WikiText-2 / real literary/technical prose splits with **0% overlap** between calibration sequences used to compute real layerwise activation Gram matrices $H_{\mathrm{cal}} = \frac{1}{N} X^\top X$ and the held-out test set used to measure **actual model perplexity** AND **OOD layerwise output MSE**!). Record exact token counts, sequence length, and SHA-256 of both splits!
  2. **Quantize ALL Linear Transformer Projections (keeping embeddings & norms matched identically across EVERY method so comparison is 100% apples-to-apples!):**
     Compare at matched calibration set and exact measured `bpw` (including scales, padding, and sparse COO escapes!):
     - `FP32` reference baseline,
     - `RTN INT2` (`~2.03 bpw`),
     - `GPTQ / Wishart-Schur INT2` (`~2.03 bpw`, giving INT2 the exact same Wishart-ridge $H_a = H + aI$ Hessian feedback so the comparison isolates **E8 lattice geometry** fairly!),
     - `5-trit` (`~1.63 bpw`, both RTN and Wishart-Schur!),
     - **`E12-cost-ws` (`~1.53 bpw`)** (`pc-wsc#8` Wishart-Schur + 240-root sweep + `0.086%` bit-cap COO!),
     - **`E15-cost-ws` (`~1.91 bpw`)** and **`E15-weight-ws` (`~1.96 bpw`)**,
     - **Ablation:** Wishart ridge $a \in \{0.01, 0.15, 0.5\}$ AND (if `k_bias` exists in the model or via mean-activation centering) test whether $H_a$ ridge prevents OOD calibration overfitting (`F-MSE` vs `H-MSE` trade-off on real Transformer layers!).
  3. **Real End-to-End AVX-512 VNNI C11 Decode Parity & Throughput:**
     - Link or compile the verified `silikernels` AVX-512 VNNI `E12`/`E15` C11 kernel against the ACTUAL quantized weights of the real Transformer (`>=1` full forward pass / autoregressive decode benchmark across all quantized linear layers), verifying **`0` bit/ULP mismatch** between the C11 VNNI quantized forward pass and Python reference logits AND measuring **real end-to-end linear-layer decode `ms/tok` and `tok/s`** (both 1T and 8T) vs `INT2` / `Q2_K`!
  4. **Honest Law-4 Verdict:** Report raw PPL, $\Delta$PPL vs FP32, exact total model bytes, exact quantized linear `bpw`, real OOD layerwise MSE, and real C11 VNNI speed — INCLUDING honest reporting if any `E8` variant fails to beat Wishart-Schur `INT2` or hits a specific layer failure mode (e.g., `down_proj` outlier channels)!

STRICT VERIFICATION & RULES:
- `CUDA_VISIBLE_DEVICES=""`, `<1.5 GiB` peak RSS (measure and report peak RSS!), `3x -I -B` on verification/eval harness, zero bare `assert`s, zero weights committed to git, zero paid APIs, zero pushes.
- Write detailed report `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/REPORT_ASTRA_W3B_E8_REAL_LLM_DEC11.md` and compact **`<=35L`** executive receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3B_E8_REAL_LLM_DEC11.md` with exact model/commit/split SHA-256s, exact PPL & equal-byte comparison table, exact C11 VNNI parity & real tok/s table, Wishart ridge ablation, Law-4 caveats, and SHA-256 hashes.
