You are running **Wave 1C** of our Diffusion Models campaign on a second, completely independent open-weight Masked Diffusion Language Model family: **`kuleshov-group/mdlm-owt`** (`169,627,250` params, `0.679 GB` FP32, Apache-2.0, trained on OpenWebText — zero 4-bit/quantized or DSSC scan-cycle releases exist on Hugging Face!).

Our goal is TWO-FOLD:
1. Run an honest, falsifiable, preregistered CPU benchmark on `kuleshov-group/mdlm-owt` testing **DSSC Synchronous Scan-Cycle decoding with Monotone Latch Bounded-Churn Hysteresis** AND **compatible 4-bit groupwise consumer quantization (`~105-140 MB` total payload!)** against stock MDLM sampling and a random-commit null control!
2. Cross-validate whether our DSSC scan-cycle & 4-bit quantization results replicate across a completely independent architecture (`mdlm-owt` DiT-style transformer vs `Qwen3-0.6B-diffusion-mdlm`), feeding BOTH **Paper 3 v2** AND our public Hugging Face **Diffusion Models** collection (`ahrazzle/diffusion-models-6b28ca47b00bd45ef8a7a49f`)!

### Hard Host & Hygiene Rules
- **CPU-Only & Thread Cap:** Local GPU0 is `GPU_NEEDS_RESET`. Run strictly with `CUDA_VISIBLE_DEVICES=""` and `OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4` via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`.
- **WEIGHTS=0 in `expedition/`:** Download `kuleshov-group/mdlm-owt` ONLY into `[REDACTED_SECRET:unix_home_path]/hf-releases/cache/mdlm-owt/` (pin the exact commit SHA!). Put ALL scripts, quantized weights, and staging files under `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/mdlm-owt-dssc-exp/`.
- **No Paid Cloud Spend.** Do NOT publish to Hugging Face yet inside this experiment step — report honest verified numbers first (we will publish cleanly via `publish_hf_artifact.sh` right after if the kill gates pass!).

### Scientific Protocol (Preregistered Controls & Kill Gates — Laws 2, 3, 4, 5)
1. **Inspect Upstream Model & Pin Revision:**
   - Download `kuleshov-group/mdlm-owt` via `hf download` (recording exact commit SHA and LICENSE text for `NOTICE_UPSTREAM_LICENSE.txt`).
   - Inspect its exact architecture (`DIT` / `MDLM` custom modeling code, GPT-2 tokenizer + mask token, absorbing-state noise schedule, and official sampler).
   - Verify a clean baseline generation on CPU works end-to-end (`seq_len = 64` or `128`, timed per forward pass).
2. **Test Axis A — DSSC Synchronous Scan-Cycle Decoding vs Stock MDLM & Random Null:**
   - Use a deterministic held-out evaluation suite (e.g. `12-16` diverse unconditional/prefix-conditioned text completions + held-out OpenWebText/clean prose likelihood checks; strictly disjoint from any hyperparameter choice).
   - Compare across matched step budgets (`NFE = 64` ref, `32`, `16`, `8`):
     - **Arm 0 (Stock MDLM absorbing-state categorical/confidence sampler):** upstream reference sampler.
     - **Arm 1 (Matched Null — Random unmasking schedule):** same NFE budget, uniform random position commit order.
     - **Arm 2 (DSSC Monotone Latch + Confidence-Margin Skip):** freeze input buffer per scan cycle, latch high-margin tokens irreversibly (`0` revocations, strictly bounding churn `<= 1.0` commits/pos), early-exit once all positions latch!
     - **Arm 3 (DSSC + Velocity-Damped Logit Smoothing across scan steps):** bounded temporal damping on unlatched logits to test oscillation suppression at low NFE (`8-16`).
   - Measure: realized NFEs, wall-clock seconds & speedup, commits/flips per token, revocations, **exact full-model masked NLL / perplexity** (scored by an independent reference or the pinned FP32 model's conditional log-prob + repetition/distinct-n diversity checks — never just self-confidence!).
3. **Test Axis B — Compatible Consumer 4-Bit Quantization (`Groupwise INT4` / `PC-WSC` sensitivity-aware):**
   - Measure exact payload compression (`~679 MB FP32 -> ~120-160 MB` packed 4-bit safetensors + scales, keeping embeddings/norm/head at FP16/BF16 if needed for fidelity).
   - Measure masked-position KL divergence `KL(p_fp32 || p_int4)` across `t in {0.2, 0.5, 0.8}`, top-1 prediction agreement, peak RSS RAM, wall-clock latency, and **combined 4-bit + DSSC** generation quality!
4. **Honest Kill Gates & R4 Verification:**
   - **KG-MDLM-1 (Zero Revocation Churn):** DSSC revocations = `0` and commits/pos `<= 1.0`.
   - **KG-MDLM-2 (Quality-Speed Pareto):** DSSC beats random null AND matches or beats stock MDLM at `<= 50%` NFE or matched NFE without repetition collapse!
   - **KG-MDLM-3 (4-Bit Compression Fidelity):** `>= 3.5x` weight compression (vs FP32) with low masked-position KL (`< 0.05` target; report exact number honestly!) and coherent text output.
   - Verify benchmark/quantization test script in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s!).

### Output Report
Write a crisp, numbers-first report (`<= 60` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_HF_WAVE1C_MDLM_OWT.md`
containing: pinned upstream SHA & architecture, Arm 0-3 comparison table, 4-bit + combined DSSC+4bit table, `KG-MDLM-1..3` verdicts, and explicit recommendation on staging `ahrazzle/mdlm-owt-DSSC-4bit-mlabs` for HF publication!
