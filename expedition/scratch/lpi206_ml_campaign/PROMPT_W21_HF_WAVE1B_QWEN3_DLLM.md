You are running our **Wave 1B Real-Model Diffusion LM Experiment & Consumer Staging** on `dllm-hub/Qwen3-0.6B-diffusion-mdlm-v0.1` (`751,632,384` params, `1.503 GB` BF16, Apache-2.0, pinned revision `c8d24a3f4adaeef46881b450e1bf7d1005203bd7`).

This is a REAL open-weight Masked Diffusion Language Model — our goal is TWO-FOLD:
1. Run an honest, falsifiable, preregistered CPU benchmark testing **DSSC Synchronous Scan-Cycle decoding with Bounded-Churn Hysteresis** (fixing Stage-2's `N1-2` churn!) AND **4-bit consumer quantization (`PC-WSC` / groupwise INT4)** against the stock upstream MDLM remasking baseline!
2. If (and ONLY if!) our measured results pass clear consumer-value kill gates (real speedup / fewer NFEs / lower churn at preserved quality, AND/OR ~3x smaller memory footprint at tight KL divergence & preserved text generation), stage a drop-in compatible Hugging Face release (`ahrazzle/Qwen3-0.6B-diffusion-mdlm-DSSC-mlabs` and/or 4-bit quantized variant) under `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/` (`WEIGHTS=0` inside `expedition/`!) ready for immediate upload — or report exact honest failure modes if any mechanism does not transfer cleanly to a 751M real language model!

### Hard Host & Environment Rules
- **CPU-Only & Thread Cap:** Local GPU0 is `GPU_NEEDS_RESET`. Run strictly with `CUDA_VISIBLE_DEVICES=""` and `OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4` via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` so we leave ample CPU/RAM for concurrent Lean builds!
- **WEIGHTS=0 in `expedition/`:** Download `dllm-hub/Qwen3-0.6B-diffusion-mdlm-v0.1` ONLY into `[REDACTED_SECRET:unix_home_path]/hf-releases/cache/Qwen3-0.6B-diffusion-mdlm-v0.1/` (using `hf download ... --revision c8d24a3f4adaeef46881b450e1bf7d1005203bd7 --local-dir ...`). Put ALL experiment code, scripts, and quantized checkpoints under `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/qwen3-0.6b-dssc-exp/` (NEVER write weights into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`!).
- **No Paid Cloud Spend.** Do NOT publish to Hugging Face yet inside this experiment step — wait until we review the verified metrics (we will publish immediately right after if the kill gates pass!).

### Scientific Protocol (Preregistered Controls & Kill Gates — Laws 2, 3, 4, 5)
1. **Inspect Upstream Model First:**
   - Download revision `c8d24a3f4adaeef46881b450e1bf7d1005203bd7` and inspect its exact `config.json`, `modeling_*.py` (`A2DQwen3LMHeadModel`), mask token ID, bidirectional attention mask, and official generation / remasking routine!
   - Verify a clean baseline generation on CPU works end-to-end and time 1 forward pass (`seq_len` e.g. 64-128 tokens) so we size our benchmark matrix cleanly inside a ~15-20 minute CPU budget!
2. **Test Axis A — DSSC Synchronous Scan-Cycle Decoding (with Bounded-Churn Hysteresis) vs Stock MDLM Remasking:**
   - Define a clean, deterministic evaluation suite (e.g. `12-16` diverse fixed prompts: factual QA, simple math/reasoning, Python coding completion, clean prose continuation — strictly disjoint from any tuning!).
   - Compare across matched step budgets (e.g. `NFE = 64` reference, `32`, `16`, `8` over `gen_len = 32` or `64` tokens — choose `gen_len` based on single-pass CPU timing so ALL arms complete cleanly with headroom!):
     - **Arm 0 (Stock MDLM low-confidence remasking baseline):** standard confidence-ranked unmasking/remasking.
     - **Arm 1 (Matched Null — Random unmasking schedule):** same NFE budget, random token commit order.
     - **Arm 2 (DSSC Monotone Latch + Hysteresis Scan-Cycle):**
       - Synchronous scan-cycle evaluation (freeze input buffer per cycle, compute full parallel marginals + top-1/top-2 confidence margin `m_i = p_{(1)} - p_{(2)}`).
       - **Monotone Latch Commit:** once a token crosses high confidence/margin threshold, latch it irreversibly (`0` revocations, eliminating N1-2 chatter!).
       - **Early-Exit / Skip Horizon:** halt scan early (or skip locked token logit heads!) once all positions latch or residual entropy drops below threshold -> measure **exact realized NFEs, wall-clock speedup, token churn count (flips per generated token), and held-out teacher NLL / log-prob + exact-match / coherence check**!
     - **Arm 3 (DSSC + Velocity-Damped Logit Smoothing / Relaminarisation across scan steps):** blend step-to-step unlatched logit trajectories with bounded damping (`alpha` tuned on 2 calibration prompts only, evaluated on held-out prompts) to test whether temporal damping reduces unlatched oscillation at low NFE (`8-16` steps)!
3. **Test Axis B — Consumer 4-Bit Compatible Quantization (`Groupwise INT4 / PC-WSC-weighted` vs BF16/FP32 Reference):**
   - Measure exact weight payload size reduction (`1.503 GB BF16 -> ~420-500 MB` INT4 packed + scales, keeping embeddings/LM head or sensitive layers at BF16/INT8 as warranted by exact Hessian/activation sensitivity — check whether Paper 2's radial/SwiGLU outlier structure appears in `A2DQwen3LMHeadModel`!).
   - Compare quantized vs full-precision model on the EXACT same held-out masked-diffusion prompts:
     - Next-token / masked-position KL divergence (`KL(p_ref || p_q)` across masked positions at `t in {0.2, 0.5, 0.8}`!)
     - Agreement on top-1 predicted token & latched trajectory
     - End-to-end sample generations + wall-clock latency + peak RSS RAM!
   - Also check whether a **combined Arm (4-bit Quantized + DSSC Scan-Cycle Sampler)** gives multiplicative consumer benefit (both ~3x smaller RAM/download AND faster/lower-churn decoding)!
4. **Honest Kill Gates & Receipt:**
   - **KG-DLLM-1 (Zero Churn Regression):** DSSC monotone latch achieves `<= 1.0` commit per position (`0` revocations, strictly lower churn than remasking baseline).
   - **KG-DLLM-2 (Quality-Speed Pareto):** At `<= 50%` NFE (or matched NFE), DSSC matches or beats stock MDLM held-out teacher NLL / token quality AND strictly beats the random null.
   - **KG-DLLM-3 (4-Bit Fidelity):** 4-bit quantized model achieves `>= 2.5x` weight compression with masked-position KL `< 0.05` (or clearly measured exact KL) and coherent generations.
   - Verify all evaluation scripts in 3x R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s!) and record exact SHA-256 hashes of receipts and scripts.

### Output Report
Write a crisp, numbers-first report (`<= 60` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_HF_WAVE1B_QWEN3_DLLM.md`
containing:
- Exact model architecture/revision findings (`A2DQwen3LMHeadModel`), CPU pass latency, and held-out benchmark suite.
- Full comparison table for Arms 0, 1, 2, 3 (NFE, realized NFEs, wall time, churn/flips, teacher NLL, sample quality).
- 4-bit quantization table (payload bytes, compression ratio, masked KL across `t`, top-1 match, combined DSSC+4bit metrics, peak RSS).
- Explicit `PASS`/`FAIL` verdict on `KG-DLLM-1..3`, exact staging path if ready to publish to HF (`ahrazzle/Qwen3-0.6B-diffusion-mdlm-DSSC-mlabs` & `-4bit-mlabs`), and whether these results are strong enough to anchor **Paper 3 v2**!
