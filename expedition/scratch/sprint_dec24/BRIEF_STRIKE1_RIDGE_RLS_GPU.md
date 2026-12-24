# Task: GPU Strike 1 (Unanimous Socratic #1) — Chunk-Parallel Streaming Ridge / Square-Root RLS Fast Weights on RTX 3080

ALL THREE peers in our Socratic Seminar (`Gemini 4 Neon`, `GPT-6.3 Astra`, `Mistral 5 Flash`) independently ranked **Online Second-Order / Streaming Ridge / Square-Root RLS Fast Weights** in their Top 3 as the #1 concrete post-Transformer memory primitive to falsify first.

## Hardware & Safety Rules (STRICT!)
- **0 Claude** (H4 compliant — you are Astra 6.3).
- Run EVERY GPU command through our host guard with single-slot lock:
  `env CUDA_VISIBLE_DEVICES=0 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 2400 -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B <script>`
- Stay strictly within `8 GiB` VRAM (`RTX 3080 Laptop GPU`), measure real NVML power/energy (`nvml_avg_power_w`, `energy_j`, `peak_vram_mb`), confirm GPU freed (`<50 MiB`) after run, and `WEIGHTS=0` (save NO model weight `.pt`/`.bin`/`.safetensors` checkpoints inside `expedition/` — write JSON receipts & scripts only!).
- Read the exact seminar specs first: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/morning_wave_dec24/SOCRATIC_SEMINAR_SYNTHESIS.md` (Section 4 & 5) and relevant parts of `SEMINAR_R2_{ASTRA,NEON,MISTRAL}.md`.

## Exact Stage-B Mathematical Operator & Architecture
Test **Chunk-Parallel Streaming Ridge / Square-Root RLS Fast Weights** cleanly against strong baselines:
- State update per chunk $c$ of size $C \in \{32, 64\}$ (keys $X_c \in \mathbb{R}^{C \times d}$, values $V_c \in \mathbb{R}^{C \times d_v}$, decay $\gamma \in (0, 1]$):
  $$A_c = \gamma A_{c-1} + X_c^\top X_c + \lambda I, \qquad B_c = \gamma B_{c-1} + X_c^\top V_c, \qquad \hat{V}_c = Q_c A_c^{-1} B_c$$
  Implement BOTH:
  1. **Chunk-Parallel FP32 Cholesky / Triangular Solve (`Ridge-Chunk`)** — solving $A_c W_c = B_c$ via batched `torch.linalg.cholesky` / `cholesky_solve` with explicit causal intra-chunk residual masking (zero future leakage — verify with a strict prefix-mutation causality oracle!),
  2. **Square-Root Woodbury / Rank-`C` Fast Update (`RLS-Woodbury`)** — testing $\lambda \to 0^+$ vs small ridge $\lambda \in \{10^{-4}, 10^{-2}, 10^{-1}\}$ (explicitly testing Astra & Mistral's R2 catch that $\lambda > 0$ breaks exact whitening!).

## Four Mandatory Stage-1 Falsification Experiments & Ruthless Kill Gates (Seeds `17, 29, 43`, `<45 min` total!)
Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike1_ridge_rls/` and run:

1. **Gate 1 — Exact Streaming Ridge vs. Windowed & Full-History Oracle (Astra's Controlled Geometry Benchmark):**
   - Non-stationary / correlated streaming key-value sequences ($d=64$, $L=4096$, key correlation $\rho \in \{0.0, 0.80, 0.95\}$) + **planted shuffled-key control** (must fail to $\ge 0.5$ MSE to prove zero leakage!).
   - Compare: (a) `Ridge-Chunk` (FP32), (b) `Full-History FP64 Oracle`, (c) `Windowed Attention (W=256)`, (d) `Unwhitened Linear Attention` ($S_c = \gamma S_{c-1} + X_c^\top V_c$), (e) `DeltaNet` (1st-order delta rule $S_t = S_{t-1} + \beta k_t (v_t - S_{t-1}^\top k_t)^\top$), (f) `8-step Conjugate Gradient`.
   - **Kill Gates:** `Ridge-Chunk` MSE `<= 0.01`, `< 0.5x` windowed baseline, `<= 1e-4` error vs FP64 full-history oracle, `>= 2x` faster than full-history Cholesky, AND beats `8-step CG` by `>= 20%` on either MSE or wall-clock; shuffled control MSE `>= 0.5`.

2. **Gate 2 — Correlated Multi-Query Associative Recall (`0.80`-Correlated MQAR, Trained End-to-End):**
   - Train matched-parameter small sequence models (`~1.5M–3M` params, 3 seeds `17, 29, 43`) on `0.80`-correlated MQAR (where keys share a strong common subspace so 1st-order Hebbian/DeltaNet suffers severe interference!).
   - Compare: `Standard Causal Attention (SDPA/Flash)`, `Linear Attention`, `DeltaNet (1st-order)`, and **`Chunk-RLS / Ridge-Chunk` (2nd-order whitened)**.
   - **Kill Gate:** `Chunk-RLS` achieves **`>= 95%`** recall accuracy on `0.80`-correlated MQAR where `DeltaNet` drops **`< 50%`** (or clearly measure the exact separation across $\rho \in \{0.0, 0.80, 0.95\}$ — report honestly if DeltaNet survives!). Also measure exact whitening invariance error under $k \mapsto A k$ (at $\lambda=0^+$ vs $\lambda > 0$, testing Astra/Mistral's R2 critique!).

3. **Gate 3 — Real-World Long-Context Language Modeling (CPython `L=2048`/`4096` BPB, Matched Params & Compute):**
   - Use the exact CPython corpus already on disk (check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike20_horizon_audit_gpu/` or `strike19_unified_mtf_l2_gpu/` for the local CPython dataset path — ZERO downloads needed!).
   - Train matched-parameter `~1.5M` causal LMs (`Windowed-512 Attention`, `DeltaNet`, `Chunk-RLS / Ridge-Chunk`, and `Hybrid Local-Attn + Chunk-RLS`) at long document horizon (`L=2048` or `4096`) across 3 seeds.
   - **Kill Gate:** `Chunk-RLS` (or `Hybrid`) beats `Windowed-512 Attention` by **`>= 0.20 BPB`** on CPython long context AND beats `DeltaNet` cleanly, with strict prefix-mutation causality verification (`100%` pass!).

4. **Gate 4 — Real Silicon Wall-Clock & Memory Scaling (`L = 512, 1024, 2048, 4096` on RTX 3080):**
   - Benchmark forward + backward latency (`ms/step`), peak VRAM (`MiB`), tokens/s, and NVML `tok/J` vs `PyTorch SDPA / FlashAttention` and `DeltaNet`.
   - **Kill Gate:** `Chunk-RLS` within **`<= 1.35x`** of `FlashAttention` / `DeltaNet` at `L=4096` (or clearly report the exact wall-clock overhead and where the kernel bottleneck is!).

## Verification & Deliverables
- Run exact CPU causality + planted-fault tests (at least 6 planted faults: future leakage, wrong Cholesky transpose, broken decay, shuffled keys, unwhitened collapse, FP32 conditioning blowup) and confirm `100%` caught.
- Save structured JSON receipts (`STAGE1_VERDICT.json`, `gate1_streaming.json`, `gate2_mqar.json`, `gate3_cpython.json`, `gate4_bench.json`, `SHA256SUMS`) — ZERO weight files saved!
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike1_ridge_rls/SUMMARY_STRIKE1_RIDGE_RLS.md` (`<= 40 lines`, exact numbers, PASS/FAIL on every single kill gate, honest surprises, zero em dashes, zero hype!).
- If it PASSES Gates 1–4 cleanly (or yields a sharp honest partial/surprise result), prepare a clean `apros`-audited PR plan targeting `Moissanite-Labs/weft` (we will ship in the follow-up step or directly if clean!).
