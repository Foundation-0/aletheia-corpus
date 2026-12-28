You are a frontier ML systems architect and inference-physics researcher executing Track B of `LPI-411` (**Point-Observer Medium Deconvolution & Channel-Noise Inversion for Inference**).

EXECUTION RULES:
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). **NEVER touch the RTX 3080 GPU** (another job owns the sole GPU slot right now!).
- Run synchronous commands cleanly. Write ONLY inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi411_observer_medium_deconvolution/`.
- Apply **Law 2 (Steelman Before Falsifying)**, **Law 3 (Adversarial Multi-Basis Verification)**, **Law 4 (Honest Novelty/Scope)**, and **Law 5 (Stage A -> B Bare Operators, ZERO Vocabulary Smuggling)** ruthlessly!
- Any Python proof-of-concept / synthetic oracle script you write must have ZERO bare `assert`s and run byte-identically under `python3 -I -B`, `-I -O -B`, and `-I -B -W error`.

PI INSIGHT TO STEELMAN, AUDIT, AND TURN INTO FALSIFIABLE SILICON EXPERIMENTS:
An observer in science only collects information at its local spacetime point and infers remote reality by modelling, cancelling, and inverting distortions and noise added by the intervening medium and interactions (`y = H(x) + eta`). Where in modern neural inference — **tokenizer, embeddings, positional/context routing, residual-stream propagation, attention/KV-cache interference, 4-bit quantized weight channels (`SphereMap v4` / `Dory-2.0-4B` / `Qwen`), unembedding/logit readout, and looped adaptive-depth settling** — does a REAL, measurable, structured forward medium operator `H` (or strongly colored noise covariance `Sigma_eta`) exist whose scientific inversion yields genuine, measurable improvements in quality, speed, or energy, and where is the analogy merely metaphorical or blocked by `ker(H)` / Data Processing Inequality?

CONTEXT FROM OUR LOCAL REPOS & RECENT REAL-SILICON FINDINGS (inspect relevant local receipts/code lightly on disk if helpful — keep reads targeted!):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/GPU_STRIKE9_RECEIPT.md` (note: `SphereMap v5.1` diagonal activation weighting improved KL & Top-1 yet hurt raw/fitted PPL vs `v4` — WHY through the medium-deconvolution lens? Diagonal second-moment proxy ignored off-diagonal cross-channel error covariance & tail curvature!).
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/PROMPT_GPU_STRIKE10.md` (so your proposed `GPU_STRIKE11` designs DO NOT duplicate `GPU_STRIKE10`, instead complementing and unlocking what comes next!).
- Also check what local cached models exist under `$HOME/.cache/huggingface/` (quick read-only `ls` only, NEVER load onto GPU) so every `GPU_STRIKE11` experiment is 100% `HF_HUB_OFFLINE=1` executable on our 8 GiB RTX 3080 (`<= 5.8 GiB` peak VRAM)!

REQUIRED DELIVERABLE:
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi411_observer_medium_deconvolution/ASTRA_LPI411_INFERENCE_MAPPING.md` containing:

1. **Full-Stack Inference Medium Audit (7 Stages, Strict Law-5 Pass/Fail Table):**
   Audit ALL 7 inference stages (`Tokenizer / Input Aperture`, `Embedding / Unembedding Readout`, `Positional / RoPE / Context Dispersion`, `Residual-Stream Depth Propagation`, `Attention / KV-Cache Interference`, `Quantized Weight Channel (W_hat = W + E)`, `Looped / Equilibrium Adaptive-Depth Settling`).
   For EACH stage specify:
   - What is the **Signal `x`**?
   - What is the exact **Forward Medium Operator `H` & Noise `eta`**?
   - Is distortion **structured/reversible** vs **irreversible (`ker H` / aliasing / white noise)**?
   - Which exact scientific inverse operator applies (Wiener/Tikhonov, Adaptive-Optics Guide-Star / Pilot-Tone, LIGO Colored-Noise Whitening `Sigma_eta^{-1/2}`, Astronomy Dark-Frame / Flat-Field & VLBI Differential Common-Mode Cancellation, Kalman Innovation-SNR Stopping, Kramers-Kronig causal dispersion, Multi-View Tomography)?
   - **HONEST VERDICT (`HIGH_LEVERAGE` / `SCOPED` / `METAPHOR_KILL`):** Explicitly KILL any stage where the analogy fails Law 5 or hits a hard DPI/aliasing wall!

2. **Deep Mechanism Design for the Top 4 Genuine High-Leverage Operators (Exact Equations + Zero-Bloat Cost Accounting):**
   Work out the exact mathematics, computational cost (FLOPs, bytes, VRAM, latency % on RTX 3080), and exact failure modes of the strongest concrete candidates — for example:
   - **(Op-A) Static Mirror-Aberration COSTAR / Wiener-Equalized Quantization Lens (`SphereMap v4` + 4-bit weights):** Treat per-layer 4-bit quantization error `E_l = W_hat_l - W_l` as a known static optical aberration (`y = W x + E x`). Instead of modifying weights blindly with a diagonal RMS proxy (which broke raw PPL in `v5.1`), derive the exact **closed-form Wiener / low-rank affine output equalizer** (or fused RMSNorm/down-proj scale + tiny rank-`r` COSTAR correction `U V` computed purely from calibration residual covariance `E Sigma_x E^T` + KL/NLL Hessian!) AND analyze whether a **zero-extra-runtime-cost** (rank-0 fused scale+bias / dark-frame shift) or tiny rank-`r` lens (`<= 2%` latency) strictly improves BOTH KL AND raw/fitted PPL over `SphereMap v4`!
   - **(Op-B) Astronomy Dark-Frame / Flat-Field & LIGO Colored-Noise Whitening at Attention & Logit Readout (Zero-Training Inference-Time Equalization):** Measure prompt-independent systematic medium drift ("dark frame" `h_dark` from empty/neutral-space/BOS probes + anisotropic residual noise covariance `Sigma_eta` from calibration/quantization residuals). Derive exact **Dark-Frame Subtraction** (`h - alpha h_dark`), **VLBI-Style Differential Layer/Head Cancellation**, and **Whitened Attention / Logit Readout** (`q^T Sigma_eta^{-1} k`, `W_U Sigma_eta^{-1/2} h`). Derive EXACTLY when whitening helps (high noise anisotropy `kappa(Sigma_eta) >> 1`, quantized residual stream, attention-sink pollution, long-context distraction) vs when it hurts (removing true signal aligned with dominant principal components — derive the exact **Signal-vs-Noise Generalized Eigenvector Wiener Filter** `Sigma_x (Sigma_x + Sigma_eta)^{-1}` so you NEVER whiten away signal!!).
   - **(Op-C) Adaptive-Optics Guide-Star / Pilot-Token Online Equalization:** Inject tiny known pilot/calibration tokens (or compute online guide-star residuals at prefill) to estimate live context-dependent medium distortion (KV quantization drift, long-context RoPE dispersion, attention-sink skew) and apply a 1-step online calibration before decoding! Analyze the **anisoplanatic limit**: does a pilot token actually sample the same medium `H` as the target query token, or does it decorrelate across positions/heads? Be brutally honest!
   - **(Op-D) Kalman Innovation-SNR Early-Exit Criterion for Looped / Adaptive-Depth Models:** Replace ad-hoc logit-gap thresholds with a mathematically grounded **Kalman innovation-to-noise ratio** (measuring whether the latest loop pass's state update `||Delta h_k||_{Sigma_eta^{-1}}` exceeds the medium/quantization noise floor and whether posterior uncertainty shrinks). Show exact connection to `GPU_STRIKE10` Exp 3!

3. **CPU-Only Toy Exact-Arithmetic / Synthetic Verification (`verify_inference_deconv_toy.py`):**
   Build a clean, zero-GPU stdlib/NumPy synthetic benchmark script `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi411_observer_medium_deconvolution/verify_inference_deconv_toy.py` testing:
   - Exact comparison on synthetic quantized linear/MLP/attention channels (`y = (W + E) x + eta` with realistic heavy-tailed outlier channels + anisotropic residual covariance + common-mode attention-sink bias):
     (i) Raw uncalibrated quantized channel,
     (ii) Naive diagonal RMS scaling (reproducing the `v5.1` tail-NLL trade-off!),
     (iii) Full Wiener / generalized-eigenvector equalizer `W_eq = Sigma_xy (Sigma_yy + lambda I)^{-1}`,
     (iv) Low-rank COSTAR lens (`rank r = 4, 8, 16`) + dark-frame offset cancellation,
     (v) Matched scrambled/random-projection null control!
   - Verify byte-identical execution across `python3 -I -B`, `-I -O -B`, and `-I -B -W error` (ZERO bare `assert`s!) and report exact numbers showing WHERE Wiener/COSTAR/Dark-Frame beats both raw & diagonal RMS AND WHERE naive isotropic whitening fails (verifying the exact signal-vs-noise threshold!).

4. **Preregistered `GPU_STRIKE11` Experimental Protocol (3 Concrete RTX 3080 Experiments):**
   Provide an immediately executable, `HF_HUB_OFFLINE=1`, `<= 5.8 GiB` VRAM, 3-experiment design for `GPU_STRIKE11` on our actual locally cached models (`Dory-2.0-4B` / `Qwen` / `SphereMap v4` + looped LM):
   - Exact hypothesis & bare operator,
   - Exact cached model & held-out evaluation slices,
   - Exact matched null controls (scrambled calibration, random orthogonal/low-rank lens of identical rank & norm, shuffled dark-frame),
   - Exact quantitative PASS / FAIL kill gates (quality + paired latency + 100 Hz NVML `tok/J`),
   - Explicit `SOP-27` Why-Peel of what a PASS or FAIL of each experiment rules out!

Write crisp, rigorous prose with exact equations and zero fluff.
