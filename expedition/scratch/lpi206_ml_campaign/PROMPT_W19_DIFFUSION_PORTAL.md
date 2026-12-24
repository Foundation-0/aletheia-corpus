# Task: W19-DIFFUSION-PORTAL — Open-Weight Diffusion Landscape, Law-5 Operator Unification & From-Scratch Architecture Lab Blueprint (`LPI-230`)

Our PI asked a deep foundational question (and approved exploring beyond standard autoregressive LLMs):
> *"What if we try our deeper techniques and innovations (pretraining, transformer, architecture innovation — aside from quantization) with a diffusion model? Are there open-weight ones we can run locally (preferred for deep study) or on cloud? Can we train our own? Mathematically, diffusion feels closer to the mathematical nature of reality."*

## 1. Live Open-Weight Diffusion Census (HF + GitHub — Zero Weight Downloads!)
Use `hf` CLI / `huggingface_hub` (via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`) and public web/GitHub metadata to survey the **best open-weight diffusion models right now (as of late 2026)** across three tiers:
1. **Discrete / Masked Diffusion Language Models (dLLMs) — Small (local CPU / RTX 3080 8 GB) & Medium (M1 Max 32/64 GB):**
   - Check exact HF repos, parameter counts, licenses, architectures, and stock runtimes for:
     - Tiny/study-grade (`90M–1.5B` — runs locally on CPU right now AND RTX 3080 8 GB!): `louaaron/sedd-small`, `louaaron/sedd-medium`, `kuleshov-group/mdlm-owt`, `kuleshov-group/bd3lm-owt` (Block Diffusion), and any newer 2025–2026 `0.5B–3B` open-weight dLLMs (`LLaDA`, `Dream`, `SDAR`, `Fast-dLLM`, `DiffuCoder`, `Mercury`-style, `Dimple`, etc.).
     - Flagship open-weight (`7B–8B+` — runs locally on M1 Max 32/64 GB!): **`Dream-org/Dream-v0-Base-7B` / `Dream-v0-Instruct-7B`** (CRITICAL: verify whether it is directly initialized from `Qwen2.5-7B` — making it a controlled natural experiment against our Paper 2 v2 `Qwen2.5` findings!), `GSAI-ML/LLaDA-8B-Base/Instruct`, `LLaDA-1.5` / `LLaDA-2` / `LLaDA-MoE` if released!
2. **Continuous Diffusion Transformers & Flow Matching (DiT / SiT / Image / Video / Scientific / PDE):**
   - Check `facebook/DiT-XL-2-256` (`675M`), `SiT` (Scalable Interpolant Transformers), `Efficient-Large-Model/Sana_600M_*` (`600M` linear-attention DiT), `PixArt-Sigma`, `SD3.5-Medium`, `FLUX`, AND open-weight scientific/physics/molecular/PDE diffusion transformers (e.g., `Well` / `Poseidon` / `DiffDock` / `FrameDiff` / `Boltz` / `Chai` / `AlphaFold3`-family open clones).
   - Map every candidate to exact local fit on: (a) **Local CPU (`31 GiB` RAM, right now)**, (b) **RTX 3080 (`8 GB` VRAM, post-reboot)**, (c) **Apple Silicon M1 Max (`32/64 GB` unified RAM)**, and (d) **Modal H200 (`$4.54/h`)**.
3. **From-Scratch Training Feasibility (Training Our Own Diffusion Architectures!):**
   - Compute exact training costs/wall-times for clean from-scratch research models (`15M–150M` parameters):
     - **Track D1:** Matched **Autoregressive vs Masked-Diffusion (MDLM / Block-Diffusion)** `25M–124M` Transformer on identical token data (`FineWeb` / `OpenWebText` / synthetic arithmetic & algorithmic reasoning panel — directly testing our Paper 2 v2 operators!).
     - **Track D2:** From-scratch **Continuous Flow-Matching DiT/SiT** (`20M–100M`) on low-cost structured mathematical/physics manifolds (2D Navier-Stokes / reaction-diffusion PDEs, spherical point configurations $S^{d-1}$, or CIFAR-10 / ImageNet-64) where ground-truth conservation laws & exact score Jacobians can be measured!
   - Include exact wall-time estimates on local RTX 3080 (`8 GB`), M1 Max (`32/64 GB` MPS/MLX), and Modal H200 (`$2–$15` per full ablation sweep).

## 2. Exact Mathematical Operator Bridge (`SOP-19` + Law 5 + `SOP-27` Recursive Bedrock Peel)
Strip all hype/poetry (`Stage A -> Stage B`) and test Raz's mathematical intuition rigorously — **zero smuggling, honest obstructions included!**
1. **Run `portal_ingest_interpose.py`** (`python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py"`) on the bare stripped diffusion operators (Gaussian Tweedie denoising resolvent, Fokker–Planck / reverse SDE / probability-flow ODE, Schur-complement time marginalization, bidirectional masked Gibbs/ELBO, adaLN-Zero conditioning) against all 7 `epistemic_rag.sqlite` pillars!
2. **Exact Mathematical Unifications (Verify With a Small Exact Zero-Float Python Script!):**
   - **Theorem D1 (Tweedie–Tikhonov Resolvent Equivalence):** For Gaussian prior $x_0 \sim \mathcal{N}(0, \Sigma)$ and forward channel $x_t = \alpha_t x_0 + \sigma_t \varepsilon$, prove and exact-$\mathbb{Q}$ verify that the Bayes-optimal MMSE denoiser $\mathbb{E}[x_0 \mid x_t] = \alpha_t \Sigma (\alpha_t^2 \Sigma + \sigma_t^2 I)^{-1} x_t$ IS LITERALLY our **Woodbury–Tikhonov spectral resolvent** (Paper 1 & Paper 2 v2's RMSNorm Jacobian!), with signal-to-noise schedule $\lambda(t) = \sigma_t^2/\alpha_t^2$ acting as a continuous Tikhonov regularization path from coarse (dominant eigenspace) to fine spectral modes!
   - **Theorem D2 (Continuous vs Discrete Readout Geometry Discriminator):** Compare our Paper 2 v2 exact operators on:
     - **Autoregressive LLM:** causal mask + final RMSNorm ($J_x = \rho^{-1}(I + xx^\top/(d\varepsilon))^{-1}$, radial annihilation) + Softmax–Hellinger Fisher curvature ($1/4$, non-cancelling).
     - **Discrete Masked dLLM (`Dream-7B` / `LLaDA` / `MDLM`):** bidirectional attention + iterative RMSNorm + Softmax–Hellinger across $T$ steps -> how does error/perturbation propagate across denoising steps? Does radial annihilation compound or reset via remasking?
     - **Continuous DiT / SiT (Flow Matching):** bidirectional attention + `adaLN-Zero` (timestep-conditioned scale/shift/gate!) + **linear continuous velocity readout (NO Softmax–Hellinger $1/4$ curvature!)** -> exact discriminator for separating RMSNorm geometry from Softmax Fisher geometry!
   - **Honest Obstructions (Law 4 & Law 5):**
     - Non-Gaussian multi-modal data makes the true score $\nabla \log p_t(x)$ strongly nonlinear (Tikhonov resolvent holds locally via score Jacobian / Laplace approximation, NOT globally!).
     - Parallel token unmasking in masked dLLMs introduces factorized-marginal correlation error (the exact reason autoregressive factorization exists!).
     - Continuous flow matching struggles with discrete symbolic/exact arithmetic unless bridged via latent/simplex/discrete diffusion.
3. **Write & `3×` Verify Exact Operator Check Script:**
   - Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/verify_diffusion_operators.py` (`0` bare `assert`s, `fractions.Fraction` exact-$\mathbb{Q}$ checks on Gaussian Tweedie = Woodbury–Tikhonov resolvent, SNR spectral filter monotonicity, continuous-time Markov Schur complement over 3-step denoising chain, and `adaLN-Zero` Jacobian radial/tangential structure!). Run `3×` across `-I -B`, `-I -O -B`, `-I -B -W error` and confirm byte-identical stdout!
4. **Mandatory `SOP-27` Recursive "Why?" Bedrock Peel (T1–T4 Sieve):**
   - Peel *"Why does diffusion feel mathematically closer to reality than left-to-right token generation, and where does that break down?"* down to certified bedrock (thermodynamic/Fokker–Planck reversibility, hierarchical spectral coarse-to-fine decomposition via SNR, iterative constraint satisfaction vs irreversible greedy commit — vs exact obstructions like discrete symbolic causality & compute/step tradeoffs).
5. **Top 3 Concrete, Falsifiable Stage-1 Experiments (With Exact Kill Gates!):**
   - **Exp 1 (Local Zero-Spend Probe):** Exact architectural + operator comparison on a tiny local open-weight dLLM (`MDLM`/`SEDD`) OR `Dream-v0-7B` vs `Qwen2.5-7B` architectural/weight inspection.
   - **Exp 2 (From-Scratch Innovation Sandbox — Our Own Architecture!):** Matched small `~25M–50M` AR vs Masked-Diffusion vs Continuous-Flow-DiT testbed applying our verified innovations (`ReLU²` PSD FFN removing SwiGLU gate-switches, value-residual skip paths from `train#6`, Tikhonov-resolvent / tangential-conditioned residual blocks, and Kronecker-preconditioned training/pruning!).
   - **Exp 3 (Exact Physics/Math Manifold Test):** Training a tiny continuous flow-matching DiT from scratch on a clean mathematical/physical dynamical system (exact conservation-law check + radial/tangential perturbation tomography!).

## 3. Outputs & Hygiene
- Full report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_DIFFUSION_LAB_BLUEPRINT.md`
- Exact script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/verify_diffusion_operators.py`
- Compact receipt (`<=18L`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19_DIFFUSION_PORTAL.md`
- ZERO weight downloads, ZERO paid spend, ZERO bare `assert`s!
