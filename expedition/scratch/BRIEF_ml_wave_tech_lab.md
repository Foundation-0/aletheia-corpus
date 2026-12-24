# Worker Brief: `ml-wave-tech-lab` — Applying `LPI-14`/`LPI-15` Pulsed Continuum Waves to ML Work & Tech (`PC-WSC` / `SiliQuant` / `Muon` / `SGQ4-RLVR`)

## Profile & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (and `apros` skill `$HOME/.agents/skills/apros/SKILL.md` for PR prose).
- **STRICT `H4` (`0` Claude):** ML optimization, quantization, and RLVR — ZERO Claude CLIs/models.
- **HOST RAM & SPEND GUARD:** Pure CPU NumPy/SciPy + exact `fractions.Fraction` oracle (`< 1.5 GiB` RAM, `$0` cloud spend, `0` multi-GB model loads, `PYTHONDONTWRITEBYTECODE=1`, `0` `__pycache__`).
- **SOP-11b (Build-in-Public PR-First):** Inspect local `[REDACTED_SECRET:unix_home_path]/Projects/pc-wsc` (or `Moissanite-Labs/pc-wsc` — check existing PR `#5` / `main` so we branch cleanly with zero conflicts!) and ship a clean Build-in-Public PR (`0` internal IDs like `LPI-14`/`Track S*`/`SOP-*`/`#7xxx`, `0` `/home/<user>` paths, `0` secrets).

## Scientific & ML Engineering Mission (Honest Law-2/3/4 Evaluation — NO Lossy Cheating!)
Translate our verified `LPI-14` (`math0#83`, `continuum#44`) and `LPI-15` theorems into **three concrete, benchmarked ML technologies** with zero-shared-code exact-$\mathbb{Q}$ oracles and `B >= 200` matched nulls:

### M1 — Optimizer / Preconditioner Tech: **Wishart–Möbius Pulsed Whitening (`W_a` & `P_sphere o W_a`) vs Muon Newton–Schulz & Jacobi/Shampoo**
- **Exact Hypothesis:** Standard Muon / Newton–Schulz ($X_{t+1} = \frac{3}{2} X_t - \frac{1}{2} X_t^3$, or quintic Muon polynomial) **diverges** if $\sigma_{\max} > \sqrt{3}$ (requiring Frobenius rescaling $X/\|X\|_F$ that slows small-eigenvalue recovery on high-$\kappa$ matrices). Our Wishart–Möbius pulse $f_a(\lambda) = \lambda/(\lambda + a)$ ($0 < a < 1$, plus braided `P_sphere o W_a` erasing $a_c=1$) is **unconditionally globally convergent for ALL $\lambda \in (0, \infty)$** and monotonically contracts $\kappa$ on every pulse!
- **Benchmark:** Compare `(1) Wishart–Möbius W_a (a=0.15, adaptive a)`, `(2) Braided P_sphere o W_a`, `(3) Standard Muon Newton–Schulz (cubic + quintic, with & without Frobenius norm)`, and `(4) Jacobi / Ridge-1-shot` on:
  - Ill-conditioned gradient/Hessian matrices ($\kappa \in \{10^2, 10^4, 10^6\}$, spiked power-law spectra mimicking transformer layers & `NeDO` `1000x` stiffness!);
  - Measure $\kappa_t$, effective rank, downstream **Preconditioned CG / SGD convergence iterations** to $10^{-6}$ residual, AND **stability boundary when spectral norm is mis-estimated** ($\sigma_{\max} \in [1.5, 100]$).
  - Report exact FLOP/inversion trade-off honestly (where matrix-free Newton–Schulz beats dense $(S+aI)^{-1/2}$ on wall time vs where low-rank/Woodbury/block-Möbius wins on $\kappa$, stability, and iterations!).

### M2 — Reconstructible 3-Bit Quantization Tech (`PC-WSC` / `SiliQuant`): **Invertible Pulsed Preconditioning & Sparse-Outlier Split**
- **CRITICAL HONESTY RULE:** Do NOT cheat by throwing away outliers! Measure **TRUE end-to-end reconstructed layer output error $\|X(W - \hat{W})\|_F^2$ and output SQNR (dB)** at 3-bit and 2-bit on spiked heavy-tailed transformer-like weights + correlated activations $X$ (`H = X^T X`):
  1. **Multi-Pulse `PC-WSC` Hessian (`k=1` vs `k=2, 3` Möbius-pulsed $H_a$):** Does pulsing $H_a$ improve 2-bit/3-bit GPTQ/Cholesky output SQNR on rank-deficient/ill-conditioned $H$ without Wishart collapse?
  2. **Invertible Strang-Split `(D^{1/2} Q D^{1/2})` vs `(W D) H_8` (`siliquant#146`) vs Legacy `(W H_8) D`:** Exact reconstructible comparison on heteroscedastic channels!
  3. **Exact Lossless-Outlier Split + Pulsed Dense Core ($W = W_{\mathrm{dense}} + S_{\mathrm{sparse}}$, `<=2%` sparse budget matching `U-3` `G&A`!):** Reconstructs $\hat{W} = \hat{W}_{\mathrm{dense}} + S_{\mathrm{sparse}}$ cleanly — compare against raw RTN, 1-shot Hadamard/CW, and 1-shot sparse-split!

### M3 — `SGQ4` / `RLVR` Stabilization (`U-1 × U-2 × LPI-15`): **Strang-Symmetric Policy/KL-Ref Update + R3 Causal Horizon (`A_safe`) + `DetReduce-TSD`**
- Build a clean CPU multi-seed (`B=200` seeds) RLVR tabular/contextual-bandit + reward-tampering simulator comparing:
  - Standard Lie–Trotter GRPO (naive advantage + asymmetric sequential ref/policy step);
  - `A_safe` (`R3` causal horizon, `0/6,561` zero-pass inversion) + `DetReduce-TSD` (`r_t == 1.0`);
  - **Symmetric Strang-Split Policy/KL-Ref Pulse** ($\frac{1}{2}\text{KL-ref} \to \text{policy}(A_{\mathrm{safe}}) \to \frac{1}{2}\text{KL-ref}$) vs Lie–Trotter on **policy oscillation, tamper rate, Pass@8 proxy, and KL-drift stability**!

### Verification & Shipping
- Independent exact-$\mathbb{Q}$ (`fractions.Fraction`) cross-oracle verifying Newton–Schulz divergence at $\sigma=2 > \sqrt{3}$ vs Möbius global contraction, invertible Strang reconstruction identity `0/1` error, sparse-split exact bit budget, and Strang RLVR symmetry.
- `3x` Python matrix (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s), `aletheia audit-check` PASS (`PYCACHE=0`).
- Open Build-in-Public PR on `Moissanite-Labs/pc-wsc` (branch cleanly off `main` / zero conflict with `#5`, `apros` prose, `0` internal IDs) + write repo `FINDINGS.md` (`<=30L`) AND `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ML_WAVE_TECH_DEC08.md` (`<=30L`).
- Post `[done]` (`<=8L`, `<=1,500 B`) + `swarm_wait` in the same final turn.
