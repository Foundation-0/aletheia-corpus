# Task: Exact-Q (Zero-Float) Analysis of the INT4 vs FP4 (E2M1) Crest-Factor Crossover & FWHT + Fisher-Hessian Mixed-Format Selection (P670 x SiliQuant)

## Critical Pacing Rule
On your **VERY FIRST tool turn**, create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p670_int4_fp4_crossover/verify_p670_int4_fp4_crossover.py` and run it! Do NOT spend turns lecturing before running exact code. Keep total runtime under 180 seconds.

## Exact Mathematical Setup (ZERO FLOATS — `int` / `fractions.Fraction` ONLY! ZERO bare `assert`s!)
Define the two exact symmetric 4-bit rational codebooks on $[-1, 1]$ (exact `fractions.Fraction` levels):
1. **Symmetric `INT4` (15 levels, exact):**
   $$\mathcal{Q}_{\mathrm{INT4}} = \left\{ \frac{k}{7} : k \in \{-7, -6, \dots, 6, 7\} \right\}.$$
   Uniform step $\Delta_{\mathrm{INT4}} = \frac{1}{7}$, max quantization error on $[-1, 1]$ is $\frac{1}{14}$.
2. **Symmetric `FP4 (E2M1)` (15 levels, normalized to $[-1, 1]$ by dividing by $6$, exact):**
   $$\mathcal{Q}_{\mathrm{FP4}} = \left\{ 0, \pm \frac{1}{12}, \pm \frac{1}{6}, \pm \frac{1}{4}, \pm \frac{1}{3}, \pm \frac{1}{2}, \pm \frac{2}{3}, \pm 1 \right\}.$$
   (From exact E2M1 magnitudes $\{0, 0.5, 1, 1.5, 2, 3, 4, 6\} / 6$.)
   Notice: inside $[0, 1/3]$, `FP4` places **5** nonzero levels (max error $\frac{1}{24}$ on $[0, 1/3]$!), whereas `INT4` places only **2** ($\frac{1}{7}, \frac{2}{7}$, max error $\frac{1}{14}$!). Conversely, on $[1/2, 1]$, `FP4` has gaps $\frac{1}{6}$ and $\frac{1}{3}$ (max error $\frac{1}{6}$ at $\frac{5}{6}$!), whereas `INT4` keeps uniform max error $\frac{1}{14}$!

Given any nonzero rational channel vector $w \in \mathbb{Q}^d$ with scale $s = \|w\|_\infty > 0$, define exact nearest-level quantization (ties broken deterministically toward zero) $q_{\mathrm{INT4}}(w), q_{\mathrm{FP4}}(w) \in \mathbb{Q}^d$, and for any positive-definite rational input Hessian $H \in \mathbb{Q}^{d \times d}$ (including PC-WSC damped $H_a = H + a I$ with $a = \frac{3}{20} = 0.15$) and diagonal Fisher sensitivity $f \in \mathbb{Q}_{>0}^d$, define exact quadratic perturbation loss:
$$\mathcal{L}_H(\Delta w) = \Delta w^\top H \Delta w \in \mathbb{Q}_{\ge 0}, \qquad \mathcal{L}_{H, f}(\Delta w) = (\Delta w \odot f)^\top H (\Delta w \odot f) \in \mathbb{Q}_{\ge 0}.$$

## Hypotheses to Derive & Certify Exactly (Exact `Fraction` Arithmetic Only!)
1. **Theorem 1 — Exact Continuous-Density Crossover Intervals & Analytical Threshold:**
   - Compute exact piecewise-quadratic integral MSE over $[-1, 1]$ under **Uniform** density $p(u) = \frac{1}{2}$ (exact rational integrals $\int_{-1}^1 (u - q(u))^2 \frac{du}{2}$!):
     - Prove exact rational `MSE_INT4(Uniform)` vs `MSE_FP4(Uniform)` — `INT4` MUST strictly beat `FP4` on Uniform (compute exact ratio as reduced `Fraction`!).
   - Compute exact rational MSE for the **2-scale Spike+Bulk mixture** $(1-\epsilon)$ mass uniform on $[-r, r]$ + $\epsilon$ mass at $\pm 1$ (representing a channel with outlier crest factor controlled by bulk-to-peak ratio $r \in (0, 1]$!):
     - Solve **EXACTLY in $\mathbb{Q}$** for the critical bulk-to-peak crossover radius $r_* \in (0, 1)$ where $\mathrm{MSE}_{\mathrm{INT4}}(r) = \mathrm{MSE}_{\mathrm{FP4}}(r)$!
     - Verify explicitly: for $r < r_*$ (spiky/heavy-tailed channels, high crest factor $\kappa > \kappa_*$), `FP4` strictly beats `INT4`; for $r > r_*$ (flat/rotated channels, low crest factor $\kappa < \kappa_*$), `INT4` strictly beats `FP4`!
     - Also compute exact piecewise-quadratic **Triangular** and **Piecewise-Exponential/Laplace-matched** discrete-histogram rational MSE ratios!
2. **Theorem 2 — Exact Hadamard (`FWHT`) Regime Flip ($d = 16, 32, 64$):**
   - Using exact integer Walsh–Hadamard matrices $H_d \in \{-1, +1\}^{d \times d}$ ($H_d^2 = d I_d$, so $w' = H_d w$ preserves squared norm up to exact integer factor $d$ with ZERO square roots!):
   - Construct explicit spiky channels $w \in \mathbb{Z}^d$ ($d = 16, 32, 64$) where BEFORE Hadamard rotation `FP4` beats `INT4` by a wide exact rational margin (e.g., `> 2x` lower MSE!), and AFTER exact Hadamard rotation $w' = H_d w$, `INT4` beats `FP4` by a wide exact rational margin!
   - **CRITICAL CHECK (Counter-Example / Non-Collapse!):** Prove that Hadamard rotation does **NOT** make EVERY channel favor `INT4`! Specifically, if $w$ is itself a Walsh–Hadamard basis vector (or sparse combination of 1–2 Walsh rows, e.g. a DC / structured-band channel!), $H_d w$ is a **1-sparse spike** (`crest = sqrt(d)`), so AFTER Hadamard rotation `FP4` beats `INT4` (or both are exact for 1-spike, while a 1-Walsh + small-noise channel has **inverted regime**: `INT4` beats `FP4` BEFORE rotation, and `FP4` beats `INT4` AFTER rotation!). Verify this exact **Hadamard Dual-Inversion Theorem**!
3. **Theorem 3 — Exact Fisher-Hessian Mixed-Format Gain (`FH-MFQ`) & `PC-WSC` ($H_a = H + aI$) Interaction:**
   - Over a multi-channel weight matrix $W \in \mathbb{Q}^{m \times d}$ ($d = 16$, $m = 12$ channels spanning flat, moderate, spiky, and Walsh-aligned regimes) with an ill-conditioned exact rational input Hessian $H = X^\top X$ (condition number $> 10^3$) and damped `PC-WSC` Hessian $H_a = H + \frac{3}{20} I$:
   - Compare exact total Hessian-weighted quantization error $\sum_i \mathcal{L}_H(\Delta W_i)$ across 4 exact schemes:
     (i) pure `INT4`, (ii) pure `FP4`, (iii) pure `INT4` post-FWHT, (iv) pure `FP4` post-FWHT, (v) **unweighted Euclidean mixed (`MSE`-selected)** vs (vi) **exact Fisher-Hessian mixed (`FH-MFQ`)** both before and after FWHT!
   - Prove with an explicit exact rational witness channel that **unweighted Euclidean MSE selection (`INT4` vs `FP4`) can pick the WRONG format for a spiked-Hessian direction**, whereas **exact Hessian/Fisher selection (`FH-MFQ`) strictly reduces $\Delta w^\top H \Delta w$**, AND verify how `PC-WSC` damping $H_a = H + \frac{3}{20} I$ stabilizes the format decision boundary!

## Outputs Required
Write inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p670_int4_fp4_crossover/`:
1. `verify_p670_int4_fp4_crossover.py`: standalone, zero floats, zero bare `assert`s (explicit `if not cond: raise ValueError(...)`), writing `P670_INT4_FP4_CERT.json` via `Path(__file__).resolve().parent` (ZERO hardcoded `/home/` paths!), sorted deterministic JSON with `"all_checks_passed": true`.
2. Verify `3x -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) produces bit-identical SHA-256 of `P670_INT4_FP4_CERT.json`.
3. `FINDINGS.md` (`<=30L`): exact rational `MSE_INT4(Uniform)` vs `MSE_FP4(Uniform)`, exact crossover radius $r_*$, exact Hadamard Regime Flip & Dual-Inversion witnesses, exact `FH-MFQ` vs unweighted MSE counterexample, `PC-WSC` interaction, and SHA-256 receipt.
4. Receipt file `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p670_int4_fp4_receipt.txt`.
