# Task: Pure-Mathematics & Lean 4 Formalization — Spherical LLG Contraction, Dyadic Rounding Stability, and Causal 1D Exponential-Sum (Ewald) Semigroups

**Scope:** Pure differential geometry, dynamical systems, numerical analysis, harmonic analysis, and Lean 4 formal verification (`--scope pure-lean`). Do NOT touch any GPU or non-math code.

## Mathematical Objectives
Build a self-contained, zero-`sorry`, zero-custom-axiom Lean 4 formalization + exact rational/floating numerical oracle (`3x -I` R4 clean, `0` bare `assert`s, `PYCACHE=0`) + concise `PROOFS.md` & `README.md` under:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_llg_ewald_lean/`
(structured cleanly so it can be added straight into `Foundation-0/math0/studies/llg-sphere-contraction-and-causal-ewald/`!).

### Theorem Family 1 — Exact Sphere Invariance & Discrete Cayley–Rodrigues Preservation ($S^2$ & $S^{d-1}$)
1. **Continuous LLG Norm Identity:** For $s, H \in \mathbb{R}^3$ and $\gamma, \alpha \in \mathbb{R}$, let
   $$F_{\text{LLG}}(s, H) = -\gamma\,(s \times H) - \alpha\,(s \times (s \times H)).$$
   Prove exact orthogonality $s \cdot F_{\text{LLG}}(s, H) = 0$ identically (hence $\frac{d}{dt}\|s\|^2 = 0$ along every trajectory, preserving $S^2$ without external radial projection/normalization).
2. **Exact Energy Lyapunov Inequality:** Prove
   $$(-H) \cdot F_{\text{LLG}}(s, H) = -\alpha\,\|s \times H\|^2 \le 0 \quad (\forall \alpha \ge 0)$$
   with equality iff $s \parallel H$ (exact alignment equilibria $s = \pm H/\|H\|$).
3. **Exact Discrete Algebraic Sphere Preservation (Cayley / Midpoint Step):** Prove in Lean 4 that for ANY skew-symmetric matrix $A^\top = -A$ (or 3D cross-product operator $A v = \omega \times v$), the Cayley transform $C(A) = (I - \tfrac{h}{2}A)^{-1}(I + \tfrac{h}{2}A)$ satisfies $\|C(A) s\|_2^2 = \|s\|_2^2$ algebraically (prove the 3D Rodrigues/Cayley rational formula explicitly in Lean 4 over $\mathbb{R}$ AND exact $\mathbb{Q}$: $s' = s + \frac{2}{1 + \|\Omega\|^2}(\Omega \times s + \Omega \times (\Omega \times s))$ satisfies $\|s'\|^2 = \|s\|^2$ identically for ALL $\Omega, s \in \mathbb{R}^3$!).
4. **Local Contraction Exponent ($\lambda_L < 0$):** Prove the exact linearized stability / discrete contraction bound near the stable equilibrium $s_* = H/\|H\|$ when $\alpha > 0$: for tangent perturbations $\delta \perp s_*$, the continuous tangential flow contracts at exact rate $-\alpha \|H\|$, and compute the exact discrete step contraction factor $q(h, \alpha, \gamma, \|H\|) < 1$ for explicit step-size window $h > 0$.

### Theorem Family 2 — Exact Multi-Iterate Dyadic Rounding (Fixed-Point `Q1.15` Stability) Banach Theorem
Let $(X, d)$ be a metric space, $F: X \to X$ be $q$-Lipschitz ($d(F(x), F(y)) \le q\, d(x, y)$), and let $\tilde{F}: X \to X$ be ANY perturbed / dyadic-rounded map satisfying $d(\tilde{F}(x), F(x)) \le \delta$ for all $x \in X$ (e.g., $\delta = 2^{-15}$ for signed `Q1.15` fixed-point arithmetic).
1. **Exact Finite-Depth Error Bound (Lean 4):** Prove by induction for all $K \in \mathbb{N}$:
   $$d(\tilde{F}^K(x_0), F^K(x_0)) \le \delta \sum_{j=0}^{K-1} q^j.$$
2. **Uniform Depth-Independent Stability for Contracting Maps ($0 \le q < 1$, Lean 4):** Prove
   $$d(\tilde{F}^K(x_0), F^K(x_0)) \le \frac{\delta}{1 - q} \quad \forall K \in \mathbb{N},$$
   showing depth-independent error control as $K \to \infty$ (the exact structural mechanism behind zero degradation under fixed-point rounding when $\lambda_L = \ln q < 0$).
3. **Sharp Exponential Amplification Lower Bound for Expanding Maps ($q > 1$, Lean 4):** Construct the explicit witness ($F(x) = q x$, $\tilde{F}(x) = q x + \delta$) proving $d(\tilde{F}^K(0), F^K(0)) = \delta \frac{q^K - 1}{q - 1}$ is achieved with equality — explaining why positive Lyapunov exponent ($\lambda_L > 0$) inevitably blows up depth extrapolation.
4. **Geodesic Kick Recovery Certificate (Lean 4):** If a kick of size $\varepsilon$ is injected at iterate $k_0$, after $\Delta k$ iterates under $q$-contraction the residual fraction is $\le q^{\Delta k}$ (recovery fraction $\ge 1 - q^{\Delta k}$).

### Theorem Family 3 — Causal 1D Ewald / Exponential-Sum Semigroup Decomposition
Consider a causal discrete convolution $(K * u)_t = \sum_{j=1}^t K(j)\, u_{t-j}$ where $K$ is decomposed into a finite-support real-space core $K_{\text{short}}$ ($j \le W$) plus a smooth rank-$M$ causal exponential/phasor tail $K_{\text{long}}(j) = \sum_{m=1}^M c_m \lambda_m^{j-1}$ ($|\lambda_m| < 1$ or $\lambda_m \in \mathbb{C}$, $|\lambda_m| \le 1$):
1. **Exact $O(M)$ Semigroup Recurrence (Lean 4):** Prove by induction that the state update $S_t^{(m)} = \lambda_m S_{t-1}^{(m)} + u_{t-1}$ ($S_0^{(m)} = 0$) satisfies
   $$\sum_{m=1}^M c_m S_t^{(m)} = \sum_{j=1}^t K_{\text{long}}(j)\, u_{t-j} \quad \forall t \in \mathbb{N}$$
   identically (zero truncation error, exact $O(1)$ per-step update cost independent of horizon $t$).
2. **Exact $\ell^1$-to-$\ell^\infty$ Error Transfer Bound (Lean 4):** If an exact long-range kernel $K_{\text{exact}}$ (e.g. $j^{-\beta}$ or $1/(j+a)$) is approximated by $K_{\text{short}} + K_{\text{long}}$ with tail error $\varepsilon_1 = \sum_{j=1}^T |K_{\text{exact}}(j) - (K_{\text{short}} + K_{\text{long}})(j)|$, then for any bounded sequence $\|u\|_\infty \le B$, $|(K_{\text{exact}} * u)_t - ((K_{\text{short}} + K_{\text{long}}) * u)_t| \le \varepsilon_1 B$.
3. **Exact Rational Python Verification Oracle (`verify_llg_ewald.py`):** Verify exact $\mathbb{Q}$ (`fractions.Fraction`) Rodrigues/Cayley sphere invariance, Banach contraction vs expanding witness, and compute an explicit high-accuracy Prony/Gauss-Legendre 1D causal Ewald exponential-sum fit for $K(j) = j^{-1}$ and $j^{-1/2}$ on $j \in [1, 4096]$ with `M = 4, 8, 12` modes (reporting exact $\ell^\infty$ and $\ell^1$ error vs sliding-window truncation!). Must pass `3x -I` R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) with `0` bare `assert`s!

## Verification & Receipt
- Inspect an existing Lean 4 toolchain in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0` (use its exact `lean-toolchain` / lake setup or standalone `lean` / `lake build` + `#print axioms` on EVERY theorem verifying ONLY standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` and **ZERO `sorry` / `sorryAx`**!).
- Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` `OK`.
- Write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS56_LLG_EWALD_LEAN_RECEIPT.md` listing every proved Lean 4 theorem name, exact axiom printouts, numerical oracle results, and SHA-256 checksums.
