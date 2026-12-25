# Task: Lean 4 + Exact-Q Formalization of the al-Tusi Couple, al-Kashi Cubic Contraction, Nuisance-Whitened Schur Determinant Gain & Partial-Isometry Stiefel Rank Obstruction

## Objective & Domain Purity
Construct a self-contained, publication-grade pure mathematics study in Lean 4 (`v4.36.0`, Mathlib `v4.36.0`) + an independent zero-shared-code exact rational Python verification oracle (`int`, `fractions.Fraction`, ZERO floats, ZERO bare `assert`s), laid out cleanly for `Foundation-0/math0/studies/tusi-kashi-schur-stiefel-geometry/` inside your current working directory (`$PWD`).
- **Pure mathematics only:** Classical planar kinematics (hypocycloids), Banach fixed-point cubic contractions, positive-definite matrix Schur complements & Weinstein–Aronszajn determinant identities, and real Stiefel partial-isometry linear algebra.
- **Zero GPU usage.** Do NOT commit, push, or modify any existing repository.

## Required Theorem Families (Prove Everything Formally in Lean 4 — Zero `sorry`, Zero `admit`, Zero `native_decide`, Zero Custom Axioms)

### Family 1: The al-Tusi Couple (2:1 Counter-Rotating Harmonic Linearization & Non-Degeneracy Obstruction)
Define the general two-circle epicyclic/hypocyclic planar motion for radii $R > 0$, $r > 0$, and angular ratio $k \in \mathbb{R}$:
$$x(\theta) = (R - r)\cos\theta + r\cos\!\big((k - 1)\theta\big), \qquad y(\theta) = (R - r)\sin\theta - r\sin\!\big((k - 1)\theta\big).$$
Prove formally in Lean 4:
1. **Exact Rectilinear Collapse at the al-Tusi Ratio ($R = 2r, k = 2$):** For every $\theta \in \mathbb{R}$, $y(\theta) \equiv 0$ identically and $x(\theta) = 2r \cos\theta$, sweeping the exact diameter $[-2r, 2r]$ strictly along the $x$-axis via two uniform circular rotations!
2. **Exact Converse / Uniqueness of Linearization (within counter-rotating equal-radius harmonics):** For $R > 0, r > 0$ and $k = 2$, $y(\theta) = 0$ for all $\theta \in \mathbb{R}$ if and only if $R = 2r$; when $R \neq 2r$, the locus is a non-degenerate ellipse with exact semi-axes $|R|$ and $|R - 2r| > 0$ satisfying $\frac{x(\theta)^2}{R^2} + \frac{y(\theta)^2}{(R - 2r)^2} = 1$!
3. **Exact Complex-Phase Reformulation & 2D-to-1D Projection:** In $\mathbb{C}$, $z(\theta) = r e^{i\theta} + r e^{-i\theta} = 2r\cos\theta \in \mathbb{R}$ has exact imaginary cancellation for all $\theta$, while single-frequency rotation $e^{i\theta}$ never stays in $\mathbb{R}$ for $\theta \notin \pi\mathbb{Z}$ — explicitly linking counter-rotating complex phase pairs to real harmonic synthesis.
4. **Exact Velocity & Acceleration Law:** Prove via `HasDerivAt` that the al-Tusi point satisfies exact simple harmonic motion $\ddot{x}(\theta) + x(\theta) = 0$ with peak speed $2r$ at $\theta = \pi/2$ and zero speed at the turning points $\theta \in \{0, \pi\}$.

### Family 2: al-Kashi's Iterative Cubic Contraction for $\sin 1^\circ$
Consider the classical triple-angle identity $\sin(3\alpha) = 3\sin\alpha - 4\sin^3\alpha$ and the fixed-point map
$$T_c(x) = \frac{c + 4x^3}{3}$$
for parameter $c \in [0, 3/50]$ (where $c = \sin 3^\circ \approx 0.05233595624\dots < 3/50$).
Prove formally in Lean 4:
1. **Triple-Angle Fixed-Point Identity:** For every $\alpha \in \mathbb{R}$, $x = \sin\alpha$ is an exact fixed point of $T_{\sin(3\alpha)}$: $T_{\sin(3\alpha)}(\sin\alpha) = \sin\alpha$.
2. **Self-Mapping & Strict Contraction on $[0, B]$:** For any $B > 0$ with $4 B^2 < 1$ and any $c \in [0, 3B - 4B^3]$:
   - $T_c$ maps $[0, B]$ into $[0, B]$ (`maps_to_closed_interval`).
   - Exact Lipschitz contraction: $|T_c(x) - T_c(y)| \le (4 B^2)\, |x - y|$ for all $x, y \in [0, B]$ (prove exact factorization $T_c(x) - T_c(y) = \frac{4}{3}(x^2 + xy + y^2)(x - y)$!).
   - Specialization at $B = 1/50$: for $c \in [0, 3/50 - 4/50^3] = [0, 7496/125000]$ (note: verify whether $\sin 3^\circ \le 7496/125000 = 0.059968$ — YES, since $3^\circ = \pi/60 < 3.15/60 = 0.0525 < 0.059968$!), the contraction factor is strictly $q = 4 B^2 = 1/625$, giving exact geometric convergence $|T_c^n(x_0) - x^*| \le (1/625)^n |x_0 - x^*|$ and exact uniqueness of the fixed point in $[0, B]$!
   - **Finite-Precision Rounding Floor Bound:** For any perturbed iteration $\tilde{x}_{n+1} = T_c(\tilde{x}_n) + \epsilon_n$ with $|\epsilon_n| \le \delta$ staying in $[0, B]$, prove $|\tilde{x}_n - x^*| \le q^n |\tilde{x}_0 - x^*| + \frac{\delta}{1 - q}$ (at $q = 1/625$, $\frac{1}{1-q} = \frac{625}{624}$, amplifying rounding error by less than $0.161\%$!!).

### Family 3: Nuisance-Whitened Schur Determinant Gain ($D_s$-Optimality) & Exact `1002001/2001` Witness
Let $A \in M_m(\mathbb{R})$ and $B \in M_n(\mathbb{R})$ be symmetric positive definite (or block-partitioned SPD covariance matrices $\Sigma = \begin{pmatrix} \Sigma_{SS} & \Sigma_{SN} \\ \Sigma_{NS} & \Sigma_{NN} \end{pmatrix}$).
Prove formally in Lean 4:
1. **Weinstein–Aronszajn Sylvester Determinant Identity (Arbitrary Finite Dimensions $m, n$ over any Commutative Ring!):**
   $$\det(I_m + P Q) = \det(I_n + Q P)$$
   for ALL $P \in M_{m,n}(R)$ and $Q \in M_{n,m}(R)$!
2. **Schur Complement Determinant Product Rule for $2 \times 2$ Block Matrices:**
   $$\det \begin{pmatrix} A & B \\ C & D \end{pmatrix} = \det(A)\,\det(D - C A^{-1} B)$$
   (for invertible $A$, arbitrary finite block sizes $m, n$, over a field / commutative ring with $A$ a unit), plus the **Nuisance-Whitened Ratio Identity**:
   $$\frac{\det \begin{pmatrix} \Sigma_{NN} & \Sigma_{NS} \\ \Sigma_{SN} & \Sigma_{SS} \end{pmatrix}}{\det(\Sigma_{NN})} = \det\!\big(\Sigma_{SS} - \Sigma_{SN}\Sigma_{NN}^{-1}\Sigma_{NS}\big).$$
3. **Exact Precision Monotonicity (Loewner Order):** For symmetric positive-definite matrices $0 \prec \Sigma_1 \preceq \Sigma_2$ (or exact scalar/2x2/general PSD congruence proof cleanly stated with exact hypotheses!), whitening by a stronger correlated nuisance covariance strictly increases relative signal-to-nuisance precision compared to unwhitened isotropic diagonal approximation; AND prove the **exact rational $2\times 2$ correlated-nuisance witness** showing exact whitened vs unwhitened ratio equals `1002001/2001` (`= 500.7501249...`) — explicitly construct the exact rational matrix parameters (e.g. rank-1 correlated nuisance $N = \sigma^2 I + \rho v v^\top$ with exact rational $\sigma^2, \rho$, signal orthogonal to $v$, checking exact determinant/SNR ratio equals `1002001/2001` or documenting the exact rational family that attains `1002001/2001`!). Check the exact arithmetic cleanly: notice $1002001 = 1001^2$ and $2001 = 1000 + 1001 = 2 \cdot 1000 + 1$, e.g. $(1 + 1000)^2 / (1 + 2\cdot 1000) = 1002001 / 2001$!! Verify the exact $2\times 2$ covariance matrix with diagonal $1 + 1000$ and off-diagonal $1000$ (`det = (1001)^2 - 1000^2 = 2001`, diagonal product `= 1001^2 = 1002001`, so $\frac{\det(\mathrm{diag}(\Sigma))}{\det(\Sigma)} = \frac{1001^2}{2001} = \frac{1002001}{2001}$!!). Prove BOTH the general parametric identity $\frac{(1+\rho)^2}{1+2\rho}$ for $\Sigma(\rho) = \begin{pmatrix} 1+\rho & \rho \\ \rho & 1+\rho \end{pmatrix}$ ($\rho > -1/2$) AND its exact specialization at $\rho = 1000$ giving `1002001/2001`!

### Family 4: Partial-Isometry Stiefel Rank Obstruction ($d_{\mathrm{in}} < d_{\mathrm{hub}}$) & Ambient-to-Intrinsic Determinant Transfer
For integers $d_{\mathrm{in}}, d_{\mathrm{hub}} \in \mathbb{N}$ and a real matrix $Q \in M_{d_{\mathrm{hub}}, d_{\mathrm{in}}}(\mathbb{R})$:
Prove formally in Lean 4:
1. **Strict Rank Obstruction (`no_right_isometry_of_lt`):** If $d_{\mathrm{in}} < d_{\mathrm{hub}}$, there does **NOT** exist ANY matrix $Q \in M_{d_{\mathrm{hub}}, d_{\mathrm{in}}}(\mathbb{R})$ satisfying $Q Q^\top = I_{d_{\mathrm{hub}}}$! (Prove cleanly via rank bound $\operatorname{rank}(Q Q^\top) \le d_{\mathrm{in}} < d_{\mathrm{hub}} = \operatorname{rank}(I_{d_{\mathrm{hub}}})$, or trace/kernel argument!)
2. **Exact Characterization of Left Partial Isometries ($Q^\top Q = I_{d_{\mathrm{in}}}$):**
   Whenever $Q^\top Q = I_{d_{\mathrm{in}}}$:
   - $Q$ is norm- and inner-product-preserving: $\langle Q x, Q y \rangle = \langle x, y \rangle$ and $\|Q x\|_2 = \|x\|_2$ for all $x, y \in \mathbb{R}^{d_{\mathrm{in}}}$, hence $Q$ is injective!
   - The ambient operator $P := Q Q^\top \in M_{d_{\mathrm{hub}}}(\mathbb{R})$ is an **orthogonal projector**: $P^2 = P$, $P^\top = P$, and $\operatorname{tr}(P) = d_{\mathrm{in}}$!
   - **Complement-Kernel Decomposition:** Every $v \in \mathbb{R}^{d_{\mathrm{hub}}}$ splits orthogonally as $v = P v + (I - P) v$ with $\langle P v, (I - P) v \rangle = 0$, and $Q^\top v = 0 \iff P v = 0$.
   - **Exact Weinstein–Aronszajn Determinant Transfer:** For ANY $A \in M_{d_{\mathrm{in}}}(\mathbb{R})$ and scalar $\lambda \in \mathbb{R}$,
     $$\det(I_{d_{\mathrm{hub}}} + \lambda Q A Q^\top) = \det(I_{d_{\mathrm{in}}} + \lambda A)$$
     (immediate corollary of Family 3's Sylvester identity + $Q^\top Q = I_{d_{\mathrm{in}}}$!!), proving that lifting an intrinsic $d_{\mathrm{in}} \times d_{\mathrm{in}}$ operator into a higher-dimensional ambient space via a partial isometry $Q$ preserves the exact characteristic polynomial factor $\det(I + \lambda A)$ while acting as the identity on the $(d_{\mathrm{hub}} - d_{\mathrm{in}})$-dimensional orthogonal complement!

## Verification, Oracle & Packaging Requirements
1. Pin Lean `v4.36.0` and Mathlib `v4.36.0` (exact rev `fc4f59e5` from sibling studies so Mathlib builds fast from local cache).
2. `lake build` with `-DwarningAsError=true` -> rc 0, 0 warnings.
3. Run `leanchecker` one module per process on EVERY module + deliberately false negative control rejected.
4. Full axiom audit over ALL declarations: only `propext`, `Classical.choice`, `Quot.sound` (0 `sorry`/`admit`/`native_decide`/custom `axiom`).
5. Independent zero-shared-code exact Python oracle (`oracle.py`, pure `int`/`fractions.Fraction`, 0 floats, 0 bare `assert`s) testing all 4 families across 3 seeds, producing byte-identical `certificate.json` across `-I -B`, `-I -O -B`, `-I -B -W error`, plus mutation-killing verification (delete temporary mutant runner before hashing `SHA256SUMS`).
6. Clean `README.md`, `PROOFS.md`, `SHA256SUMS` (`sha256sum -c --strict SHA256SUMS` OK). ZERO `/home/<user>` paths, ZERO internal IDs, ZERO model/CLI names, ZERO ML terminology.
7. Write a concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS56_TUSI_KASHI_SCHUR_STIEFEL_RECEIPT.md`.
