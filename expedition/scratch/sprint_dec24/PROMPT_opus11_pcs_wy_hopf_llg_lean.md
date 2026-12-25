# Task: Lean 4 + Exact-Q Formalization of Projective Contractive Rank-1 Householder–WY Semigroups on CP^1 ≅ S^2 and Exact SL(2,C) Flow of the LLG ODE

## Objective & Domain Purity
Construct a self-contained, publication-grade pure mathematics study in Lean 4 (`v4.36.0`, Mathlib `v4.36.0`) + an independent zero-shared-code exact rational/Gaussian-rational Python verification oracle (`int`, `fractions.Fraction`, ZERO floats, ZERO bare `assert`s), laid out cleanly for `Foundation-0/math0/studies/projective-contractive-spinor-wy/` inside your current working directory (`$PWD`).
- **Pure mathematics only:** Complex linear algebra, projective geometry on $\mathbb{CP}^1 \cong S^2$ via the Hopf fibration, continuous-time ODEs on $S^2$, and non-unitary rank-1 WY factorizations in $M_n(\mathbb{C})$.
- **Zero GPU usage.** Do NOT commit, push, or modify any existing repository.

## Required Theorem Families (Prove Everything Formally in Lean 4 — Zero `sorry`, Zero `admit`, Zero `native_decide`, Zero Custom Axioms)

### Family 1: Non-Unitary Complex Rank-1 Contractive Householder Factors & Chronological WY Monoid in $M_n(\mathbb{C})$
For a unit vector $u \in \mathbb{C}^n$ ($\langle u, u \rangle = 1$), contraction radius $r \in [0, 1]$, and phase $\varphi \in \mathbb{R}$, define $\tau = 1 - r e^{i\varphi} \in \mathbb{C}$ and the rank-1 perturbed identity operator:
$$H(u; r, \varphi) = I_n - (1 - r e^{i\varphi}) u u^* = I_n - \tau u u^*.$$
Prove formally in Lean 4:
1. **Exact Eigenstructure & Orthogonal Complement Preservation:** $H(u; r, \varphi) u = r e^{i\varphi} u$, and for every $v \in \mathbb{C}^n$ with $\langle u, v \rangle = 0$, $H(u; r, \varphi) v = v$.
2. **Exact Norm-Contraction Identity & Defect Matrix:**
   - $H(u; r, \varphi)^* H(u; r, \varphi) = I_n - (1 - r^2) u u^*$.
   - $\|H(u; r, \varphi) v\|_2^2 = \|v\|_2^2 - (1 - r^2) |\langle u, v \rangle|^2 \le \|v\|_2^2$ for all $v \in \mathbb{C}^n$ and $r \in [0, 1]$.
   - Unitarity characterization: $H(u; r, \varphi)^* H(u; r, \varphi) = I_n \iff r = 1$ (for $r \ge 0$, unit $u$).
   - Exact real-scalar boundary: $\varphi = 0$ gives Hermitian PSD/contractive reflection-damping $I - (1-r)uu^*$; $\varphi = \pi, r = 1$ recovers classical Householder reflection $I - 2uu^*$.
3. **Exact Determinant & Product Contraction Law:**
   - $\det H(u; r, \varphi) = r e^{i\varphi}$ (prove via matrix determinant lemma or orthonormal basis completion in arbitrary finite dimension $n$!).
   - Consequently, for any sequence of factors, $\det\!\left(\prod_{k=1}^L H(u_k; r_k, \varphi_k)\right) = \prod_{k=1}^L r_k e^{i\varphi_k}$, proving both exact phase accumulation and the exact volume/rank-collapse law when $\prod r_k \to 0$.
4. **General Non-Unitary Chronological Compact-WY Factorization (BOTH Orderings + Boundary Qualification):**
   - Prove inductively for arbitrary $\tau_k \in \mathbb{C}$ and arbitrary vectors $u_k \in \mathbb{C}^n$ (NO unitarity hypothesis on $H_k$!):
     - **Left-multiplying / chronological order:** $H_m \cdots H_1 = I_n - U T_{\mathrm{low}} U^*$ where $T_{\mathrm{low}}$ is **lower-triangular** with explicit recursion $T_{\mathrm{low}}[k, k] = \tau_k$ and row-$k$ off-diagonal update $t_{k, 1..k-1} = -\tau_k (u_k^* U_{1..k-1}) T_{\mathrm{low}}^{(k-1)}$.
     - **Right-multiplying / standard LAPACK order:** $H_1 \cdots H_m = I_n - U T_{\mathrm{up}} U^*$ where $T_{\mathrm{up}}$ is **upper-triangular** with explicit recursion.
   - Prove the exact **non-unitary $T$-identity** generalizing the unitary $T + T^* = T^*(U^* U)T$ formula to arbitrary $\tau_k = 1 - r_k e^{i\varphi_k}$ (and explicitly prove the **counterexample / boundary obstruction** when some $u_j = 0$ or when $r_k < 1$ breaks the unitary identity $T + T^* = T^*(U^* U)T$!).
   - Prove explicit **order non-commutativity** ($H_2 H_1 \neq H_1 H_2$ whenever $\langle u_1, u_2 \rangle \neq 0$, $u_1 \not\parallel u_2$, $\tau_1, \tau_2 \neq 0$, with concrete witness).

### Family 2: Hopf Fibration $\pi: \mathbb{C}^2 \setminus \{0\} \to S^2 \subset \mathbb{R}^3$, Exact $\varphi$-Decoupling & Projective Contraction $\rho_{\mathrm{PCS}}$
Define the Hopf / Bloch projection $\pi: \mathbb{C}^2 \setminus \{0\} \to \mathbb{R}^3$ by
$$\pi(w_1, w_2) = \frac{1}{|w_1|^2 + |w_2|^2} \Big(2\operatorname{Re}(\overline{w_1} w_2),\; 2\operatorname{Im}(\overline{w_1} w_2),\; |w_1|^2 - |w_2|^2\Big).$$
Prove formally in Lean 4:
1. **Sphere Landing & Projective Invariance:** $\|\pi(w)\|_2^2 = 1$ for all $w \neq 0$, and $\pi(\lambda w) = \pi(w)$ for all $\lambda \in \mathbb{C} \setminus \{0\}$.
2. **SU(2) Equivariance (Spinor Double Cover):** For $U \in SU(2)$, $\pi(U w) = R(U) \pi(w)$ where $R(U) \in SO(3)$ (at minimum explicitly for diagonal phase rotations $\mathrm{diag}(e^{-i\varphi/2}, e^{i\varphi/2})$ giving $z$-axis rotation by $\varphi$, and general $SU(2)$ generators / full $SU(2) \to SO(3)$ homomorphism!).
3. **Exact Action of $H(e_2; r, \varphi) = \mathrm{diag}(1, r e^{i\varphi})$ ($r > 0$) on $S^2$:**
   Write $(x, y, z) = \pi(w)$ and $(x', y', z') = \pi(H(e_2; r, \varphi) w)$. Prove:
   - Exact denominator positivity: $(1 + r^2) + (1 - r^2) z > 0$ for all $r > 0$ and $z \in [-1, 1]$.
   - **Exact $\varphi$-Decoupling:**
     $$z' = \frac{(1 + r^2) z + (1 - r^2)}{(1 + r^2) + (1 - r^2) z},$$
     strictly **independent of $\varphi$**, while $(x', y')$ rotates by exact angle $\varphi$ and scales by $\frac{2r}{(1+r^2)+(1-r^2)z}$!
   - **Exact Projective Contraction Formula:**
     $$1 - z' = \rho_{\mathrm{PCS}}(r, z)\,(1 - z), \qquad \rho_{\mathrm{PCS}}(r, z) := \frac{2r^2}{(1 + r^2) + (1 - r^2) z}.$$
   - **Strict Monotonicity & Polar-Cap Uniform Contraction:** For $0 < r < 1$:
     - $\rho_{\mathrm{PCS}}(r, z) < 1$ strictly for every $z \in (-1, 1]$.
     - $\rho_{\mathrm{PCS}}(r, z)$ is strictly decreasing in $z$ on $[-1, 1]$, attaining minimum $r^2$ at the north pole $z = 1$ and maximum $1$ at the antipodal south pole $z = -1$.
     - On every polar cap $z \ge z_0 > -1$, the map preserves the cap ($z' \ge z \ge z_0$) and contracts chordal distance squared $\|s' - e_3\|^2 = 2(1 - z')$ uniformly with rate $\le \rho_{\mathrm{PCS}}(r, z_0) < 1$!
   - **Honest Global Obstruction (Antipodal Pole):** Prove that $z = -1$ (south pole) is a fixed point with $\rho_{\mathrm{PCS}}(r, -1) = 1$, and consequently the induced map on all of $S^2$ is **NOT** a global Banach contraction!
4. **Exact Comparison with Rational / Cayley & Implicit Midpoint Contraction Rates:**
   For step damping parameter $x > 0$ and $r = e^{-x} \in (0, 1)$ (note: prove algebraic/analytic inequalities cleanly):
   - Compare $r^2 = e^{-2x}$ (exact $\lim_{z\to 1} \rho_{\mathrm{PCS}}$) against the implicit-midpoint north-pole contraction factor $\left(\frac{1 - x/2}{1 + x/2}\right)^2$? Wait — check the sign and exact inequality carefully! Remember $(1-x/2)^2/(1+x/2)^2$ equals $0$ at $x=2$ and approaches $1$ as $x \to \infty$, while $e^{-2x} \to 0$ monotonically! Also compare against explicit Cayley-LLG's step-size stability wall ($x < 2$ vs unconditional stability of $e^{-2x} < 1$ for ALL $x > 0$!) and check the exact rational midpoint / Cayley-LLG formulas carefully — prove ONLY the EXACT true inequalities (e.g., where $e^{-2x}$ strictly beats rational Cayley/midpoint and where a rational Padé step overshoots zero at $x = 2$ and rebounds toward $1$ for $x > 2$!). Be 100% mathematically ruthless and honest if any naive comparison from an informal note fails for small $x$!

### Family 3: Exact Continuous-Time $\mathrm{SL}(2,\mathbb{C})$ Magnus-1 Lift of the Landau–Lifshitz–Gilbert (LLG) ODE on $S^2$
For constant field $H_0 = (0, 0, B)$ ($B \in \mathbb{R}$, and lifted to arbitrary $H_0 \in \mathbb{R}^3$ via $SU(2)$ conjugation!), damping $\alpha \in \mathbb{R}$, precession $\gamma \in \mathbb{R}$, consider the linear complex flow on $\mathbb{C}^2$:
$$w_1(t) = e^{\frac{1}{2}(\alpha - i\gamma) B t} w_1(0), \qquad w_2(t) = e^{-\frac{1}{2}(\alpha - i\gamma) B t} w_2(0)$$
(check the exact sign of $\gamma$ so $\dot{s} = -\gamma(s \times H_0) - \alpha(s \times (s \times H_0))$ holds with exact signs — verify every sign in Lean!).
Prove formally in Lean 4 (using Mathlib `HasDerivAt`):
1. **Exact Continuous-Time LLG ODE Theorem:** For every $w(0) \in \mathbb{C}^2 \setminus \{0\}$, $s(t) := \pi(w(t))$ is differentiable everywhere on $\mathbb{R}$ and satisfies the EXACT nonlinear Landau–Lifshitz–Gilbert ODE:
   $$\frac{d}{dt} s(t) = -\gamma\,(s(t) \times H_0) - \alpha\,(s(t) \times (s(t) \times H_0)).$$
2. **Exact Projective Identification with $H(e_2; r, \varphi)$:** For any step size $h > 0$ and $B > 0$, up to the nonzero scalar $e^{\frac{1}{2}(\alpha - i\gamma) B h}$ (which cancels identically under $\pi$), $w(t + h) = e^{\frac{1}{2}(\alpha - i\gamma) B h} H(e_2; e^{-\alpha B h}, \gamma B h)\, w(t)$, so the discrete step $\pi(H(e_2; e^{-\alpha B h}, \gamma B h) w)$ is **EXACTLY** the analytical time-$h$ flow of the continuous nonlinear LLG ODE — with **ZERO discretization error** and **ZERO CFL step-size limit**!
3. **General Field Direction via $SU(2)$ Conjugation:** For any unit vector $\hat{h} \in S^2$ and $U \in SU(2)$ with $R(U) e_3 = \hat{h}$, conjugating $H(e_2; r, \varphi)$ by $U$ yields $H(u_-; r, \varphi)$ where $u_- = U e_2$ is the $-1$-eigenspinor of $\hat{h} \cdot \sigma$, giving the exact flow along arbitrary constant field $H_0 = B \hat{h}$!
4. **Conserved vs Dissipated Quantities & Symplectic Precession Separation:** Prove explicitly that along the flow, $\|s(t)\|^2 \equiv 1$, $\frac{d}{dt}(s \cdot \hat{h}) = \alpha B (1 - (s \cdot \hat{h})^2) \ge 0$ (strictly independent of $\gamma$!), and that $\gamma = 0$ leaves every meridian plane through $\hat{h}$ invariant (exact meridian trapping), whereas $\gamma \neq 0$ rotates the azimuth strictly at rate $\gamma B$!

## Verification, Oracle & Packaging Requirements
1. Pin Lean `v4.36.0` and Mathlib `v4.36.0` (reuse existing Lake/Mathlib cache cleanly if available on this machine — check `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_stiefel_procrustes_info_lean/lake-manifest.json` for exact pinned rev `fc4f59e5`!).
2. Build cleanly from scratch (`lake build` with `-DwarningAsError=true` -> rc 0, 0 warnings).
3. Run `leanchecker` one module per process on EVERY module in the study + a negative control (deliberately false theorem rejected by `leanchecker`).
4. Run a full axiom audit over ALL declarations in the study: only `propext`, `Classical.choice`, `Quot.sound` (0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom `axiom`).
5. Write an independent zero-shared-code exact Python oracle (`oracle.py`, pure `int`/`fractions.Fraction`, ZERO floats, ZERO bare `assert`s) verifying all 3 families across 3 seeds, producing `certificate.json` bit-identically across `-I -B`, `-I -O -B`, and `-I -B -W error`, plus a mutation-killing check (do not leave temp mutant script in shipped files).
6. Write clean `README.md`, `PROOFS.md`, and `SHA256SUMS` (`sha256sum -c --strict SHA256SUMS` OK). ZERO `/home/<user>` paths, ZERO internal IDs, ZERO model/CLI names, ZERO ML terminology.
7. Write a concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS56_PCS_WY_HOPF_LLG_LEAN_RECEIPT.md` listing exact declaration/theorem counts, `leanchecker` module results, exact oracle check counts, mutation kill rate, AND an explicit **Qualifications** section flagging every exact edge case or subtle inequality boundary discovered during proof!
