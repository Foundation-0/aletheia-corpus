# Pure Mathematics Lean 4 Formalization Brief: Complex Householder-WY Reflections, Resonant Impulse Selectivity, and Product-Sphere Crest Bounds

You are working strictly in pure mathematics (linear algebra, unitary reflection groups, complex discrete dynamical systems, and Euclidean spherical geometry) in Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) with an independent zero-shared-code exact rational/algebraic Python verification oracle.

## Target Package Layout
Create a self-contained Lean 4 package inside the current working directory (`$HOME/Projects/expedition/scratch/sprint_dec24/opus56_householder_wy_escapement_lean/`), laid out cleanly for `Foundation-0/math0/studies/householder-wy-resonant-escapement/`. Do NOT commit or push to any git repo; leave all existing git repos clean.

Match the exact engineering & verification discipline of `opus56_d4_schureig_lean` (clean `lakefile.toml` / `lean-toolchain` matching `v4.36.0` + Mathlib `v4.36.0`, warnings treated as errors, zero `sorry`, zero `admit`, zero `native_decide`, zero custom `axiom`, `leanchecker` one module per process + negative control test, zero-float exact Python oracle passing `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s, zero `__pycache__`, `SHA256SUMS` verified).

## Mathematical Theorems to Formalize & Prove in Lean 4

### Part 1: Complex Householder Reflections & Compact WY Representation
1. **Unitary Characterization (`householder_unitary_iff`):**
   For a non-zero vector $u \in \mathbb{C}^d$ (or unit vector $\|u\|_2 = 1$) and scalar $\beta \in \mathbb{C}$, define the rank-1 perturbation $H(u, \beta) = I - \beta\, u u^*$.
   Prove that $H(u, \beta)$ is unitary ($H^* H = I$ and $H H^* = I$) if and only if
   $$\beta + \bar{\beta} = |\beta|^2 \|u\|_2^2.$$
   For $\|u\|_2 = 1$, prove this is equivalent to $|1 - \beta| = 1$ (so $\beta = 1 - e^{i\theta}$ for $\theta \in \mathbb{R}$), and prove the exact determinant $\det H(u, \beta) = 1 - \beta \|u\|_2^2$ (for unit $u$: $e^{i\theta}$, generalizing the real case $\beta=2, \det=-1$).
2. **Exact Spectral Action (`householder_eigen_action`):**
   For $\|u\|_2 = 1$, prove $H(u, \beta)\, u = (1 - \beta)\, u$ and for every $w \perp u$, $H(u, \beta)\, w = w$.
   Prove **Real-Limit Order-2 Obstruction vs Continuous Circle**: over $\mathbb{R}$, the only non-trivial unitary scalar is $\beta = 2$, forcing $H^2 = I$ (spectrum $\{-1, +1\}$); over $\mathbb{C}$, $H(u, 1 - e^{i\theta})$ realizes an arbitrary phase rotation on $\operatorname{span}(u)$ and satisfies the group law $H(u, 1 - e^{i\theta_1}) H(u, 1 - e^{i\theta_2}) = H(u, 1 - e^{i(\theta_1+\theta_2)})$.
3. **Bischof-Van Loan Compact WY Representation (`householder_product_wy`):**
   For any finite sequence of vectors $u_1, \dots, u_r \in \mathbb{C}^d$ and scalars $\beta_1, \dots, \beta_r \in \mathbb{C}$, prove inductively that the ordered product
   $$Q_r = \prod_{j=1}^{r} (I - \beta_j u_j u_j^*) = I - U_r T_r U_r^*,$$
   where $U_r \in \mathbb{C}^{d \times r}$ has columns $u_1, \dots, u_r$ and $T_r \in \mathbb{C}^{r \times r}$ is explicitly upper-triangular given by the recurrence
   $$T_1 = [\beta_1], \qquad T_{k+1} = \begin{pmatrix} T_k & -\beta_{k+1} T_k U_k^* u_{k+1} \\ 0 & \beta_{k+1} \end{pmatrix}$$
   (using the exact convention matching your left/right product order; state the order explicitly!).
   Also prove that if each factor is unitary, then $Q_r$ is unitary and $T_r + T_r^* = T_r^* (U_r^* U_r) T_r$ (the exact compact WY orthogonality identity!).
4. **Associative Ket-Bra Reassociation (`ket_bra_reassociation` & Exact Operation Crossover):**
   Prove the exact algebraic identity over any finite-dimensional real or complex inner-product space (or `Fin n`, `Fin d` matrices):
   $$\sum_{j=1}^{n} v_j \langle k_j, q_i \rangle = \left(\sum_{j=1}^{n} v_j k_j^*\right) q_i$$
   for all $i \in \{1, \dots, m\}$, and prove the exact exact-integer operation-count theorem comparing pairwise evaluation ($m n (2d)$ scalar ops) against associative reassociation ($n d^2 + m d^2$ or exact bilinear multiply-add count): derive and prove the sharp threshold where associative form strictly wins.

### Part 2: Discrete Complex Oscillator & Resonant Impulse-Train Selectivity (The Escapement / Pulsed-NMR Law)
Consider the discrete linear recurrence on $\mathbb{C}$ with damping $\gamma > 0$, angular frequency $\omega \in \mathbb{R}$, coupling $\alpha \in \mathbb{C}$, and binary impulse sequence $p : \mathbb{N} \to \{0, 1\}$:
$$z_0 = 0, \qquad z_{t+1} = \lambda z_t + \alpha p_t, \qquad \lambda = e^{-\gamma} e^{i\omega} \in \mathbb{C}.$$
1. **Closed-Form Convolution & Uniform Bounded-Input Bounded-Output Envelope (`oscillator_bibo_bound`):**
   Prove $z_T = \alpha \sum_{t=0}^{T-1} \lambda^{T-1-t} p_t$ and the uniform bound
   $$\|z_T\| \le \frac{\|\alpha\|}{1 - e^{-\gamma}} \quad \forall T \in \mathbb{N}, \; \forall p : \mathbb{N} \to \{0, 1\}.$$
2. **Exact Periodic Steady-State Amplitude (`periodic_impulse_amplitude`):**
   For a periodic impulse train of period $P \ge 1$ ($p_t = 1$ iff $P \mid t$), prove the closed-form geometric limit right after the $m$-th impulse:
   $$\lim_{m \to \infty} \|z_{mP+1}\| = \frac{\|\alpha\|}{|1 - e^{-\gamma P} e^{i\omega P}|} = \frac{\|\alpha\|}{\sqrt{1 - 2 e^{-\gamma P}\cos(\omega P) + e^{-2\gamma P}}}.$$
3. **Monotonicity Obstruction of the Flat Real Limit ($\omega = 0$) (`real_limit_monotone_obstruction`):**
   Prove that when $\omega = 0$, the steady-state amplitude $A_0(P) = \frac{\|\alpha\|}{1 - e^{-\gamma P}}$ is strictly decreasing in $P \ge 1$. Hence no real leaky integrator ($\omega = 0$) can exhibit a bandpass resonant maximum at any period $P^* \ge 2$ (it is strictly low-pass/high-rate monotone).
4. **Resonant Selectivity Theorem ($\omega = 2\pi / P^*$) (`resonant_period_selectivity`):**
   For even target period $P^* = 2h \ge 2$ and $\omega = 2\pi / P^*$:
   - Prove constructive phase alignment at $P = P^*$ gives $A_\omega(P^*) = \frac{\|\alpha\|}{1 - e^{-\gamma P^*}}$.
   - Prove destructive anti-phase alignment at half-period $P = h = P^*/2$ gives $A_\omega(h) = \frac{\|\alpha\|}{1 + e^{-\gamma h}}$.
   - Prove the exact **Bandpass Inversion Inequality**: whenever $e^{-\gamma h} > \frac{\sqrt{5}-1}{2}$ (wait — verify the exact sharp threshold! Solve $\frac{1}{1 - r^2} > \frac{1}{1 + r} \iff 1 + r > 1 - r^2 \iff r + r^2 > 0$, which holds for ALL $r = e^{-\gamma h} \in (0, 1)$!! Even better: prove the EXACT selectivity ratio
     $$\frac{A_\omega(P^*)}{A_\omega(P^*/2)} = \frac{1 + e^{-\gamma h}}{1 - e^{-2\gamma h}} = \frac{1}{1 - e^{-\gamma h}} > 1 \quad \forall \gamma > 0, \; \forall h \ge 1!$$
     Wait — check that algebra carefully! $1 - r^2 = (1 - r)(1 + r)$, so $\frac{1+r}{1-r^2} = \frac{1}{1-r} > 1$ for EVERY $\gamma > 0$! That means a complex resonant carrier beats the half-period impulse train by an arbitrarily large Q-factor $\frac{1}{1 - e^{-\gamma h}} \sim \frac{1}{\gamma h}$ as $\gamma h \to 0^+$, whereas the flat real limit $\omega=0$ ALWAYS has $A_0(P^*) / A_0(h) = \frac{1}{1 + e^{-\gamma h}} < 1$!! Prove BOTH exact identities and their exact quotient $\frac{A_\omega(P^*)/A_\omega(h)}{A_0(P^*)/A_0(h)} = \frac{1 + e^{-\gamma h}}{1 - e^{-\gamma h}} = \coth(\gamma h / 2)$!!).

### Part 3: Product-Sphere Crest-Factor Ceiling & Uniform-Grid Rounding Bound
1. **Exact Product-Sphere $\ell_\infty / \ell_2$-RMS Crest Factor Ceiling (`product_sphere_crest_bound`):**
   Let $x = (x^{(1)}, \dots, x^{(m)}) \in (\mathbb{R}^k)^m$ with $k \ge 1, m \ge 1$ such that every block lies on the unit sphere $\|x^{(b)}\|_2 = 1$.
   Define the root-mean-square amplitude $\operatorname{RMS}(x) = \sqrt{\frac{1}{mk} \sum_{b=1}^m \|x^{(b)}\|_2^2}$.
   Prove:
   - $\operatorname{RMS}(x) = \frac{1}{\sqrt{k}}$ identically (independent of $m$ and the state!).
   - $\max_{b, j} |x^{(b)}_j| \le 1$, hence the global crest factor satisfies
     $$\frac{\max_{b, j} |x^{(b)}_j|}{\operatorname{RMS}(x)} \le \sqrt{k},$$
     with exact equality attained whenever at least one block is a standard basis vector $\pm e_j$.
   - Specialize explicitly to the Bloch sphere $S^2$ ($k = 3$): prove the exact bound $\sqrt{3}$ and the exact rational bracket $1732/1000 < \sqrt{3} < 1733/1000$ (so the worst-case crest factor is hard-capped at $\sqrt{3} \approx 1.73205$, independent of ambient dimension $mk$!).
   - Contrast with an unconstrained unit sphere $S^{mk-1}$ of the same total dimension $N = mk$: prove that the sharp crest factor on $S^{N-1}$ is $\sqrt{N} = \sqrt{mk}$, so decomposing $S^{mk-1} \to (S^{k-1})^m$ cuts the worst-case crest factor by an exact factor of $\sqrt{m}$.
2. **Uniform Grid Rounding Error Bound on Product Spheres (`sphere_uniform_grid_error`):**
   For any integer grid resolution $L \ge 1$ on $[-1, 1]$ with step $\Delta = 1/L$ (so each coordinate $c \in [-1, 1]$ rounds to a grid point $\hat{c}$ with $|\hat{c} - c| \le \frac{1}{2L}$), prove:
   - Exact per-block Euclidean distortion bound $\|\hat{x}^{(b)} - x^{(b)}\|_2 \le \frac{\sqrt{k}}{2L}$.
   - Exact relative MSE / signal-to-rounding-noise bound on $(S^{k-1})^m$:
     $$\frac{\|\hat{x} - x\|_2^2}{\|x\|_2^2} \le \frac{k}{4 L^2},$$
     independent of the number of blocks $m$! Specialize to $k = 3, L = 127$ (exact rational bound $\frac{3}{4 \cdot 127^2} = \frac{3}{64516} < 4.65 \times 10^{-5}$).

## Independent Oracle & Verification Checklist
1. Build an independent exact rational/symbolic Python oracle (`verify_oracle.py`, zero floats, zero bare `assert`s, `fractions.Fraction`, `int`, exact arithmetic over $\mathbb{Q}[i]$ for Part 1, algebraic identities & rational bounds for Parts 2 & 3) verifying random deterministic seeds `1, 2, 3` + boundary cases + single-edit mutant checks (temporary script, not shipped).
2. Run `lake build` from a clean build, `#print axioms` on EVERY headline theorem, `leanchecker` one module per process + deliberately false negative-control theorem, Python oracle under `-I -B`, `-I -O -B`, `-I -B -W error`, and `sha256sum -c SHA256SUMS`.
3. Write a concise, mathematically honest receipt (with exact Qualifications section, axiom table, and verification summary) to `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS56_HOUSEHOLDER_WY_ESCAPEMENT_RECEIPT.md`.
