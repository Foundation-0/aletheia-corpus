# Pure Mathematics Lean 4 Formalization Brief: Stiefel $O(k)$ Spectral Rigidity vs $GL(k)$ Gauge Distortion, Procrustes Bound, and Finite Information Saturation

You are working strictly in pure mathematics (finite-dimensional real linear algebra, Stiefel & orthogonal groups, spectral eigenspace rigidity, and finite discrete Shannon information theory) in Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) with an independent zero-shared-code exact rational/algebraic Python verification oracle.

## Target Package Layout
Create a self-contained Lean 4 package inside the current working directory (`$HOME/Projects/expedition/scratch/sprint_dec24/opus56_stiefel_procrustes_info_lean/`), laid out cleanly for `Foundation-0/math0/studies/stiefel-orthogonal-rigidity-and-info-saturation/`. Do NOT commit or push to any git repo; leave all existing git repos clean.

Match the exact verification rigor of `opus56_d4_schureig_lean`:
- Clean `lakefile.toml` / `lean-toolchain` (`v4.36.0` + Mathlib `v4.36.0`), warnings treated as errors.
- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom `axiom`.
- `#print axioms` audit on every headline theorem (`propext`, `Classical.choice`, `Quot.sound` only).
- `leanchecker` kernel replay one module per process (`rc=0`) + deliberately false negative-control theorem rejected.
- Zero-float exact rational Python oracle (`fractions.Fraction`, `int`, zero bare `assert`s, passing `-I -B`, `-I -O -B`, `-I -B -W error`, seeds 1, 2, 3 + single-edit mutant tests on a temporary script not shipped) + `sha256sum -c SHA256SUMS` OK + zero `__pycache__`.

## Mathematical Theorems to Formalize & Prove in Lean 4

### Part 1: Stiefel Isometric Docking, $O(k)$ Spectral Rigidity, and $GL(k)$ Distortion Separation
Work over finite-dimensional real matrices (`Matrix (Fin n) (Fin k) ℝ`, etc.).
1. **Stiefel Isometric Right-Inverse & Orthogonal Projection (`stiefel_transpose_isometry`, `stiefel_projector`):**
   Let $Q \in \mathbb{R}^{d \times D}$ satisfy $Q Q^\top = I_d$ ($d \le D$). Prove:
   - $Q (Q^\top s) = s$ for every $s \in \mathbb{R}^d$.
   - Exact Euclidean isometry: $\|Q^\top s\|_2^2 = \|s\|_2^2$ and $\langle Q^\top s_1, Q^\top s_2 \rangle = \langle s_1, s_2 \rangle$ for all $s_1, s_2 \in \mathbb{R}^d$.
   - $P = Q^\top Q \in \mathbb{R}^{D \times D}$ is symmetric ($P^\top = P$), idempotent ($P^2 = P$), satisfies $\operatorname{tr}(P) = d$, and is the orthogonal projection onto $\operatorname{range}(Q^\top)$ ($\|x - P x\|_2^2 + \|P x\|_2^2 = \|x\|_2^2$).
2. **Orthogonal Procrustes Frobenius-Trace Identity & Lower Bound (`procrustes_frobenius_eq`, `procrustes_von_neumann_bound`):**
   For any $A, B \in \mathbb{R}^{n \times k}$ with $A^\top A = I_k$ and $B^\top B = I_k$, and any $Q \in O(k)$ ($Q^\top Q = I_k$):
   - Prove the exact identity:
     $$\|A - B Q\|_F^2 = 2k - 2 \operatorname{tr}(Q^\top B^\top A).$$
   - Prove the exact **SVD / Singular-Value Lower Bound**: if $B^\top A = U \operatorname{diag}(\sigma) V^\top$ with $U, V \in O(k)$ and $\sigma_j \ge 0$, then for EVERY $Q \in O(k)$,
     $$\operatorname{tr}(Q^\top B^\top A) \le \sum_{j=1}^{k} \sigma_j \qquad\text{and}\qquad \|A - B Q\|_F^2 \ge 2k - 2 \sum_{j=1}^{k} \sigma_j,$$
     with **exact equality attained** at $Q^\star = U V^\top \in O(k)$!
3. **Exact $O(k)$ Rigidity of Top-$k$ Spectral Subspaces (`spectral_gap_orthogonal_rigidity`):**
   Let $K = K^\top \in \mathbb{R}^{n \times n}$ be symmetric with eigenvalues $\lambda_1 \ge \dots \ge \lambda_k > \lambda_{k+1} \ge \dots \ge \lambda_n$ (strict spectral gap $\Delta = \lambda_k - \lambda_{k+1} > 0$).
   - Prove the Ky Fan variational ceiling: for any $X \in \mathbb{R}^{n \times k}$ with $X^\top X = I_k$,
     $$\operatorname{tr}(X^\top K X) \le \sum_{j=1}^{k} \lambda_j.$$
   - Prove **Exact $O(k)$ Orbit Uniqueness**: if $U, V \in \mathbb{R}^{n \times k}$ both satisfy $U^\top U = V^\top V = I_k$ and attain $\operatorname{tr}(U^\top K U) = \operatorname{tr}(V^\top K V) = \sum_{j=1}^{k} \lambda_j$, then under the strict gap $\lambda_k > \lambda_{k+1}$, $\operatorname{col}(U) = \operatorname{col}(V)$ and there exists a UNIQUE $Q \in O(k)$ (namely $Q = U^\top V$) such that $V = U Q$!
   - Also prove the **Gap-Collapse Obstruction (`spectral_gap_collapse_nonunique`)**: exhibit an explicit symmetric matrix with $\lambda_k = \lambda_{k+1}$ having two maximizers $U, V$ with $\operatorname{col}(U) \neq \operatorname{col}(V)$ (so no $Q \in O(k)$ satisfies $V = U Q$)!
4. **$GL(k)$ Bilinear Invariance vs $O(k)$ Norm Rigidity (`gl_gauge_unbounded_distortion`):**
   Prove that for any invertible $G \in GL(k, \mathbb{R})$ and matrices $U, W \in \mathbb{R}^{n \times k}$, the transformed pair $(U', W') = (U G, W (G^{-1})^\top)$ preserves the exact bilinear pairing $U' (W')^\top = U W^\top$, YET for $k \ge 2$ there exist unit-determinant witnesses $G_s = \operatorname{diag}(s, s^{-1}, 1, \dots, 1) \in SL(k, \mathbb{R})$ with $\|G_s\|_F \to \infty$ as $s \to \infty$ (unbounded Euclidean norm distortion for every $C > 0$), whereas every $Q \in O(k)$ satisfies $\|U Q\|_F = \|U\|_F$ identically!

### Part 2: Finite Discrete Shannon Saturation Identity, Prefix-Omission Paradox, and Deterministic Fiber Collapse
Define finite discrete probability distributions (`Fintype`, nonnegative weights summing to `1`), Shannon entropy $H(X) = -\sum_x p(x)\log p(x)$ (with `0 * log 0 = 0`), conditional entropy $H(X \mid Y)$, mutual information $I(X; Y) = H(X) - H(X \mid Y)$, and conditional mutual information $I(X; Z \mid Y) = H(X \mid Y) - H(X \mid Y, Z)$ cleanly using `Real.log` and Mathlib's convexity/Jensen or Gibbs inequality (`Real.log_le_sub_one_of_pos`).
1. **Exact Information Chain-Rule & Three-Variable Saturation Gap (`info_side_budget_saturation`):**
   For any finite joint distribution on $(X, Y, E, Z)$:
   - Prove the exact algebraic chain identity:
     $$I(X; E \mid Y) - \bigl(I(X; Z) - I(X; Y)\bigr) = I(X; (Y, E) \mid Z) - I(X; Z \mid Y, E).$$
   - Prove non-negativity of conditional mutual information ($I(A; B \mid C) \ge 0$, with equality iff $A \perp B \mid C$ on the support of $C$!).
   - Deduce the **Markov Conservation Law & Exact Saturation Theorem**: whenever $X \to (Y, E) \to Z$ (i.e. $I(X; Z \mid Y, E) = 0$),
     $$I(X; Z) - I(X; Y) \le I(X; E \mid Y),$$
     with exact gap $I(X; (Y, E) \mid Z) \ge 0$ and **exact equality iff $X \to Z \to (Y, E)$** (sufficiency on support)!
   - Prove the cardinality budget bound $I(X; E \mid Y) \le \log |\mathcal{E}|$ (for nonempty finite $\mathcal{E}$).
2. **Exact Prefix-Omission Paradox (`prefix_omission_paradox`):**
   Construct the explicit uniform distribution on $(X, S) \in \operatorname{Bool} \times \operatorname{Bool}$ (each of the 4 states has probability `1/4`), and set $A_1 = S$, $O_1 = \operatorname{xor} X S$, $A_2 = S$. Prove:
   - $I(X; O_1 \mid A_1) = \log 2$,
   - $I(X; A_2 \mid A_1, O_1) = 0$ (exact zero gain given full prefix $(A_1, O_1)$),
   - $I(X; A_2 \mid O_1) = \log 2 > 0$ (omitting the prior action $A_1$ creates an exact spurious $\log 2$ information reading!).
3. **Deterministic Bijection Conservation vs Coordinate Entropy Collapse (`fiber_bijection_mi_conserved_coord_collapse`):**
   - Prove that for any bijection $f : \mathcal{Y} \simeq \mathcal{Y}'$, $H(X \mid f(Y)) = H(X \mid Y)$ and $I(X; f(Y)) = I(X; Y)$ identically.
   - On the same uniform $(X, S) \in \operatorname{Bool}^2$ space, let $Y = (S, \operatorname{xor} X S)$ and apply the involution bijection $f(a, b) = (a, \operatorname{xor} a b) = (S, X)$. Prove:
     * Total mutual information is strictly unchanged: $I(X; f(Y)) = I(X; Y) = \log 2$.
     * Yet the second-coordinate conditional entropy collapses from $H(X \mid Y_2) = \log 2$ to $H(X \mid (f(Y))_2) = 0$!

## Verification & Receipt
Write a crisp, mathematically honest receipt (Qualifications, full `#print axioms` table, `leanchecker` replay table, exact Python oracle & mutant kill counts, `SHA256SUMS`) to `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS56_STIEFEL_PROCRUSTES_INFO_RECEIPT.md`.
