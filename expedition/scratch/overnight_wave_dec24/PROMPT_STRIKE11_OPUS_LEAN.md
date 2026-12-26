ALETHEIA-SCOPE: pure-lean

# Pure Mathematics Lean 4 Formalization: Odd Matrix Polynomial Subspace Invariance, Symmetric-Skew Polar Mixing Obstructions, Inversion-Free Cayley-Rodrigues, and Zero-Calculus Quintic Band / Halley Cubic Contraction

You are formalizing a **100% pure mathematics** zero-Mathlib Lean 4 library covering rational matrix odd-polynomial algebra, symmetric vs skew-symmetric matrix decomposition, exact Rodrigues formulas for partial complex structures $J^2 = -P$, and elementary zero-calculus rational polynomial dynamical systems (Bernstein/Taylor-SOS invariant intervals and rational Halley cubic convergence).

## Pure-Math Source Reference (Extract ONLY the Pure Mathematical Theorems & Exact-Q Verifier Identities)
Read Part IV (Pure-Math Lean 4 Blueprint) and the exact-$\mathbb{Q}$ proof identities in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike11_muon_hodge/MUON_HODGE_THEORY_AND_WHY_PEEL.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike11_muon_hodge/verify_muon_hodge_exact_q.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike11_muon_hodge/FINDINGS.md`

**IMPORTANT:** Translate every single theorem, filename, docstring, and README paragraph into **pure linear algebra and rational dynamical systems** (finite matrices over $\mathbb{Q}$, odd matrix polynomials, orthogonal projections, symmetric/skew-symmetric spaces, partial complex structures, and rational one-dimensional maps). Do NOT use applied/ML/optimizer names in code, comments, or README!

## Five Pure-Math Modules to Formalize (Lean 4.37.1, ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, std-3 axioms ONLY)

1. **`OddPolySubspace.lean` — Odd Matrix Polynomial Nullspace, Symmetry, & Frobenius-Cosine Leak Bounds**
   - Define odd matrix polynomials $p(X) = \sum_{j=0}^d c_j X (X^\top X)^j$ over $\mathbb{Q}^{m \times n}$ for arbitrary finite $m, n$.
   - Prove for ALL finite dimensions $m, n$ and ALL rational coefficient lists:
     - **Right & Left Nullspace Invariance:** If $X V = 0$ then $p(X) V = 0$; if $U^\top X = 0$ then $U^\top p(X) = 0$.
     - **Symmetric & Skew-Symmetric Preservation:** For square $X \in \mathbb{Q}^{n \times n}$, if $X^\top = X$ then $p(X)^\top = p(X)$; if $X^\top = -X$ then $p(X)^\top = -p(X)$!
     - **Frobenius Orthogonality-Leak Identity & Witnesses:** For positive diagonal/SVD spectrum $\sigma_1, \dots, \sigma_r > 0$ with $s_1 = \sum \sigma_i$, $s_2 = \sum \sigma_i^2$, prove the exact sharp Cauchy-Schwarz maximization identity $\max_{\langle A, B \rangle_F = 0} \cos_F^2(A, \operatorname{polar}(B)) = 1 - \frac{s_1^2}{r s_2} < 1 - \frac{1}{r}$ (and exact equality witness at rank $r=2, 4$, plus explicit rational non-diagonal $2\times 2$ witness $\cos = 3/5$, $r=4$ witness $\cos = 11/13$, and strict $1 - 1/r$ gap)!
     - **Soft Resolvent Conservation Law:** For rational $\alpha > 0$ and PSD diagonal/block eigenvalues $\lambda_i \ge 0$, prove the exact conservation law $\sum \lambda_i (\frac{\alpha}{\lambda_i + \alpha}) + \alpha \sum (\frac{\alpha}{\lambda_i + \alpha})? $ — verify the exact identity from `verify_muon_hodge_exact_q.py` (`D_A + alpha ||Delta_{1/2}||_F^2 = alpha * r` and `D_A(Delta_1) <= (alpha/4) * r` via exact AM-GM `4 * alpha * lambda <= (lambda + alpha)^2`!).

2. **`HodgePolarObstruction.lean` — Symmetric-Skew Polar Censoring & Spurious Curl Generation**
   - **2×2 Complete Channel-Censoring Discontinuity:** For $G(s, k) = \begin{pmatrix} s & k \\ -k & -s \end{pmatrix}$ or the exact $2\times 2$ symmetric+skew family in `verify_muon_hodge_exact_q.py`, prove that when $|s| < |k|$ (`s=3, k=4`) the polar factor is 100% skew ($\langle G_S, Q \rangle_F = 0$), and when $|s| > |k|$ (`s=4, k=3`) the polar factor is 100% symmetric ($\langle G_K, Q \rangle_F = 0$) — a discontinuous 100% censoring jump!
   - **3×3 Spurious Orthogonal Skew Axis:** For the explicit $3 \times 3$ rational matrix $G = S + K$ with $G_{23} = G_{32} = 0$, prove that the cubic odd polynomial term $S^2 K + K S^2 - S K S$ (and the explicit rational polar/NS iterate) produces strictly nonzero $(2, 3)$ skew entry `-9/50 != 0`, whereas applying odd polynomials separately to $S$ and $K$ preserves `0`!

3. **`CayleyRodrigues.lean` — Inversion-Free Cayley-Rodrigues Formula for Partial Complex Structures**
   - Let $J \in \mathbb{Q}^{n \times n}$ satisfy $J^\top = -J$ and $J^2 = -P$ where $P^\top = P$ and $P^2 = P$ (so $J P = P J = J$ — a partial complex structure / polar skew factor!).
   - Define the inversion-free Rodrigues matrix $R(\tau) = I - \frac{2\tau}{1 + \tau^2} J + \frac{2\tau^2}{1 + \tau^2} J^2$ for any rational $\tau \in \mathbb{Q}$.
   - **Prove for EVERY finite $n$ and EVERY rational $\tau$:**
     - **Exact Cayley Identity:** $(I + \tau J) R(\tau) = I - \tau J$ AND $R(\tau) (I + \tau J) = I - \tau J$!
     - **Exact Orthogonality:** $R(\tau)^\top R(\tau) = I$ AND $R(\tau) R(\tau)^\top = I$!
     - **Pointwise Fixed Subspace:** If $J v = 0$ then $R(\tau) v = v$!
     - **Unpolished Defect Identity:** When $J$ has singular value $\sigma \in \mathbb{Q}$ ($J^2 = -\sigma^2 P$), prove the exact orthogonality defect of the naive Rodrigues formula vs exact $1 - \frac{4\tau^4 \sigma^2 (1 - \sigma^2)}{(1 + \tau^2)^2}$!

4. **`QuinticOscillationBand.lean` — Zero-Calculus Proof of Invariant Band & Repelling Fixed Point for the Quintic Map $f(x) = \frac{34445}{10000} x - \frac{47750}{10000} x^3 + \frac{20315}{10000} x^5$**
   - Prove purely algebraically over $\mathbb{Q}$ (ZERO calculus / derivatives / real analysis needed!):
     - $f(1) = 701/1000 \ne 1$,
     - Existence & uniqueness of fixed point $x_- \in (868/1000, 869/1000)$ (sign flip of $f(x) - x$) AND strict repulsion (divided-difference slope $\frac{f(y)-f(x)}{y-x} < -3/2$ on the bracket!),
     - **Exact Invariant Band Theorem:** For EVERY rational $x \in [17/25, 57/50]$, prove $17/25 < f(x) < 57/50$ using the exact algebraic Taylor-SOS lower bound and exact 6-coefficient Bernstein upper bound!
     - **Escape / Blowup Theorem:** For EVERY rational $x \ge 13/10$, prove $f(x) > x$ and strict unbounded growth!

5. **`HalleyCubicPolar.lean` — Zero-Calculus Strict Monotonicity & Cubic Contraction of Rational Halley & Pure-Polynomial Quintic Polish**
   - For the rational Halley map $h(x) = \frac{x(3 + x^2)}{1 + 3x^2}$:
     - **Zero-Calculus Strict Monotonicity Identity:** For all $x, y \in \mathbb{Q}$,
       $$h(y) - h(x) = \frac{(y - x)\bigl(3(1 - xy)^2 + (x - y)^2\bigr)}{(1 + 3x^2)(1 + 3y^2)},$$
       immediately proving $x < y \implies h(x) < h(y)$ for ALL $x, y \in \mathbb{Q}$!
     - **Exact Cubic Error Identity:** $1 - h(x) = \frac{(1 - x)^3}{1 + 3x^2}$, proving that for EVERY $x \in [17/25, 57/50]$, $|1 - h(x)| < 1/72$ in 1 step and $|1 - h(h(x))| < 10^{-6}$ in 2 steps!
   - For the pure-polynomial cubic-order quintic $g_5(x) = \frac{15}{8} x - \frac{10}{8} x^3 + \frac{3}{8} x^5$:
     - **Exact Cubic Error Identity:** $1 - g_5(x) = \frac{1}{8}(1 - x)^3 (8 + 9x + 3x^2)$, plus exact contraction bound on $[17/25, 57/50]$!

## Target Repo, Verification, Hygiene & PR Delivery
1. Clone `Foundation-0/math0` cleanly into `/tmp/wt_strike11_polar_quintic` off `origin/main` (branch `feat/polar-subspace-quintic-lean`, folder `certificates/polar_subspace_and_quintic/` — ZERO conflict with `math0#318-#321`!).
2. Wrap ALL `lake build` and `lake env leanchecker --fresh PolarSubspace` commands in `flock /tmp/aletheia_lean_build.lock ...`!
3. Run `Audit.lean` (`#print axioms` std-3 ONLY: `propext`, `Classical.choice`, `Quot.sound`) + negative planted-fault checks (`sorry`, `axiom`, `native_decide` rejected!).
4. Enforce strict `apros` pure-math `README.md` (Plain-English First Principles first, then exact theorem catalog + honest `N0`/`N1` scope table): **ZERO** em dashes (`—`), **ZERO** ML/optimizer names (`Muon`, `SOCA`, `AdamW`, `LLM`, `BF16`, `Hodge-Muon`), **ZERO** internal IDs (`LPI-*`, `SOP-*`, `KG-*`, `Strike *`, `Round *`, `Opus`, `Neon`, `Astra`), **ZERO** `/home/<user>` paths, **ZERO** secrets.
5. Generate `SHA256SUMS` (`sha256sum -c` verified!), push branch, open PR on `Foundation-0/math0` (verify `OPEN` + `MERGEABLE`), delete `/tmp/wt_strike11_polar_quintic`, and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike11_muon_hodge/lean_opus/SUMMARY_STRIKE11_LEAN.md` (`<= 30` lines: PR URL, commit SHA, theorem & decl counts, `leanchecker --fresh RC=0`, any corrections found, and SHA-256 manifest).
