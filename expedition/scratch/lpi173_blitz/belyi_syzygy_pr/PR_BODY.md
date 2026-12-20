## Summary

Adds `studies/belyi-syzygy-master-criterion/`: a self-contained Pure-Init Lean 4.36.0 formalisation (`import Init` only, zero Mathlib) and independent exact-$\mathbb{Q}$ Python verification oracle for the **Belyi–Syzygy Master Criterion**

$$Q_{\mathrm{syz}}(\Phi; S) = \frac{D}{D + 2 + R_{\mathrm{out}} - s} > 1 \iff s > 2 + R_{\mathrm{out}} \qquad (w > 0),$$

together with its slope–scale inequality, classical Diophantine and Erdős recoveries, concrete polynomial/Belyi syzygy families, and two certified arithmetic obstructions.

## What is proved in Lean 4 (`BelyiSyzygyMaster.lean`, 60 public theorems)

- **Master certificate & orbifold defect principle:** three-fibre Riemann–Hurwitz balance (arbitrary genus $g_X$ and $\mathbf{P}^1$), exact defect surplus $\Delta = D - w = s - (2 + R_{\mathrm{out}})$, master criterion on $\mathbf{P}^1$ and genus $g_X$ (with Belyi $R_{\mathrm{out}} = 0$, affine integral $s_{\mathrm{fin}} > 1$, and three-point orbifold canonical degree corollaries), master slope–scale inequality $(d - \lambda w)L \le E + a_0 + \lambda b_0$, explicit scale cutoff, exact sharpness counterexample $(h, \rho) = (dL, wL)$ for $d \le \lambda w$, and existence of a positive admissible slope loss $\varepsilon > 0$ iff $\lambda_0 w < d$.
- **Classical Diophantine & Erdős recovery:** universal proofs of the sharp Fermat–Catalan reciprocal gap ($1/p + 1/q + 1/r < 1 \implies \le 41/42$, witness $(2,3,7) \to Q_{\mathrm{syz}} = 42/41$) and the sharp Beal reciprocal gap ($p,q,r \ge 3,\ \neq (3,3,3) \implies \le 11/12$, witness $(3,3,4) \to Q_{\mathrm{syz}} = 12/11$); Hall's family $6/(5+2\beta) > 1 \iff \beta < 1/2$ with boundary collapse at $\beta = 1/2$; Erdős #364, #936, #977/#393, #367, #935, #208; general binomial-block ($k(r-1) > 1$) and unequal-shift ($t(1-1/r) > 1$) thresholds; and many-term `abc` arity thresholds ($k > s \binom{s-1}{2}$ giving $k \ge 4, 13, 31, 61$ at $s = 3, 4, 5, 6$).
- **Exact polynomial & Belyi syzygies:** commutative-ring identities (`[Lean.Grind.CommRing R]`) for binomial blocks $k = 2, 3, 4$, unequal shifts $\{0, 1, 3\}$, all-order Chebyshev identities ($\forall j,\ T_j(X)^2 = 1 + (X^2 - 1) U_{j-1}(X)^2$ with universal $Q_{\mathrm{syz}} = 4j/(4j - 1)$), elliptic duplication on $y^2 = x^3 - x$ (with quartic factorisation and the $R_{\mathrm{out}} = 2 \to 0$ defect jump from $8/11$ to $16/15$ and $8/7$), quadratic discriminants, and $X^2 \pm 1$; plus a symbolic univariate ring `ZPoly` certifying exact residual degrees and leading coefficients ($\deg B_3 = 1$, lead $2!$; $\deg B_4 = 4$, lead $3!$).
- **Two certified arithmetic obstructions:**
  1. Moving-step square collapse ($Q_{\mathrm{syz}} = 1$ at $r = 2, \theta = 1/2$) paired with an unbounded van Doorn Pell family ($u^2 - 7v^2 = 2$, $7 \mid v_{7m+3}$) generating infinitely many 3-term arithmetic progressions of powerful integers $((u_n - 2)^2, (u_n - 1)^2, 7^3 w_n^2)$ at exact square scale $d_n = 2 u_n - 3$.
  2. Exponent-two uniform-constant failure for three consecutive terms (Erdős #935) via an explicit $5$-adic Hensel lift on $x^2 - 8y^2 = 1$ seeded by $19601 + 6930\sqrt{8}$ (fifth-power coordinate $5v + 160v^3 + 1024v^5$), proving $\forall C, N \in \mathbb{N},\ \exists n > N, z \in \mathbb{Z}$ with $z^2 \mid n(n+1)(n+2)$ and $C n^2 < z^2$.

## Scope

Upstream analytic `abc` height estimates, Granville's existence construction of rational Belyi maps, and Northcott finiteness descent are explicitly outside this module and enter only through the stated certificate hypotheses.

## Verification

- **Lean 4.36.0** (`lean -DwarningAsError=true`): exit 0, zero warnings, zero forbidden proof shortcuts.
- **Kernel replay:** `leanchecker -v BelyiSyzygyMaster` and `leanchecker --fresh BelyiSyzygyMaster` both pass (exit 0) on Lean 4.36.0 and Lean 4.37.1.
- **Axiom audit (`CheckAxioms.lean`):** all 60 public theorems depend solely on a subset of `[propext, Classical.choice, Quot.sound]`.
- **Independent exact-$\mathbb{Q}$ Python oracle (`verify_belyi_syzygy.py`):** bit-identical PASS across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`; 0 AST `Assert` nodes, 0 floats, 39/39 negative controls rejected.
