# Frontier Math Strike (Wave 2): Sharp Signed-Inertia Asymptotic Bounds OR Exact Diophantine / Polynomial / Valuation Obstruction Theorem

## Mission
Discover and completely prove **at least one completely new, genuinely non-trivial sharp theorem** on one of these two high-impact frontier avenues:

### Avenue A — Breaking $\frac{8}{3}r + 5$ on Signed-Inertia Cone Minima (`n_min(r)`)
Consider an $r$-dimensional Euclidean space $\mathbb{R}^r$ and $n$ vectors $v_1, \dots, v_n \in \mathbb{R}^r$ with unit-sphere lifted arms on a CAT(0) cone giving the feasibility condition for realizing any $r$-factor inverse Blaschke Pick kernel: we need signed-arm matrices / rational vector stars with isotropic negative Schur complement $-c I_r$ ($c > 0$) satisfying the fold/cone feasibility inequalities. Recent formal work proved exact minima $n_{\min}(1..7) = (11, 14, 16, 19, 20, 22, 24)$, universal lower bound $n_{\min}(r) > \max(2 + 8\sqrt{r}, 2r + \frac{2r}{r - 2\sqrt{r} - 1})$ (for $r \ge 12$), and universal upper bound $n_{\min}(r) \le 8\lfloor r/3 \rfloor + 3(r \bmod 3) + 5 \le \frac{8}{3}r + 5$ via $(5,12,13)$ 8-row 3-blocks.
- **Breakthrough goal:** Either shatter the $\frac{8}{3}r$ asymptotic slope strictly below $\frac{8}{3}$ (e.g., $\le \frac{5}{2}r + O(1)$ or $2r + O(\sqrt{r})$ via an explicit higher-block rational Pythagorean/integer star family), OR prove a strictly stronger asymptotic lower bound $n_{\min}(r) \ge c r$ with $c > 2$, OR prove new exact sharp values $n_{\min}(8), n_{\min}(9), \dots$!

### Avenue B — Exact Diophantine / Polynomial / $p$-adic / Finite-Field / Orthogonal-Polynomial Sharp Obstruction or Classification Theorem
Discover and completely prove a new exact **if-and-only-if classification**, **sharp $p$-adic valuation law**, **exact polynomial/functional-equation obstruction**, or **Catalan / Pillai / Brocard / Egyptian-fraction / power-sum exact parametric wall** covering an infinite family of degrees or indices (never a textbook corollary).

## Hard Quality & Verification Standards
1. **Self-Contained Pure-Init Lean 4.36.0 Formalization:**
   - Produce a **single, complete, self-contained Pure-Init Lean file** (`import Init` ONLY — zero Mathlib, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `unsafe`; dependencies strictly within `[propext, Classical.choice, Quot.sound]`).
   - Compile/check it in your cloud container if Lean or WebAssembly Lean is available!
2. **Independent Exact-$\mathbb{Q}$ / Exact-$\mathbb{Z}$ Python Verification Oracle (`3× R4`):**
   - Standalone Python 3 standard-library exact arithmetic (`int`, `fractions.Fraction`, `math.isqrt`, `math.gcd` — zero floats, zero bare `assert`; raise explicit `RuntimeError` on failure).
   - Run all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and prove `>=10` negative controls are cleanly rejected.
3. **CRITICAL Cloud Stream Safety:**
   - Save `/tmp/deliverable/Theorem.lean` and `/tmp/deliverable/oracle.py` during your work.
   - Keep your final response crisp and fast (<2 min to emit): (1) 15–25 line exact theorem summary with LaTeX + verification table + honest novelty audit, (2) complete verbatim `Theorem.lean` in a fenced ````lean` block, (3) complete verbatim `oracle.py` in a fenced ````python` block, (4) draft headliner JSON (`title`, `tex`, `text`, `evidence`, `problem`). Zero local paths, zero internal IDs, zero model/vendor names.
