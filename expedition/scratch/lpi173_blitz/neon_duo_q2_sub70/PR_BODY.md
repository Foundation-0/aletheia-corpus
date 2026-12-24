## Summary

For every finite heterogeneous rational product space $\prod_{i=1}^d (\{0,\dots,m_i-1\}, p_i)$ with nonempty alphabets $m_i \ge 1$ and arbitrary rational marginals $p_i$ (including zero-mass atoms), every Efron–Stein degree-$\le 2$ function $f$ with $|f| \le B$ and $\max_i \operatorname{Inf}_i(f) \le M$ satisfies

$$\operatorname{Var}(f)^2 \le \frac{24226084}{390625}\, B^2 M = 62.01877504\, B^2 M < 62.02\, B^2 M,$$

and in the binary heterogeneous regime ($m_i \le 2$, arbitrary Bernoulli marginals including $0$ and $1$),

$$\operatorname{Var}(f)^2 \le \frac{56837}{1000}\, B^2 M = 56.837\, B^2 M < 57\, B^2 M.$$

The unrestricted bound improves on the previous heterogeneous constant ($86.92$ in #209) by more than $24.90$, clears the $69.9411 = (2\sqrt{3}(1+\sqrt{2}))^2$ simplex-switching barrier by more than $7.92$, and betters even the previous binary record ($62.2238$) across unrestricted finite alphabets. The binary bound improves on $62.2238$ by more than $5.38$. Companion theorems in `studies/q2-sub63-nonhilbert-duality/lean/NonHilbertKreinDuality.lean` establish an exact perfect-square super-heat curvature duality separating Hilbert positivity ($\sigma \ge 0$) from every indefinite Krein signature ($\sigma_i > 0, \sigma_j < 0$) for all $p \ge 1$, a universal integer hypermetric theorem with a minimal five-point integer $\ell_2^2 \setminus \mathrm{CUT}_5$ witness (`l2sq5Dist`), and universal Schatten-2 / Schatten-4 matrix duality.

## What Changed

Adds a self-contained study under `studies/q2-sub63-nonhilbert-duality/`:

- `lean/NonHilbertKreinDuality.lean` (**89** public theorems): general-dimension indefinite Krein curvature rigidity, exact rational super-heat perfect-square identity and indefinite breakdown for all $p \ge 1$ while `midDefect = 0`, universal integer hypermetric inequality for the cut cone, seven-witness metric-hierarchy separation (`tripod`, `rect345`, `c4`, `oct`, `l2sq5Dist`, `k23`, `k33`), and universal Schatten-2/4 matrix duality with sharp rank-1, identity, and indefinite null-cone witnesses.
- `lean/Q2BellmanCertificates.lean` (**53** public theorems): pure-`Rat` bisection square-root brackets, weighted Cauchy–Schwarz and $(L^1, L^2, L^4)$ Hölder, integrated Popoviciu–Span lemma ($U = 4$ unrestricted), binary $27/256$ sum-of-squares bound, pure-algebra square-root Bellman step and cubic SOS ($b = 25/16, k = 144/157, d = 127/250$), two-square $\theta$-elimination and five positive degree-6 Bernstein intervals covering $[3/250, 1/\beta]$, exact constant bounds (`24226084/390625`, `< 56837/1000`), and asymptotic sharpness of the $8B$ binary forest sum via $D$-ary branching trees ($72/11 > 6$ at $D = n = 10$).
- `lean/Q2Sub63Sub57Record.lean` (**109** public theorems): finite-product Fubini calculus, Efron–Stein degree-$\le 2$ orthogonal decomposition, integrated $4B$ section-variation budget, unrestricted $4B$ greedy-matching owner cover, binary $\frac{3\sqrt{3}}{2}B$ directed-forest owner cover, shifted-Hilbert moments and backward Bellman induction, master owner-cover assembly (`unrestricted_heterogeneous_q2_sub6202`, `unrestricted_heterogeneous_q2_shatters_hilbert_wall`, `binary_heterogeneous_q2_sub5684`, `binary_heterogeneous_q2_sub57`), and exact degree-1 (`1`) and 2-bit OR (`9/8`) sharpness witnesses.
- `lean/CheckAxioms.lean`: `#print axioms` audit covering all 251 public theorems.
- `verify_q2_nonhilbert.py`: float-free exact-rational stdlib Python oracle (`fractions.Fraction` and `int` only, zero AST `Assert` nodes, five explicit negative controls rejected).
- `README.md`, `BOTTLENECK_ANALYSIS.md`, `HEADLINER_ENTRY.json`, `SHA256SUMS`.

## Verification

- **Pure-`Init` Lean 4.36.0** (zero Mathlib, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `unsafe`): all three modules compile with `-DwarningAsError=true` and pass both `leanchecker -v` and `leanchecker --fresh`.
- **Axiom audit (`lean/CheckAxioms.lean`):** all **251/251** public theorems depend solely on standard Lean axioms $\subseteq [\text{propext}, \text{Classical.choice}, \text{Quot.sound}]$ (with 10 theorems using only `[propext, Quot.sound]` and 8 using only `[propext]`).
- **Exact-rational Python oracle:** `verify_q2_nonhilbert.py` passes with byte-identical output across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (built-in AST check confirms `assert_nodes = 0`, `float_consts = 0`, `float_calls = 0`; all 5 negative controls rejected).
- **Repo invariants:** `python3 scripts/check_freeze.py --base origin/main` passes (`110` frozen statements unchanged); zero `.olean` or `__pycache__` artifacts tracked.

## Scope and Open Problems

The formalised variance–influence bounds apply unconditionally to every finite heterogeneous rational product space and degree-$\le 2$ rational function; extension to continuous product measures is standard via dyadic discretisation but is not formalised here. The sharpest degree-2 lower bound proved in this study is $C \ge 9/8$ (2-bit OR); narrowing the gap between $9/8$ and $56.837$ (binary) or $62.0188$ (unrestricted) remains open.
