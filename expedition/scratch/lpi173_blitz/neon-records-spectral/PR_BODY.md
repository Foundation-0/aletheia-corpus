## Summary

On any finite heterogeneous product probability space with arbitrary finite nonempty alphabets and arbitrary coordinate marginals (zero-mass atoms permitted), every bounded function of Efron–Stein degree at most $2$ satisfies the variance–influence inequality with constant strictly below $87$:

$$\operatorname{Var}(f)^2 \le \left(2\sqrt{3}(1+\sqrt{2}) + \frac{24}{25}\right)^2 B^2 M \approx 86.91984\,B^2 M < 87\,B^2 M < 100\,B^2 M.$$

This settles the open unrestricted sub-$100$ threshold and improves the prior formalised heterogeneous constant ($C \approx 105.41624$) by more than $18.496$. When every coordinate alphabet has size at most $2$, disjointness of the upward and downward flip sets widens the switching domain from the simplex to the unit square $[0,1]^2$, cutting the pointwise section budget from $2(1+\sqrt{2})B$ to $4B$ and sharpening the constant to

$$\operatorname{Var}(f)^2 \le \left(4\sqrt{3} + \frac{24}{25}\right)^2 B^2 M \approx 62.22375\,B^2 M < 63\,B^2 M.$$

Alongside the variance–influence bounds, this study develops a general-dimension Krein curvature–rigidity calculus over any strictly ordered commutative ring $R$ (`Fin n → R`, arbitrary diagonal signature $\sigma$) and separates every tier of the finite metric-to-Krein obstruction hierarchy with six explicit witnesses.

## Mathematical mechanism

1. **Popoviciu Hilbert-norm owner cover (`Q2Sub100Record.lean`, 49 theorems):** The shifted-Hilbert fourth-moment inequality depends only on the coordinatewise $L^2(p_i)$ Hilbert norm of each pairwise kernel $a \mapsto \operatorname{pairFn}_{ij}(a, b)$, not its pointwise $L^\infty$ amplitude. Applying Popoviciu's variance bound halves the per-edge weight from $\Delta_{ij}$ to $\frac{1}{2}\Delta_{ij}$; greedy matching peeling combined with uniform sign averaging over $\{\pm 1\}^m$ then produces an ownership assignment with $\sum_i c_i \le 4B$ instead of $8B$, halving the additive owner term across every coordinate.
2. **Inductive shifted-Hilbert fourth moment and two-square SOS at $\beta = 6/25$:** Induction on owned neighbours closes $q_i \le 3t_i^4 - 2a_i^4 + 4a_ic_is_i + c_i^2 s_i$, and an explicit two-square rational sum-of-squares certificate pairs this with $(L^1, L^2, L^4)$ Hölder ($t_i^6 \le u_i^2 q_i$) to give $t_i \le \sqrt{3}\,u_i + \frac{6}{25}c_i$.
3. **Binary square switching and exact sharpness controls:** For binary alphabets, the rational four-point identity $3(G(\tfrac{1}{2},0) - G(0,\tfrac{1}{2})) + (G(\tfrac{1}{2},1) - G(1,\tfrac{1}{2})) = \sum_i |f(x^{\oplus i}) - f(x)| \le 8B$ cancels all quadratic terms identically. Exact controls verify the sharp degree-$1$ constant $C = 1$ (attained on one bit), the degree-$2$ lower bound $C \ge 9/8$ (two-bit OR), and the exact simplex switching ceiling $4(1+\sqrt{2})$ via $G(s,t) = 2(1+\sqrt{2})(s-t) - (3+2\sqrt{2})(s^2-t^2)$.
4. **Saddle and bottleneck analysis (`SOP27_PEEL.md`):** Joint optimisation over $(\alpha, \beta)$ shows that $\alpha = \sqrt{3}$ is the strict boundary minimum of this envelope and that $\beta = 6/25$ lies within $0.15$ of the exact coupled bivariate infimum ($86.7717$ unrestricted, $62.0984$ binary). Pushing below $69.9411$ unrestricted (or $48$ binary) cannot come from parameter tuning; it requires replacing the $(L^1, L^2, L^4)$ step or pointwise worst-case switching.
5. **General-dimension Krein calculus and metric obstruction hierarchy (`GeneralDimensionKreinHierarchy.lean`, 66 theorems):** Proves signature-free midpoint flatness $\operatorname{midDefect}_\sigma(x,y,z) = 0$, arbitrary-$m$ Schoenberg–Gram identity and PSD dichotomy ($\sigma \ge 0$ versus indefinite signatures that break PSD whilst keeping flatness), `Finset`-indexed confinement and Jordan flux balance, quotient descent modulo the radical `KreinKer σ` (strictly smaller than the isotropic cone), and non-compact embedded Pell boosts in every indefinite plane for $n \ge 2$. Six finite metrics separate the full hierarchy $\mathcal{T} \subsetneq \mathcal{C} \subsetneq \mathcal{M}$, $\mathcal{H} \parallel \mathcal{T}$, $\mathcal{H} \not\supseteq \mathcal{C}$, $\mathcal{K}_{\text{flat}} \supsetneq \mathcal{H}$: the tripod $K_{1,3}$ (`starKernel` determinant $-4$), Euclidean unit square, cycle $C_4$ (perturbation-stable non-tree slack $\varepsilon < 1/2$), octahedron $K_{2,2,2}$ (exact four-split cut-cone metric, correcting the common assumption that it is split-prime), and the strictly Bandelt–Dress split-prime metrics $K_{2,3}$ (cut-cone violation $+2$) and $K_{3,3}$ (cut-cone violation $+6$, all $31$ nontrivial splits of isolation index $0$).

## Files added

- `studies/q2-sub-87-and-krein-hierarchy/README.md` — mathematical overview, theorem index, and reproducibility instructions.
- `studies/q2-sub-87-and-krein-hierarchy/Q2Sub100Record.lean` — 49 Lean 4.36.0 theorems covering $Q_2 < 87$, binary $Q_2 < 63$, degree-$1$ sharpness, degree-$2$ lower bound, and simplex sharpness.
- `studies/q2-sub-87-and-krein-hierarchy/GeneralDimensionKreinHierarchy.lean` — 66 Lean 4.36.0 theorems covering ring-generic Krein calculus and the six-witness metric-to-Krein hierarchy.
- `studies/q2-sub-87-and-krein-hierarchy/exact_q_oracle.py` — independent pure exact-$\mathbb{Q}$ (`fractions.Fraction`) verification oracle with self-AST zero-float/zero-assert audit and planted-error negative controls.
- `studies/q2-sub-87-and-krein-hierarchy/SOP27_PEEL.md` — continuous saddle, sharpness, and structural wall analysis of the variance–influence mechanism.
- `studies/q2-sub-87-and-krein-hierarchy/HEADLINER_ENTRIES.json` — three structured record entries aligned with `site/records.json`.

## Verification

- **Lean 4.36.0 + Mathlib (`fc4f59e`):** both `Q2Sub100Record.lean` (49 theorems) and `GeneralDimensionKreinHierarchy.lean` (66 theorems) compile cleanly with `-DwarningAsError=true` (exit `0`), pass `leanchecker -v` kernel replay (exit `0`), contain zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, and report all `#print axioms` checks strictly within `[propext, Classical.choice, Quot.sound]`.
- **Independent exact-$\mathbb{Q}$ oracle:** `exact_q_oracle.py` produces bit-identical `PASS` output under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, with zero floats, zero AST `Assert` nodes, and verified rejection of the tampered $\beta = 23/100$ certificate.
