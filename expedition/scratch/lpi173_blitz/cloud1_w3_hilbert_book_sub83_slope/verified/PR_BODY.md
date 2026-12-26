## Summary

Adds a Pure-`Init` Lean 4.36.0 formalisation and independent exact-integer Schur oracle under `studies/hilbert-book-exact-slope-2/` establishing the three-moment integer matrix family that drives the Hilbert-Book signed-inertia arm count to the sharp eventual slope $2$:

$$n_{\min}(r) = 2r + 3 \qquad (r \ge 1369).$$

Earlier constructions in [#203](https://github.com/Foundation-0/math0/pull/203) improved the slope from $8r + 3$ to $3r$ and then to $\frac{8}{3}r + 5$ because local block perturbations had to pay extra rows per coordinate to separate $\|Fx\|^2$ from $2\|x\|^2$ while controlling $\mathbf{1}^\top Fx$. Here, stacking $D I_r$ with the squared-distance perturbation $M_{ij} = (D+1)\delta_{ij} + 2(i - j)^2 - 2$ puts the diagonal coercivity margin $+2D\|x\|^2$ inside the $2r$ rows while keeping $M_{ii} = D - 1$ inside the unit-sphere norm budget, and because $(i - j)^2 = i^2 - 2ij + j^2$ has rank $3$, the entire off-diagonal defect is confined to three global moments $S = \sum x_i$, $T = \sum i x_i$, $U = \sum i^2 x_i$. Appending only three moment-correction rows $(C + dj,\; C + dj^2,\; C - d(j + j^2))$ cancels $T$ and $U$ from the row sums and dominates both the negative moment eigenvalues and the Schur cross-term.

### Main formalised results (`HilbertBookExactSlope2.lean`)

For every integer $n \ge 1369$, setting $r = n$, $R = \lfloor\sqrt{n}\rfloor + 2$, $d = 32 R^2 r^2$, $C = R r^2 d$, and $D = R C$, the theorem `strike` proves:
- Positivity and nonnegativity of all $2r + 3$ rows: $6 < D$, $0 < d$, and $2r^2 d \le C$.
- Unit-sphere row-norm ceilings after dividing by $D$: $r(C + r^2 d)^2 \le D^2$ for the three moment rows and $(D - 1)^2 + r(2r^2)^2 \le D^2$ for every row of $M$.
- Uniform coercive integer energy inequality for all $x : \mathbb{Z} \to \mathbb{Z}$ and $t \in \mathbb{Z}$:
  $$(2D^2 + 2D - 12)\sum_{i=0}^{r-1} x_i^2 + 2t^2 \;\le\; \sum_{i=0}^{r-1}\!\Big((D x_i - t)^2 + (D x_i + b_i - t)^2\Big) + (CS + dT - t)^2 + (CS + dU - t)^2 + (CS - d(T+U) - t)^2.$$

By homogeneity, continuity, and minimising over $t \in \mathbb{R}$, setting $F = -A/D$ gives $\operatorname{residual}(\|x\|^2, Fx) \le -\frac{D-6}{D^2}\|x\|^2 < 0$ for all $x \ne 0$, satisfying the hypotheses of `feasibleDim_of_rows` in [#203](https://github.com/Foundation-0/math0/pull/203) ($n_{\min}(r) \le 2r + 3$). Pairing this with `feasible_lower_bounds` in [#203](https://github.com/Foundation-0/math0/pull/203) ($n_{\min}(r) > 2r + \frac{2r}{r - 2\sqrt{r} - 1} > 2r + 2$ for all $r \ge 12$) yields $n_{\min}(r) = 2r + 3$ for all $r \ge 1369$.

### Verification

- **Lean 4.36.0 (`import Init` only):** Compiled with `lean -DwarningAsError=true` and replayed independently with both `leanchecker -v` and `leanchecker --fresh`. Zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`; every public theorem (`step`, `bulk`, `finish`, `sqUp`, `strike`) depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **Exact-integer Python oracle (`verify_hilbert_book_slope2.py`):** Zero AST `Assert` nodes and zero floats/true-divisions; passes identically under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, checking Sylvester's criterion on the exact $3 \times 3$ Schur matrix across all $48{,}632$ ranks $1369 \le r \le 50000$ and rejecting all $10$ negative controls.

### Scope note

The Lean module proves the self-contained integer energy inequality and row-norm bounds; the final equality $n_{\min}(r) = 2r + 3$ combines this directly with `feasibleDim_of_rows` and `feasible_lower_bounds` from [#203](https://github.com/Foundation-0/math0/pull/203). The finite range $8 \le r \le 1368$ remains open in Lean (with the universal lower bound allowing $2r + 3$ starting at $r = 42$, where tight rational ratios $C/D \approx 1/\sqrt{r}$ already satisfy the three-moment Schur condition). Independent literature priority has not been established.
