You are executing `LPI-272J`, a verifier-locked frontier mathematics proof strike using `claude-opus-5-6` (`--effort high`) targeting exact algebraic Schur-complement inertia, Kirchhoff Matrix-Tree determinants, and Foster's effective-resistance theorem in standalone pure-`Init` Lean 4 (ZERO Mathlib imports, ZERO `sorry`, targeting literally ZERO axioms `[]` verified by `#guard_msgs in #print axioms`).

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/kirchhoff`

STRICT OPERATIONAL RULES (DO NOT VIOLATE):
- Work STRICTLY inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/kirchhoff`. Do NOT run `ls [REDACTED_SECRET:unix_home_path]/Projects/` or touch any unrelated directories.
- ZERO `WebSearch`, ZERO `WebFetch`, ZERO `curl`.
- Write and compile all three deliverables early and incrementally so you finish cleanly well inside 900s!

## Core Mathematical Objectives (Zero-Axiom Exact `Z`/`Q` Algebra & Pure-`Init` Lean 4)

1. **Exact Block Schur-Complement Identity & Congruence Factorization (`Z`/`Q`):**
   - For block matrices $M = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$ over exact integers/rationals (cleared denominators), prove the exact **Schur determinant identity** (`det(M) = det(A) * det(D - C A^{-1} B)`) in explicit `2x2`, `3x3`, and `4x4` block forms (including symmetric $C = B^\top$ and `2x2`+`2x2` blocks), plus the exact **symmetric congruence identity**:
     $$\begin{pmatrix} I & 0 \\ -B^\top A^{-1} & I \end{pmatrix} \begin{pmatrix} A & B \\ B^\top & D \end{pmatrix} \begin{pmatrix} I & -A^{-1} B \\ 0 & I \end{pmatrix} = \begin{pmatrix} A & 0 \\ 0 & D - B^\top A^{-1} B \end{pmatrix}$$
     establishing exact **Haynsworth inertia additivity** and **Kron / electrical-network reduction** (`L_eff = L_BB - L_BI L_II^{-1} L_IB`) preserving symmetric positive-semidefiniteness AND zero row sums (`L_eff * 1 = 0` whenever `L * 1 = 0`!).
   - Prove the exact **Kron-reduction zero-row-sum preservation theorem**: if $L \mathbf{1} = 0$ with $L_{II}$ invertible, then $(L_{BB} - L_{BI} L_{II}^{-1} L_{IB}) \mathbf{1}_B = 0$ (cleared-denominator exact algebraic identity in Lean 4!).

2. **Exact Kirchhoff Matrix-Tree Determinants & Spanning Tree Formulas:**
   - Implement exact fraction-free Bareiss / exact `Int` determinant over finite matrices in pure-`Init` Lean 4 (`0` axioms!).
   - Prove the exact **Cayley / Kirchhoff determinant theorem** for explicit Laplacian cofactors of:
     - Complete graphs $K_n$ for $n \in \{2, 3, 4, 5, 6\}$ (`det L'(K_n) = n^{n-2}`: `1, 3, 16, 125, 1296`), PLUS the **general-$n$ algebraic proof** via exact rank-1 matrix-determinant lemma `det((n I_{n-1}) - J_{n-1}) = n^{n-2}` for ALL $n \ge 2$ in pure-`Init` Lean 4!!
     - Complete bipartite graphs $K_{a,b}$ (general formula $a^{b-1} b^{a-1}$ verified for $a,b \in \{1..5\}$ and proved algebraically via Schur complement on the `(a, b-1)` block Laplacian for ALL $a, b \ge 1$!!),
     - Wheel graphs $W_n$ (exact Lucas-number spanning tree count $L_{2n} - 2$ verified & proved via exact tridiagonal determinant recurrence!) and Platonic solids (Tetrahedron `16`, Cube `384`, Octahedron `384` — exact integer cofactor certificates in Lean 4 `decide +kernel`!).

3. **Exact Foster Effective-Resistance Sum Theorem & Rayleigh Monotonicity Certificate:**
   - Prove the **general exact Foster identity** algebraically in pure-`Init` Lean 4 (`[]` zero axioms!): for any symmetric positive-definite reduced Laplacian $L_0$ (of size $m = n - 1$) and edge-incidence matrix $B$ with $L_0 = B^\top B$ (or weighted $L_0 = B^\top W B$ with positive conductances $w_e > 0$):
     $$\sum_{e \in E} w_e \, b_e^\top L_0^{-1} b_e = \operatorname{tr}\bigl(W^{1/2} B L_0^{-1} B^\top W^{1/2}\bigr) = \operatorname{tr}\bigl(L_0^{-1} B^\top W B\bigr) = \operatorname{tr}(I_{n-1}) = n - 1!$$
   - Formalize the exact trace-cyclicity proof (`tr(A * B) = tr(B * A)` for arbitrary dimensions!) + exact matrix inverse trace witness so Foster's Theorem (`sum_e w_e R_eff(e) = n - 1`) holds for ALL weighted connected graphs with ZERO axioms `[]`!
   - Also certify exact rational edge effective resistances (`R_eff(e) = 2/n` on $K_n$, `R_eff(e) = 7/12` on the 3-cube, `R_eff(e) = 5/12` on the octahedron, `R_eff(e) = 1/2` on the tetrahedron — check exact Foster sum `12 * 7/12 = 7 = 8 - 1`, `12 * 5/12 = 5 = 6 - 1`, `6 * 1/2 = 3 = 4 - 1`!) AND verify exact **Rayleigh monotonicity** (adding a parallel conductance $dw > 0$ strictly decreases or preserves effective resistance via exact Sherman-Morrison formula $R'_{\text{eff}} = R_{\text{eff}} - \frac{dw \cdot (u^\top L_0^{-1} v)^2}{1 + dw \cdot v^\top L_0^{-1} v} \le R_{\text{eff}}$) in pure-`Init` Lean 4!

4. **Independent Verification Requirements (STRICT):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/kirchhoff/KirchhoffSchurFoster.lean`:
     - ZERO imports (pure `Init`), ZERO `sorry`, ZERO `axiom`.
     - Compiles cleanly with `~/.elan/bin/lean` (RC=0, zero warnings).
     - `#guard_msgs in #print axioms <thm>` on EVERY headline theorem proving **`does not depend on any axioms`** (`[]` target!).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/kirchhoff/verify_kirchhoff_foster.py`:
     - Exact `int` / `fractions.Fraction` ONLY (ZERO floats, ZERO bare `assert`).
     - Independently computes exact Laplacian cofactors, Kron reductions, Foster resistance sums, and Sherman-Morrison Rayleigh monotonicity across $K_n$ (`n=2..8`), $K_{a,b}$ (`a,b=1..5`), wheels $W_n$ (`n=3..10`), all 5 Platonic solids (Tetrahedron, Cube, Octahedron, Dodecahedron, Icosahedron!), and weighted random-integer graphs.
     - Byte-identical stdout across ALL THREE R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, empty stderr).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/kirchhoff/REPORT_LPI272J_KIRCHHOFF.md`:
     - Concise rigorous report with exact tables, theorem/axiom summary, Law-4 tags, SHA-256 hashes, ZERO em dashes (`U+2014`), and ZERO en dashes (`U+2013`).
