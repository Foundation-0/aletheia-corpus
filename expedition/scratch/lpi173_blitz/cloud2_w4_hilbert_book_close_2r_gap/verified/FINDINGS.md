# Verified Findings: Hilbert-Book Universal Obstructions & Exact Sharp Thresholds (`r = 37` & `r = 42`)

## 1. Key Mathematical Upgrade (SOP-27 Why-Peel)

Inspecting both `PART1_LEAN.md`/`PART2_PYTHON.md` and `Foundation-0/math0` PR #203 (`SignedBarrier.lean`, `TiltedSharp.lean`) + PR #212 (`HilbertBookExactSlope2.lean`) revealed the exact structural relationship between the two coercivity criteria and proved that **neither $r = 37$ nor $r = 42$ is an artifact of the three-moment construction**:

1. **Formulation A (Matrix Coercivity — `PART1_LEAN.md` / `PART2_PYTHON.md`):**
   $$\|Ax - t\mathbf{1}\|^2 > 2D^2\|x\|^2 \quad \forall (x, t) \ne (0, 0) \iff n(A^\top A - 2D^2 I_r) - s s^\top \succ 0.$$
   - Universal coordinate obstruction (`Book.lower`, **zero axioms**): $n \ge \max(9, 2r + 3)$ and $n(r - 1) > 2r^2$ ($r \ge 2$).
   - **Exact phase-transition lower bound (NEW):** Coupling the $r$ coordinate tests with the all-ones test $x = \mathbf{1}$ via the square-root-free polynomial identity
     $$(p + q)^2 q_i t_i^2 - (p q_i + q t_i^2)^2 = (t_i^2 - q_i)(p^2 q_i - q^2 t_i^2) \ge 0 \qquad (r q^2 \le p^2)$$
     proves $64r < n^2$ for all $r \ge 1$ (`Book.master_sqrt`) and $n \ge 2r + 4$ for **every** $1 \le r \le 36$ (`Book.no_2r3_below_37`). At $r = 36$, $p = 6, q = 1$ gives exact equality $3(75)(36) = 36(15)^2 = 8100$, blocking $n = 75$ on the nose.
   - **End-to-end Lean formalization of rank-37 upper bound (NEW):** Rescaling with $K = 10000$, $u = \lfloor\sqrt{10^8 r}\rfloor + 2$, $L = r^6$, $D = u L^2$, $C = 10000 L^2$, $d = u L$ proves `Book.strike37`: exact entry nonnegativity, exact row norms $\le D^2$, and $10(2D^2 + D)\|x\|^2 + t^2 \le 10\|Ax - t\mathbf{1}\|^2$ for all $r \ge 37$.
   - **Combined Master Dichotomy (`Book.exact_threshold_37`):**
     $$\text{ExistsValid}(2r + 3, r) \iff r \ge 37 \qquad (\forall r \ge 1).$$

2. **Formulation B (Star-Cone Signed-Inertia Coercivity — PR #203 / PR #212):**
   $$\|Ax - t\mathbf{1}\|^2 > 2D^2\|x\|^2 + 2t^2 \quad \forall (x, t) \ne (0, 0) \iff (n - 2)(A^\top A - 2D^2 I_r) - s s^\top \succ 0.$$
   - Universal coordinate obstruction (`Book.cone_lower`, **zero axioms**): $n \ge \max(11, 2r + 3)$ and $n(r - 1) > 2(r^2 + 1)$ ($r \ge 2$), recovering $n_{\min}^{\mathrm{cone}}(1) = 11$ directly from $k = 2$.
   - Exact phase-transition lower bound (`Book.no_cone_2r3_below_42`): $64r < (n - 2)^2$ for all $r \ge 1$, and $n \ge 2r + 4$ for every $1 \le r \le 41$.
   - **Closing the PR #212 $42 \le r \le 1368$ Gap (`Book.strike42`):** The **same** $K = 10000$ three-moment matrix satisfies $(2D^2 + D)\|x\|^2 + 2t^2 \le \|Ax - t\mathbf{1}\|^2$ for all $r \ge 42$, tightening PR #212 from $r \ge 1369$ all the way to the exact phase transition $r \ge 42$!
   - **Combined Master Dichotomy (`Book.exact_threshold_cone_42`):**
     $$\text{ExistsValidCone}(2r + 3, r) \iff r \ge 42 \qquad (\forall r \ge 1).$$

## 2. Lean 4.36.0 Verification & Axiom Audit

- Module: `studies/hilbert-book-sharp-threshold/HilbertBookSharpThreshold.lean` (`import Init` only, 2,087 lines, 84 theorems: 68 public, 16 private, 0 `sorry`, 0 custom axioms).
- Compiler: `leanprover/lean4:v4.36.0` with `-DwarningAsError=true` -> **PASS**.
- Independent kernel replay: `leanchecker -v` -> **PASS**; `leanchecker --fresh` -> **PASS**.
- Axiom audit (`#print axioms`):
  - **Zero axioms (`[]`)**: `Book.budget`, `Book.scale`, `Book.sharp`, `Book.lower`, `Book.cone_sharp`, `Book.cone_lower`.
  - **`[propext]` only**: `Book.master_ineq`, `Book.master_sqrt_step`, `Book.master_b3`, `Book.no_2r3_below_37`, `Book.no_cone_2r3_below_42`.
  - **Standard Lean 4 axioms (`[propext, Classical.choice, Quot.sound]`)**: `Book.master_sqrt`, `Book.strike37`, `Book.strike42`, `Book.universal_obstruction`, `Book.exact_threshold_37`, `Book.universal_cone_obstruction`, `Book.exact_threshold_cone_42`.

## 3. Exact Integer Python Oracle (`3x R4`)

- File: `studies/hilbert-book-sharp-threshold/verify_hilbert_book_sharp_threshold.py`.
- AST check: **0 bare `assert` statements, 0 float literals**.
- Strict execution matrix: 3 rounds × 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) = **9/9 PASS**.
- Coverage per run: **37 matrix accepts, 59 matrix rejections, 8,204 exact parameter/obstruction checks** (including exact Bareiss–Sylvester separation at $r = 36$ failing both, $r \in \{37, 38, 39, 40, 41\}$ passing FormA and failing FormB, $r \in \{42, 43, 49, 64\}$ passing both, plus $2r+2$ truncations, rank-1 tail collapses, row-norm violations, and negative-entry controls).

## 4. SHA-256 Checksums

- `HilbertBookSharpThreshold.lean`: `d4eba90a71f6d5a612147ab30e3189c218cfeb4ee85ae72dabdcaa12fb4d1538`
- `verify_hilbert_book_sharp_threshold.py`: `55e9ef54caf91504735d4b601abffeff945f010b0976383c70d0a692d27ec872`
- `README.md`: `35247c855009bee988456917834565c5b921e6cf0b62c4a2322990d7b4207fb0`
- `HEADLINER_ENTRY.json`: `540187bb9ddb9a601108a0e1cd42cd4d87d631adcf29885e8053c38282ce79d8`
- `lean-toolchain`: `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`

## 5. Open Regime Assessment

- For the question "at which ranks does $n_{\min}(r) = 2r + 3$?", **zero gap remains** in either formulation (`r >= 37` iff for matrix coercivity, `r >= 42` iff for star-cone coercivity).
- The only remaining open question is determining the exact values of $n_{\min}(r) \ge 2r + 4$ inside the finite below-threshold bands ($2 \le r \le 36$ for matrix coercivity; $8 \le r \le 41$ for star-cone coercivity).
