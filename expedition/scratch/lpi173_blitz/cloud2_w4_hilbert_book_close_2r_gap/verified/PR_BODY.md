## Summary

This PR proves both universal Hilbert-Book lower obstructions and exact sharp threshold dichotomies for $n_{\min}(r) = 2r + 3$ inside a single self-contained Pure-`Init` Lean 4.36.0 module (`studies/hilbert-book-sharp-threshold/HilbertBookSharpThreshold.lean`), alongside an independent exact-integer Bareiss–Sylvester verification oracle.

For a nonnegative integer matrix $A \in \mathbb{N}^{n \times r}$ ($D > 0$, $r \ge 1$) whose rows satisfy $\sum_{j=0}^{r-1} A_{ij}^2 \le D^2$, we prove end-to-end:

1. **Zero-axiom universal coordinate obstructions** (`Book.budget`, `Book.scale`, `Book.sharp`, `Book.lower`, `Book.cone_sharp`, `Book.cone_lower` — empty axiom list `[]`):
   - Matrix coercivity ($\|Ax - t\mathbf{1}\|^2 > 2D^2\|x\|^2$): $n \ge \max(9, 2r + 3)$ for all $r \ge 1$, and $n(r - 1) > 2r^2$ for all $r \ge 2$.
   - Star-cone coercivity ($\|Ax - t\mathbf{1}\|^2 > 2D^2\|x\|^2 + 2t^2$): $n \ge \max(11, 2r + 3)$ for all $r \ge 1$, and $n(r - 1) > 2(r^2 + 1)$ for all $r \ge 2$.
2. **Exact phase-transition obstructions** (`Book.master_sqrt`, `Book.no_2r3_below_37`, `Book.no_cone_2r3_below_42`):
   - Coupling the $r$ coordinate tests with the all-ones vector via the square-root-free row interpolation identity $(p + q)^2 q_i t_i^2 - (p q_i + q t_i^2)^2 = (t_i^2 - q_i)(p^2 q_i - q^2 t_i^2) \ge 0$ yields $64r < n^2$ (matrix) and $64r < (n - 2)^2$ (star-cone) for all $r \ge 1$, and rules out $n = 2r + 3$ completely for every $1 \le r \le 36$ under matrix coercivity and every $1 \le r \le 41$ under star-cone coercivity.
3. **Rescaled three-moment construction and sharp iff characterisations** (`Book.strike37`, `Book.strike42`, `Book.exact_threshold_37`, `Book.exact_threshold_cone_42`):
   - Rescaling the three-moment construction with precision parameter $K = 10000$ ($u = \lfloor\sqrt{10^8 r}\rfloor + 2$, $L = r^6$, $D = u L^2$, $C = 10000 L^2$, $d = u L$) certifies exact entry nonnegativity, exact row norms $\le D^2$, and strict coercivity at $n = 2r + 3$ from the exact opening rank of both windows:
     - `Book.exact_threshold_37`: `ExistsValid (2 * r + 3) r ↔ 37 ≤ r` for every $r \ge 1$.
     - `Book.exact_threshold_cone_42`: `ExistsValidCone (2 * r + 3) r ↔ 42 ≤ r` for every $r \ge 1$.
   - Combined with `feasibleDim_of_rows` and `feasible_lower_bounds` in #203, `Book.strike42` closes the entire $42 \le r \le 1368$ threshold gap left open in #212.

## Verification

- **Lean 4.36.0 (`import Init` only):** 84 theorems (68 public, 16 private), 0 `sorry`, 0 custom axioms; compiles cleanly with `lean -DwarningAsError=true` and passes both `leanchecker -v` and `leanchecker --fresh`.
  - Zero axioms (`[]`): `Book.budget`, `Book.scale`, `Book.sharp`, `Book.lower`, `Book.cone_sharp`, `Book.cone_lower`.
  - `[propext]` only: `Book.master_ineq`, `Book.master_sqrt_step`, `Book.master_b3`, `Book.no_2r3_below_37`, `Book.no_cone_2r3_below_42`.
  - Standard Lean axioms (`[propext, Classical.choice, Quot.sound]`): `Book.master_sqrt`, `Book.strike37`, `Book.strike42`, `Book.universal_obstruction`, `Book.exact_threshold_37`, `Book.universal_cone_obstruction`, `Book.exact_threshold_cone_42`.
- **Exact-integer Python oracle (`verify_hilbert_book_sharp_threshold.py`):** 0 bare `assert`s, 0 floats; passed 9/9 executions (3 rounds × `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with 37 matrix accepts, 59 matrix rejections (including sharp separation of $r = 37 \dots 41$ passing matrix coercivity and failing star-cone coercivity, $2r+2$ row truncations, rank-1 tail collapses, row-norm violations, and negative entries), and 8,204 exact parameter/obstruction checks per run.
- **Headliner schema:** `studies/hilbert-book-sharp-threshold/HEADLINER_ENTRY.json` validated with `scripts/build_site.py` (`check_records` returned 0 errors).

## Artifacts

- `studies/hilbert-book-sharp-threshold/HilbertBookSharpThreshold.lean` (`sha256: d4eba90a71f6d5a612147ab30e3189c218cfeb4ee85ae72dabdcaa12fb4d1538`)
- `studies/hilbert-book-sharp-threshold/verify_hilbert_book_sharp_threshold.py` (`sha256: 55e9ef54caf91504735d4b601abffeff945f010b0976383c70d0a692d27ec872`)
- `studies/hilbert-book-sharp-threshold/README.md` (`sha256: 35247c855009bee988456917834565c5b921e6cf0b62c4a2322990d7b4207fb0`)
- `studies/hilbert-book-sharp-threshold/HEADLINER_ENTRY.json` (`sha256: 540187bb9ddb9a601108a0e1cd42cd4d87d631adcf29885e8053c38282ce79d8`)
- `studies/hilbert-book-sharp-threshold/lean-toolchain` (`sha256: 582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`)

## Scope Notes

- No existing study directories (`studies/hilbert-book-exact-slope-2/`, `studies/hilbert-book-signed-inertia/`) are modified.
- Exact minimal arm counts $n_{\min}(r) \ge 2r + 4$ in the finite below-threshold bands ($2 \le r \le 36$ for matrix coercivity; $8 \le r \le 41$ for star-cone coercivity) remain open.
- Independent literature priority has not been established.
