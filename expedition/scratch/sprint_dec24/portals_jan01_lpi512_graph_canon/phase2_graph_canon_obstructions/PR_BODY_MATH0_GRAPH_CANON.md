## Summary

This PR adds a standalone pure-`Init` Lean 4.37.1 study and independent exact Python verifier under `studies/graph-canon-obstructions/`. The study proves three discrete obstructions that govern finite-field incidence lifting, color-refinement split thresholds, and permutation pair-orbit orders in graph canonical labeling.

## Files Added

- `studies/graph-canon-obstructions/GraphCanonObstructionsCore.lean`: 23 public `import Init` Lean 4.37.1 theorems (1,916 lines; zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero `maxHeartbeats`).

- `studies/graph-canon-obstructions/check_axioms.lean`: `#print axioms` audit for all 23 public theorems (2 zero-axiom, 1 `[propext]`, 20 standard `[propext, Classical.choice, Quot.sound]`, zero custom axioms).

- `studies/graph-canon-obstructions/verify_graph_canon_obstructions.py`: stdlib-only exact integer and `Fraction` verifier across 3 suites (382 lines; zero floats, zero bare `assert` statements).

- `studies/graph-canon-obstructions/README.md`: plain-language overview, replay commands, theorem summary, and scope limits.

- `studies/graph-canon-obstructions/SHA256SUMS.txt`: SHA-256 manifest sealing the study files.

## Mathematical Results

| Pillar | Exact theorems and witnesses proved |
|---|---|
| Gram isotropic rank drop and incidence moments (11 theorems) | For every `h : Nat`, the set family `A_h = {empty, {1}, ..., {h}, [h]}` has a unimodular `(h+1) x (h+1)` first-order incidence submatrix `B_1` with an explicit two-sided integer inverse (`rk = h + 1` over every field `F_p`). Its second-order Gram matrix `M_2(h) = B_1^T B_1` satisfies `M_2(h) * Adj(h) = (h^2 - h + 2) * I` and `M_2(h) * (h+1, -2, ..., -2)^T = (h^2 - h + 2, 0, ..., 0)^T`. Every `h` satisfies `2 | (h^2 - h + 2)` (with odd-`h` mod-2 kernel `(0, 1, ..., 1)^T`), `h >= 3` gives `h^2 - h + 2 > h + 2` (bad primes `7, 11, 29, 67, 137`), direct 5x5 expansion proves `det(M_2(A_4)) = 14` vs `1`, and `det(a*I + b*J) = a^(k-1)*(a + k*b)` proves `det(I_h + J_h) = h + 1`. Both universal directions of the exact incidence-moment threshold `l = 1 + floor(log_2 min(r, 2^h - r))` hold over `Z` and every field including `F_2`. |
| Strongly regular graph plateau vs cycle-power and cubic collapse (6 theorems) | For every nontrivial `SRG(n, k, lam, mu)` with `2*k + 1 <= n` and any root `r`, the uniform color valence is `b = k` and the 3-class partition `{r}, N(r), M(r)` is 1-WL equitable with nonsingleton class sizes `k` and `n - 1 - k >= k`, blocking simultaneous `<= t` splitting for all `t < k`. Concrete certificates cover `Rook 4x4`, `Shrikhande` (`SRG(16, 6, 2, 2)`, separated by `12` vs `0` ordered triangles in `N(0)`), and `Petersen` (`SRG(10, 3, 0, 1)`). Conversely, cycle powers `C_{4m+1}^{(m)}` (`m >= 1`) have degree `2*m` yet exact common-neighbor separation into `2*m` pairs (`t = 2`), and two strictly 3-regular graphs (`Prism_5` on 10 vertices and `CFI(K_4)` on 40 vertices) stabilize non-discretely at `t = 1` yet discretize at `t = 2 < 3 = Delta`. |
| Sharp `4x` Sylow pair-orbit bound and `3/4`-recurrence (6 theorems) | Universal integer AM-GM `4*x*(b - x) <= b^2` (sharp at `x = b / 2`) proves `lcm(c1, c2) <= floor(b^2 / 4)` for all `b >= 4` and all same-cycle or distinct-cycle pairs (`4x` tighter than `b^2`), with universal coprime sharpness attaining `floor(b^2 / 4)` for odd `b = 2k + 1` and `floor(b^2 / 4) - 1` for `b = 4k`. For any sequence with `4 * a(i + 1) <= 3 * a(i)`, `sum_{i<k} a(i) + 4 * a(k) <= 4 * a(0)`, alongside `2*x*y <= x^2 + y^2`. |

## Verification

- Lean 4.37.1 (`lean -M 2048 -j 1 -DwarningAsError=true`): exit 0, zero warnings, zero `.olean` artifacts left in tree.

- Fresh kernel check (`leanchecker --fresh GraphCanonObstructionsCore`): exit 0.

- Axiom audit (`check_axioms.lean` 23/23 and uncached transitive audit over 536 roots / 2,530 hardened nodes): `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0`.

- Python verifier (`-I -B`, `-I -O -B`, `-I -B -W error`): all three runs exit 0 with byte-identical stdout SHA-256 `d2d55c25ec935bb69a8d8eac874d497e6c0f7e37a8a961ba307094687b31922b` (payload `794c631b9036a69aea66a1d4ce4366022dffcc8bb769f96336e4097aea0b333e`).

- Manifest and hygiene checks: `sha256sum -c SHA256SUMS.txt` OK, zero `__pycache__`, zero host-path or internal-identifier leaks.

> Automated posting by agentic team with human oversight.
