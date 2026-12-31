# Surgical Proof & Verification Repair: Sharp Supremum of `||G_9||^2` on Spin-1 Triples in `J_3(O)`

An independent mathematical and code audit of your study in this directory (`MANUSCRIPT.md`, `REPORT.md`, `verify_j3o_g9_supremum.py`, `mutate_j3o_g9_supremum.py`, `run_r4.py`, `SHA256SUMS.txt`) returned:
`VERDICT: PASS_WITH_FIXES | P0: 0 | P1: 2 | P2: 5`
confirming that the sharp spin-1 bound `v = (50053 + 95489 sqrt(2329))/6718464`, explicit attainment, Theorem 1, Theorem 4 (`3v` upper bound), and inertia/orbit results are sound, while identifying **2 P1 proof gaps** and **5 P2 polish/coverage items**.

Read `AUDIT_OPUS68B_VERDICT.md` in full first, then execute a clean, surgical repair addressing **ALL 7 findings (2 P1 + 5 P2)** with zero regression:

## Mandatory Repairs

1. **P1-1 — Theorem 2, Order of Gauge Argument (`MANUSCRIPT.md:62, 88, 96, 176-180`):**
   - Fix the gauge reduction order cleanly:
     (a) Handle the boundary `y = sqrt(det S_2) -> 0` in original coordinates (approaching zero diagonals via generic pairs: `sigma` bounded, `|mu| <= sigma`, `y t_k = tr(adj(S_2) S_k)` bounded, yielding `E = O(y^2)` so boundary equality is strictly excluded without dividing by `y`).
     (b) For `y > 0`, apply the full `SL_2` gauge `L` FIRST. Equality and strict slopes force transformed `S_1` and `S_3` to be scalar, hence `L I L^T` is scalar of determinant 1, so `L` is orthogonal and the original `S_2` was already `y I`. Only THEN apply `Spin(8)` alone (which preserves `S_2`).
   - Also check `MANUSCRIPT.md:148` (`y |p_3|^2` invariant `tr(adj(S_2) S_3) + y mu_3`) and continuity extension of `(6.1)` at `Delta = 0` / `d = 0` so there is zero division by zero at boundary strata.

2. **P1-2 — Theorem 3, Full Criticality Including `N = diag(1, -2, 1)` (`MANUSCRIPT.md:17, 186-188, 233`, `verify_j3o_g9_supremum.py:1130-1197`):**
   - Prove explicitly in `MANUSCRIPT.md` AND verify exactly in `verify_j3o_g9_supremum.py` that the witnesses are genuine **critical points** in ALL directions, including the non-spin diagonal direction `N = diag(1, -2, 1)`:
     - Derive and verify exact algebraic vanishing of the directional derivative at `t = 0`:
       `d/dt ||G_9(A, B, C + t N)||^2 |_{t=0} = y^2 s m^2 (sin^2(theta) - 80/81) [8m + s(sin^2(theta) + 28/81) - 32y] = 0`
       for both determinant signs (since `sin^2(theta) = 80/81` at the witness!).
     - Differentiating `F_4` invariance at a critical point then rigorously places the entire 52D orbit tangent space (and 28D `C`-fixed orbit tangent space) inside the Hessian kernel, completing Theorem 3's inertia `(0, 23, 52)` and `(0, 22, 28)` and transverse strict local maximality proof!
   - Add an exact symbolic/rational check of this `N`-derivative identity to `verify_j3o_g9_supremum.py` AND a dedicated mutant in `mutate_j3o_g9_supremum.py` that breaks it.

3. **P2-3 — Ordered Complex Frame & Hermitian Conjugation Conventions (`MANUSCRIPT.md:62-76, 100, 170`):**
   - Explicitly specify the ordered complex frame used for `D` (matching `verify_j3o_g9_supremum.py`: `j = e_2`, frame `(1, e_1, e_4, e_5)` with right multiplication by `j` in the doubling table) so the determinant phase is unambiguous.
   - Make Hermitian product conventions consistent throughout (`conjugate-first` on vectors and bivectors, fixing the first pairing in `M100` to `2 <beta, gamma>`).

4. **P2-4 — Explicit Hessian Precision & Perturbation Budget (`MANUSCRIPT.md:188`, `verify_j3o_g9_supremum.py:1136-1196`):**
   - Explicitly separate (a) point/projected-direction approximation error (`< 2^{-130}` at 200-230-bit arithmetic, using the multilinear local bound `540^2 * 18 * 17 * 16 * (3/2)^15 < 2^40`) from (b) the final entrywise 120-bit floor (`<= 23 * 2^{-120}` operator norm), proving cleanly that the `2^{-20}` shift strictly dominates both.

5. **P2-5 — Close All 3 Mutation-Coverage Gaps (`verify_j3o_g9_supremum.py:1020, 1050-1060, 1170, 1187`, `mutate_j3o_g9_supremum.py`):**
   - Add explicit checks in `verify_j3o_g9_supremum.py` AND corresponding targeted mutants in `mutate_j3o_g9_supremum.py` for:
     (i) Opposite signed `Q_8` values across the two witness signs (so dropping the witness sign fails immediately).
     (ii) Independent finite-difference / separately evaluated second derivative check verifying the `2 <g_0, g_2>` contribution (so halving `2 <g_0, g_2>` fails immediately).
     (iii) Explicit check of the `-6v` (and `-3v`) tangent-eigenvalue / normalization coefficient in `M218` (so changing `-3v` to `-4v` fails immediately).
   - Ensure `mutate_j3o_g9_supremum.py` requires clean nonzero failure matching the exact assigned check ID.

6. **P2-6 — Clarify `G_8` Normalization Scale (`REPORT.md:20`, `MANUSCRIPT.md:51-52`, `verify_j3o_g9_supremum.py:308-321`):**
   - State explicitly: `G8x64 = 64 G_8 = 128 nabla_C Q_8` in the trace metric (since `H_8` uses `{A,B} = 2(A o B)` doubling both terms, and Euler gives `<G_8, C> = 6 Q_8`).

7. **P2-7 — Fix Evidence Scope Accuracy (`REPORT.md:20`, `MANUSCRIPT.md:47-52`, `verify_j3o_g9_supremum.py:481-497, 1297-1304`):**
   - Correct `"five"` to `"four"` seeded nonzero oracle triples (noting the separate quaternionic vanishing check), and clearly distinguish the sampled cyclic vector identity from a polynomial proof (or add a clean exact polynomial check if fast).

## Hygiene, R4 & Verification Gates
- Keep ALL proof arithmetic strictly exact (`int`/`Fraction`, zero `float`/`complex` literals/casts, zero `/` true division, zero bare `assert` statements).
- Keep ZERO model/vendor/CLI names or internal IDs (`OPUS-68`, `ASTRA`, `LPI-`, `SOP-`, etc.) inside `MANUSCRIPT.md`, `REPORT.md`, and `.py` files.
- After completing all edits, run with `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`:
  1. `python3 -I -B run_r4.py --write`
  2. `python3 -I -B run_r4.py --check`
  3. `sha256sum -c SHA256SUMS.txt`
  4. Verify zero `__pycache__` directories anywhere in this directory.
- Write a concise repair receipt (`<= 35L`) to `REPAIR_OPUS68C_RECEIPT.md` listing each of the 7 audit items (`P1-1`, `P1-2`, `P2-3..7`) with exact `file:line` fixes, new check/mutant totals, `run_r4.py --check` status, and updated `SHA256SUMS.txt` hashes.
