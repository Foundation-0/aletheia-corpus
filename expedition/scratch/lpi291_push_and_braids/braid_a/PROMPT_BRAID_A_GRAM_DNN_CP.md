# Braid A: Unifying Rank-3 Doubly-Nonnegative Cones and the Trace-One 3x3 Gram Moment Envelope

We are NOT looking for incremental decimal tweaks. We are hunting a **single structural mathematical object** that sits behind two independent exact results we just proved in rank-3 Euclidean geometry, and testing whether it unlocks an infinite family of theorems at once.

## Inputs in `./inputs/`
- `WHY_PEEL_SPECTRAL_TURAN_VERGE.md` and `WeightedSpectralTuranCounterexample.lean` and `verify_cluster2_exact.py`: exact rank-3 witnesses in `Z^3` breaking the weighted spectral bound `(omega - 1)/omega` at `omega = 3` (`n=9, 10`), `omega = 4` (`n=13, 14`), `omega = 5` (`n=16`), and `omega = 6` (`n=22`), driven by a strictly-positive `n=9` Gram matrix that is doubly nonnegative (`DNN`) yet not completely positive (`CP`). In `R^2`, every pairwise-acute configuration rotates into the positive quadrant (`DNN = CP`), so the bound holds unconditionally.
- `SOP27_WHY_PEEL_MAXWELL_CONTINUUM.md` and `verify_cluster3_maxwell_continuum.py`: exact 3D trace-one Gram moment diagram `(E, F) = (e_2(S), e_3(S))` where `S = sum mu_i u_i u_i^T` (`tr(S) = 1`), governed by the sharp cubic feasible envelope `max(0, 1 - 3r^2 - 2r^3) <= 27F <= 1 - 3r^2 + 2r^3` (`r = sqrt(1 - 3E)`), the singular line `det(3S - I) = 27F - 9E + 2 = 0`, and the exact transition from the planar strictly convex 3-cusp disk (max 4 equilibria) to 3D (`5/1/3`, `24/24/18`).

## Four Concrete Investigations (Aiming for a Universal Theorem, Not Casework)

### 1. Exact Moment-Diagram Projection of All Extremal Rank-3 Witnesses
For every exact weighted witness from `verify_cluster2_exact.py` (`omega = 3` at `n=9, 10`, all-positive `n=9`, `omega = 4` at `n=13, 14`, `omega = 5` at `n=16`, `omega = 6` at `n=22`), form the normalized rank-3 second-moment matrix `S = (sum w_i u_i u_i^T) / tr(...)` (and also the adjacency-squared / Gram-squared moment operator `M = G^2 / tr(G^2)` or `S_A = V^T A V / ...` — check which trace-1 3x3 operator carries the spectral ratio directly!).
Compute exact rational `(E, F) = (e_2(S), e_3(S))` and distance to the two cubic boundary curves `27F = 1 - 3r^2 +- 2r^3` and the singular line `27F - 9E + 2 = 0`!
**Kill-gate / surprise check:** Do the extremal `DNN \ CP` witnesses sit ON (or converge onto) the **upper** or **lower** cubic discriminant boundary (`a = b` axisymmetric double-eigenvalue cone, i.e., a circular cone in `R^3`!), OR strictly inside the interior?

### 2. Universal Construction for ALL `omega >= 3` at Once?
Right now, `omega = 3, 4, 5, 6` were broken one by one using `Z^3` vectors (`n = 9, 13, 16, 22`).
**THE BIG UNLOCK QUESTION:** Using the geometry revealed in Step 1 (for example, an axisymmetric circular cone / dihedral orbit / spherical cap / dual-cone construction in `R^3` whose Gram matrix lies in `DNN \ CP`), can you construct a **single explicit one-parameter family of rank-3 weighted `K_{omega+1}`-free graphs** that breaks `sum_{i=1}^3 lambda_i^2 / ||A||_F^2 > (omega - 1)/omega` for **EVERY integer `omega >= 3` simultaneously** (with an exact closed-form proof for all `omega >= 3`)?!
- If YES: prove the exact closed-form inequality for all `omega >= 3` (in exact algebra AND Lean 4 pure-`Init` if short and crisp!) and compute its exact asymptotic excess over `(omega - 1)/omega`!
- If an obstruction stops a single axisymmetric family at large `omega`, isolate the exact algebraic obstruction and test the next symmetry class (e.g., `D_m` / icosahedral / projective-plane lift)!

### 3. The Shared Semi-Algebraic / Cone-Duality Object (Beyond Vocabulary)
Strip all domain labels ("electrostatics", "graphs", "cliques") and compare the EXACT operators of both results:
- In 2D: every pairwise-acute cone is simplicial (`<= 2` extreme rays -> rotates into `R_+^2`, `DNN = CP`); simultaneously, the 3-atom balance disk `M` is strictly convex with degree-fixed 3 cusps and 0 inflections (max 4 equilibria).
- In 3D: non-simplicial acute cones exist (`>= 4` extreme rays inside an acute circular cone of half-angle `< pi/4` -> `DNN != CP`!), AND the 3x3 trace-1 moment envelope opens a non-trivial cubic interior between the prolate (`a = b < c`) and oblate (`a < b = c`) axisymmetric boundaries `27F = 1 - 3r^2 +- 2r^3`!
Formulate the **exact bare mathematical object** (e.g., the **acute spherical cone / completely-positive rank-3 moment map** `Phi_3: P(C_acute) -> Delta_3`, where `C_acute subset S^2` has diameter `< pi/2`) and determine:
- What exact extremal invariant of `Phi_3` governs BOTH (a) the maximum of `||G_H||_F^2` over `K_{omega+1}`-free supports `H` (the copositivity gap), AND (b) the Hessian signature / bifurcation locus `det(3S - I) = 0` of spherical charge equilibria?
- Does this same cone-duality gap give a **concrete, falsifiable test** on the 3rd domain (exact convex dual extreme rays in union-closed set fibres, or low-rank positive-semidefinite relaxations)?

### 4. Exact Verification & Deliverables
1. Write `verify_braid_a_exact.py` (exact `fractions.Fraction` / `int` arithmetic, ZERO bare `assert`s, negative tamper controls) and verify 3-mode R4 bit-identical stdout (`-I -B`, `-I -O -B`, `-I -B -W error`).
2. If you prove the universal `all omega >= 3` theorem (or exact `(E, F)` boundary identity), formalize the core exact algebraic theorem in pure-`Init` Lean 4 (`BraidAUniversalRank3.lean`, `0 sorry`, `0 axioms []`, `lean` `rc=0`)!
3. Write `BRAID_A_RANK3_CONE_OBJECT.md` (clean public prose: NO em/en dashes `U+2014`/`U+2013`, NO `[REDACTED_SECRET:unix_home_path]` paths, NO internal tracking IDs) AND a `<=22` line receipt `RECEIPT_BRAID_A.md` with exact formulas, verdicts, and SHA-256 hashes. Ensure zero `__pycache__`.
