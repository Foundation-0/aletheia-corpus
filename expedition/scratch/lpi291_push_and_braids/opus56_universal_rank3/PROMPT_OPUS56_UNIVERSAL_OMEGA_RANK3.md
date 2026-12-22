# Universal Rank-3 Cone Construction: Breaking Weighted Spectral Turan for ALL `omega >= 3` Simultaneously

We are NOT looking for one more individual `omega = 7` witness. We want a **single groundbreaking geometric theorem and universal object** in `R^3` that resolves the entire infinite sequence `omega = 3, 4, 5, 6, ...` at once — AND explains the exact boundary of the rank-3 doubly-nonnegative-not-completely-positive (`DNN \ CP`) cone!

## Inputs in `./inputs/` (all from our verified Cluster 2 deliverables)
- `WHY_PEEL_SPECTRAL_TURAN_VERGE.md`
- `WeightedSpectralTuranCounterexample.lean`
- `verify_cluster2_exact.py`

## Mission (Pure Rank-3 Euclidean / Convex / Spectral Geometry)
1. **Universal Infinite-Family Construction (`ALL omega >= 3` at once!):**
   - Look closely at why ALL four of our exact witnesses (`omega = 3` on 9/10 vertices, `omega = 4` on 13/14, `omega = 5` on 16, `omega = 6` on 22) live inside **3 dimensions (`Z^3`)** with pairwise nonnegative inner products!
   - Construct an **explicit, closed-form infinite family** of weighted `K_{omega+1}`-free graphs `G_omega` (with rank-3 vectors in `R^3` / `Q^3` and nonnegative weights — e.g., circular/axisymmetric cone rings, dihedral/bipartite-circulant lifts, or blowing up a finite `DNN \ CP` seed!) that strictly violates
     `(lambda_1^2 + lambda_2^2 + lambda_3^2) / ||A||_F^2 > (omega - 1) / omega`
     (via exact Gram-matrix Frobenius / trace ratio `||G_H||_F^2 / ...` or exact top-3 Rayleigh lower bound) for **EVERY integer `omega >= 3` simultaneously**!
   - Compute the **exact closed-form rational excess** `Delta(omega) > 0` as a function of `omega`, AND determine its exact asymptotic scaling as `omega -> infinity` (does the excess scale like `c / omega^2`, `c / omega^3`, or can a sharper rank-3 construction beat `1 - 1/omega` by a strictly larger order?!)!
2. **Exact Characterization of the Rank-3 `DNN \ CP` Supremum Object:**
   - For fixed `omega = 3` (and general `omega`), what is the **continuum limit object** as `n -> infinity` (a probability measure `mu` supported on an acute subset of `S^2`, i.e., `u . v >= 0` for all `u, v in supp(mu)`, paired with a `K_{omega+1}`-free measurable graphon/support `H subset supp(mu)^2`)?
   - Does the extremal measure concentrate on an **axisymmetric circular cone** (double eigenvalue of the 3x3 second-moment matrix `S = integral u u^T dmu(u)` — i.e., `S` sitting on the upper or lower boundary of the trace-1 eigenvalue simplex `27 e_3(S) = 1 - 3r^2 +- 2r^3`!), OR on a discrete spherical polytope (like a regular `m`-gon ring + apex / antiprism)?
   - Test both analytically and numerically (`n = 9..60` exact rational lifts) to nail the exact geometry of the continuum supremum!
3. **Also Check `n_min` Rigorously (`n = 6, 7, 8`) or Unweighted Threshold:**
   - Only if quick and clean: check whether the `n = 9` exact witness is the true minimum order for `omega = 3` (or whether a sharper `n = 8` witness exists via the continuum cone insight!).
4. **Formalize & Verify:**
   - Write `UniversalRank3SpectralTuran.lean` (pure-`Init` Lean 4.37.1, `0 sorry`, `0 axioms []`, `lean` `rc=0`) proving the **ALL `omega >= 3`** algebraic inequality (symbolic in `omega : Nat`, `omega >= 3` — NOT just finite instances!!).
   - Write `verify_universal_omega_rank3.py` (exact `fractions.Fraction` / `int`, ZERO bare `assert`s, negative tamper controls, checking `omega = 3..25` + symbolic polynomial identity) and verify 3-mode R4 bit-identical stdout (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Write `UNIVERSAL_RANK3_CONE_THEOREM.md` (clean public prose: NO em/en dashes `U+2014`/`U+2013`, NO `[REDACTED_SECRET:unix_home_path]` paths, NO internal tracking IDs) AND `RECEIPT_UNIVERSAL_RANK3.md` (`<=20` lines) with exact closed-form theorem, continuum limit findings, Lean axiom check, and SHA-256 hashes. Zero `__pycache__`.
