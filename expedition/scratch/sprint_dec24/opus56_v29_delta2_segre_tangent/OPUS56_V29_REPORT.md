# OPUS56_V29 REPORT — Delta = 2 Segre-Tangent Reachability (Init-only Lean 4.37.1)

**Deliverable:** `deliverable/` (PR #104, `Foundation-0/math0`: `studies/delta2-segre-tangent-cayley-obstruction/`)
**Verdict: PASS.** 10 modules, 27 theorems, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/Mathlib. `lake build --wfail` = 25 jobs clean; `lake env leanchecker --fresh -v Delta2SegreTangent` = exit 0; all 27 theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## The 27 theorems (namespace `Delta2SegreTangent`)

Main characterization: `delta2_mod_p2_iff_secant_or_tangent`, `delta2_mod4_iff_secant_or_tangent`, `delta2_exact_iff`, `tan_absorbs_diagonal`.
Invariance and cores: `secTan_act`, `secTan_act_iff`, `secTan_iff_of_core`, `reach_iff_core_isotropic`, `reach_iff_core_cayley_square`, `reach4_iff_core`, `reach_iff_exists_isotropic_core`.
Obstructions: `secTan_minors_vanish`, `not_reach_of_minor1`, `not_reach_of_minor2`, `not_reach_of_minor3`.
2x2x2 closed forms: `cayley_eq_disc`, `secTan_iff_isotropic`, `isotropic_iff_cayley_square`, `isotropic_two_iff`, `cayley_odd_of_not_secTan`, `cayley_mod2_not_criterion`, `not_secTan_two_iff`, `not_secTan_three_iff`.
Kernel censuses: `census_f2_excluded`, `census_f2_cayley_odd`, `census_f3_excluded`, `census_f3_cayley_nonzero`.

## Exact mathematical novelty

- `delta2_mod_p2_iff_secant_or_tangent` (Main.lean:224): for EVERY prime p and all dimensions, two integer rank-1 tensors with x1 + x2 = p*E (mod p^2) exist iff E mod p lies in sigma_2 union Tan. Both directions proved; the edge cases x_i = 0 (mod p) are handled by `rank1_zero_factor`, `rank1_div`, `scalar_transport`.
- `not_secTan_two_iff` (Census.lean:28): over F_2, T is outside sigma_2 union Tan iff all three pencil coefficients qA, qB, qC are odd. This is where characteristic 2 splits from odd primes.
- `isotropic_iff_cayley_square` (Criterion.lean:21): for odd p, T is inside sigma_2 union Tan iff Cayley's hyperdeterminant is a square mod p. The proof needs p not dividing 2 (`not_dvd_two`), which is exactly what excludes p = 2.
- `cayley_mod2_not_criterion` (Criterion.lean:141): the rank-2 diagonal tensor lies INSIDE sigma_2 yet has hyperdeterminant 1. Together with `census_f2_cayley_odd` (120 of 256 tensors have odd hyperdeterminant) versus `census_f2_excluded` (only 12 are excluded), Det mod 2 is provably NOT the criterion over F_2; the pencil coefficients are (`isotropic_two_iff`).
- `not_secTan_three_iff`: over F_3 the excluded tensors are exactly those with cayley = 2 (mod 3); `census_f3_excluded` = 864 and `census_f3_cayley_nonzero` = 4320, both by `decide +kernel`.

## Exact computational receipts (solver and independent verifier agree on every shared field)

Censuses (total, rank-1, sigma_2, Tan, |sigma_2 ∩ Tan|, union, reach, excluded):
- F_2 2x2x2: 256, 28, 190, 136, 82, 244, 244, 12. Pencil criterion matches the 12 excluded; hyperdeterminant odd on 120, so not a criterion.
- F_3 2x2x2: 6561, 129, 4161, 2241, 705, 5697, 5697, 864. Non-square hyperdeterminant matches the 864 excluded; 4320 have nonzero hyperdeterminant.
- F_2 2x2x3: 4096, 64, 1114, 736, 358, 1492, 1492, 2604.
Direct mod-p^2 reachability equals sigma_2 union Tan in all three censuses.

FMM schemes (defect b = (F - T)/2 mod 2, canonically reduced modulo the scheme tangent space; R, defect weight, tangent rank, reduced weight, reduced flattening ranks):
- atgl: 47, 1010, 2117, 34, (5,7,7); c3: 47, 1298, 2117, 74, (5,8,13)
- f444: 47, 396, 2117, 12, (3,3,5); optf444: 47, 640, 2117, 24, (3,4,6)
- path47: 47, 396, 2117, 87, (3,11,8); f445: 60, 1743, 3163, 143, (7,18,14)
- optf445: 60, 997, 3158, 105, (5,8,13)
All seven canonical reduced defects have a flattening rank above 2 in some mode, so that representative lies outside sigma_2 union Tan by the proved necessary condition (`secTan_flat1/2/3`). This is a one-sided check on the canonical representative; a coset-wide decision requires 2x2x2 core extraction via `reach_iff_core_isotropic`, which these receipts do not perform.

## Verification record

- Python: zero bare `assert` (AST-checked both files); byte-identical stdout under `-I -B`, `-I -O -B`, `-I -B -W error`; exit 0 all six runs; solver ~69 s, verifier ~11 s.
- Verifier stall fixed: mod-p^2 reachability is now computed by exact mod-p class grouping (reach = union over classes A of supp(A) + Bset(A) + Bset(-A)) instead of a ~55M-pair scan over rank-1 tensors mod 9; validated set-identical against the brute-force computation on both F_2 censuses and against the expected F_3 count 5697.
- Canonical reduction fixed in BOTH programs: the tangent basis is now kept in fully reduced echelon form with lowest-bit pivots, giving the unique coset representative with all pivot columns cleared. The prior order-dependent reductions disagreed between solver and verifier; after the fix they are identical on every field, and both receipts were regenerated.
- apros gate on `deliverable/README.md` (`--dupes --strict`): PASS, 0 failures, 0 warnings.
- `SHA256SUMS`: 33 files, `sha256sum -c` 100% OK. SHA256 of `SHA256SUMS`: `63167426f30573c4abde3aea10a4ddf493b09e871c02d247cba6f0d7379f00af`.
