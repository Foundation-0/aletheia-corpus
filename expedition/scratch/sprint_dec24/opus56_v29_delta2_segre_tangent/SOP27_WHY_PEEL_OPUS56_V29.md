# SOP-27 Why-Peel x SOP-25 False-Bedrock Sieve — OPUS56_V29 (Delta = 2 Segre-Tangent)

**Scope.** Four false-bedrock assumptions (T1 to T4) about Delta = 2 mod-p^2 reachability, each peeled by a proved theorem or an exact census in `deliverable/`. Every claim below is backed by a named Lean theorem or a receipt field; nothing is folklore.

## T1 — False bedrock: "Cayley's hyperdeterminant mod 2 decides reachability over F_2"

**Peeled.** `cayley_mod2_not_criterion` (Criterion.lean:141) proves the rank-2 diagonal tensor `diag222` lies INSIDE sigma_2 while its hyperdeterminant is 1 (odd). `census_f2_cayley_odd` counts 120 of the 256 F_2 2x2x2 tensors with odd hyperdeterminant, but `census_f2_excluded` counts only 12 excluded tensors. So Det mod 2 is odd on ten times as many tensors as it excludes: it is not the criterion. The exact F_2 criterion is the pencil triple: `not_secTan_two_iff` says T is outside sigma_2 union Tan iff qA, qB, qC are all odd, and the independent census confirms the 12 excluded tensors are exactly those with all three coefficients odd.

## T2 — False bedrock: "characteristic 2 follows the odd-prime pattern"

**Peeled.** For odd p the obstruction is a non-square hyperdeterminant: `isotropic_iff_cayley_square` (Criterion.lean:21) proves T is inside sigma_2 union Tan iff cayley(T) is a square mod p, and the proof explicitly needs p not dividing 2 (`not_dvd_two`), which is what excludes p = 2. At p = 2 the discriminant qB^2 - 4*qA*qC collapses to qB^2 mod 2, so isotropy of the pencil form is decided by coefficient parity alone (`isotropic_two_iff`). The lifting algebra also splits: for odd p the difference of two lifted rank-1 products carries a zero diagonal term because (-1)^3 = -1, while at p = 2 the cross term 1 + 1 = 2 contributes u*v*w, which is still absorbed into Tan by `tan_absorbs_diagonal`. Net: the criterion, the proof technique, and the cross-term bookkeeping all differ between char 2 and odd primes; a single uniform "hyperdeterminant" story is false bedrock.

## T3 — False bedrock: "flattening ranks at most 2 decide membership"

**Peeled.** Flattening ranks <= 2 are necessary (`secTan_flat1`, `secTan_flat2`, `secTan_flat3`; minors vanish by `secTan_minors_vanish`, with `not_reach_of_minor1/2/3` giving the reachability obstructions) but not sufficient. In 2x2x2 every one of the 256 tensors has all flattening ranks <= 2 (each mode has size 2), yet 12 are excluded; the decider is the pencil form of the 2x2x2 core (`reach_iff_core_isotropic`, `reach4_iff_core`). Exact implication for the 4x4 FMM schemes: the unreduced defects have full flattening ranks (16,16,16) for the 4x4x4 schemes and (16,20,20) for the 4x4x5 schemes, and after canonical reduction modulo the scheme tangent space every one of the seven schemes still has a mode with flattening rank above 2 (atgl (5,7,7), c3 (5,8,13), f444 (3,3,5), optf444 (3,4,6), path47 (3,11,8), f445 (7,18,14), optf445 (5,8,13)). So the canonical reduced representative of every scheme defect lies outside sigma_2 union Tan by the proved necessary condition.

## T4 — False bedrock: "the R -> R+2 mod-4 lifting question is decided by linear algebra in the quotient"

**Peeled.** The defect coset b + Tan(F) is a linear object, but sigma_2 union Tan is not a subspace, so membership of the coset is not a linear condition. The receipt field `reduced_in_secTan` is a one-sided check on the canonical representative only; it does not decide whether some other member of the coset lies inside sigma_2 union Tan. A coset-wide decision requires extracting a 2x2x2 Tucker core and applying `reach_iff_core_isotropic`, which this deliverable does not perform. Exact implication for Delta = 3: the proved characterization (`delta2_mod_p2_iff_secant_or_tangent`, `delta2_mod4_iff_secant_or_tangent`, `delta2_exact_iff`) is specifically about Delta = 2, i.e. exactly two rank-one terms. No Delta = 3 theorem is proved and no Delta = 3 computation is run in this deliverable, so any R -> R+3 claim would be unsupported by this work; the Delta = 2 results above are the exact boundary of what is certified.

## Sieve summary

| ID | False bedrock | Peeled by |
|----|---------------|-----------|
| T1 | Det mod 2 decides F_2 reachability | `cayley_mod2_not_criterion`, `census_f2_cayley_odd` (120) vs `census_f2_excluded` (12), `not_secTan_two_iff` |
| T2 | char 2 follows the odd-prime pattern | `isotropic_iff_cayley_square` + `not_dvd_two`, `isotropic_two_iff`, `tan_absorbs_diagonal` |
| T3 | flattening ranks <= 2 decide membership | `secTan_flat1/2/3` (necessary only), `reach_iff_core_isotropic`, 12 excluded 2x2x2 tensors, 7/7 scheme table |
| T4 | the lifting question is quotient-linear; Delta = 3 covered | coset vs non-subspace SecTan; characterization proved only for Delta = 2 |
