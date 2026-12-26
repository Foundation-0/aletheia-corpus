# Strike 14 Lean summary: hodge_lumpability_coarse_graining
- **PR:** https://github.com/Foundation-0/quotient-lp-bounds/pull/26 (OPEN, MERGEABLE). Branch `feat/hodge-lumpability-coarse-graining-lean`.
- **Commit:** `76a5a12622eb688f7b3290b00c454b492cdc65de` (2 commits, 20 new files, no existing file changed). Lean 4.37.1, no Mathlib.
- **Counts:** 222 theorems, 128 definitions, 880 declarations (incl. generated) in 12 modules.
- **Build:** `lake build` RC=0, 0 warnings. `leanchecker --fresh DeepCoarseGraining` RC=0. Both repeated on a fresh clone of the commit, with `SHA256SUMS` OK.
- **Axioms:** only `propext`, `Classical.choice`, `Quot.sound`. 0 `sorry`, 0 `native_decide`.
- **Planted faults (temp copies), 7/7 rejected, honest control accepted:** `sorry`, `axiom`, `native_decide` (audit RC=1); wrong trace sign, `3/141`, `63/175`, `9/4` for `9/2` (build RC=1).

## Corrections to the Round 1 draft
1. **`T_det^2 = T_det` is FALSE in general.** Valid 6-state counterexample: 6 -> 2 (certain 2-cycle) -> 1 state. Proved instead: fixed iff every state is kept, and the stabilized `T*` is idempotent. `T^2 = T` does hold on the 18-state chain.
2. **One-pass forward-only `S_1` is not idempotent** (4-state counterexample). One-pass two-sided `S_1^{bi}` IS idempotent for every chain (proved), which is stronger than the draft's fixed-point claim.

## Sharpenings
- Defect identities hold for every square rational matrix and positive weight, not only stochastic `P`.
- Curl scaling: `tr E_2(g) = |A|^2 - g^2 |B|^2` for ALL chains; the `(1 - g^2)` matrix law also holds for `B = A`. Forward lumpable iff `B = -A`.
- Rollout bound needs no extra contraction hypothesis (all derived from invariance), plus a `rho`-mixing version.
- Chi-squared: `sum_i p_i l1_i^2 <= chi^2` (no factor 1/2 lost), zero iff forward lumpable. Tight cut: `e/2 <= chi^2 <= e`.
- `12/5` witness: proved not a mixture of two reversible chains (3-state triangle sum <= 2).

## Not proved / caveats
- KL side of the sandwich (needs logs), charpoly/spectral-gap identity, `K^2` merge ceiling, 64-state tower: not formalized.
- `S_1^{bi}` idempotence and Schur theorems are matrix-level; the executable list versions have no general bridge theorem.
- 12-state `+1/3` excess compares single-chunk entropies (chunks treated as independent), not entropy rates.
- Extra modules beyond the plan (`Basic`, `Contraction`, `TemporalStall`, `SpatialStall`, `AlternatingReach`, `BracketWitness`) let the heavy checks build in parallel.
- `publish/quotient-lp-bounds` does not exist; worktree was made from `repos/quotient-lp-bounds` (same origin) and removed. Commits use the sibling PRs' no-reply identity, with no vendor attribution trailer.
