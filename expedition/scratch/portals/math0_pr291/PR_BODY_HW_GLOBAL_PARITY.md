## Summary

Stacked on #295 (`feat/hasse-weil-zeros-critical-strip`), this PR adds `studies/bsd-further-transfers/hasse-weil/HasseWeilGlobalParity.lean` proving **14 new `leanchecker -v`-verified theorems** establishing the **Global Parity Conjecture** and Mordell–Weil rank-parity consequences directly from the analytic Hasse–Weil functional equation and the Weak BSD endpoint, strictly on the same **1,378-module core** (zero `Energy.Analytic` / `HasOrder` dependency).

### Key Theorems (`Math0.HasseWeilGlobalParity`)

**Theorems 1–12** assume only `[E.IsElliptic]` and `WeakBSDEndpoint E` (no `[Module.Finite ℤ E.toAffine.Point]` hypothesis required):
- `meromorphicOrderAt_L_one`, `analyticOrderAt_L_one`, `rank_eq_analyticOrderNatAt_L_one`: exact identification of the Mordell–Weil rank `Module.finrank ℤ E.toAffine.Point` with the analytic order of vanishing of `L(E, s)` at `s = 1`.
- **`global_parity_conjecture`**: `(-1 : ℂ) ^ Module.finrank ℤ E.toAffine.Point = sign E`.
- `even_rank_iff_sign_eq_one`, `odd_rank_iff_sign_eq_neg_one`, `rank_pos_of_sign_eq_neg_one`.
- `central_nonvanishing_iff_rank_zero`: `L(E, 1) ≠ 0 ↔ Module.finrank ℤ E.toAffine.Point = 0`.
- **`infinite_points_of_sign_eq_neg_one`**: `sign E = -1 → Infinite E.toAffine.Point` (root number `-1` forces infinitely many rational points without invoking Mordell–Weil finite generation).
- `two_le_rank_of_central_zero_and_sign_one`, `rank_one_of_simple_central_zero`: parity-forced rank lower/exact bounds (`L(E, 1) = 0 ∧ sign E = 1 → 2 ≤ rank`; simple central zero forces `rank = 1`).
- **`deriv_L_zero_determines_rank_parity`**: links the sign of the real derivative `L'(E, 0)` directly to the parity of `Module.finrank ℤ E.toAffine.Point` (and `L'(E, 0).re < 0 → Infinite E.toAffine.Point`).

**Theorems 13–14:**
- `central_nonvanishing_iff_finite_points` (adding `[Module.Finite ℤ E.toAffine.Point]`): `L(E, 1) ≠ 0 ↔ Finite E.toAffine.Point`.
- Cardinal-rank companion matching the `bsd-further` formulation.

### Verification
- `lake build` in `studies/bsd-further-transfers/hasse-weil`: **exit 0, 0 warnings** (`HasseWeilGlobalParity` + `CheckFE`).
- `lake env lean CheckFE.lean`: **66/66** theorem axiom checks strictly `{propext, Classical.choice, Quot.sound}` (zero `sorry`, `admit`, custom axioms, or `Lean.ofReduceBool`).
- `lake env leanchecker -v HasseWeilGlobalParity`: **exit 0**.
- Updated `.github/workflows/bsd-further-transfers-ci.yml`, `lakefile.toml`, `CheckFE.lean`, and `README.md`.
