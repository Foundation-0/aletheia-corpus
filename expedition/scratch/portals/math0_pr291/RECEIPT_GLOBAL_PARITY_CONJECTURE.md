# LPI-200 · Global parity receipt
- `bsd_further_1337/repo` HEAD: `70a78b2925d32469550818a2f29574467ac3d6a2`; status **not clean**: `?? lake-manifest.json`. The saved `status.before` and `commit.before` match the observed state; this does not prove the whole filesystem was untouched.
- Lean 4.34.1 `leanchecker -v CheckGlobalParity`, run read-only with the recorded `LEAN_PATH`, exited **0** for the module containing all 13 public theorems. The existing checker log alone records replay, not its exit status.
- [Audit](.bsd-parity/CheckGlobalParityAudit.log): all 13 report exactly `[propext, Classical.choice, Quot.sound]`; the three `Fact` assumptions below are explicit hypotheses, not axioms discharged by this audit.
- The conditional check imports `Energy.Analytic`, which the [prior import audit](PR291_MODULARITY_FE_REPORT.md) explicitly identifies outside the 1,378-module subset; it also imports `HasOrder` and its transitive dependencies. The check uses local `CheckBSDEndpoint` and `CheckHW*` wrappers and the BSD repo cache, so clean staging on #295 (`72f074a8`) is **not verified**.
- [Original draft](GlobalParityConjectureDraft.lean) instead imports `WeakBSD`, `Join.Part24`, and `LT.Coda` and removes the three input hypotheses. The conditional check does **not** verify that unconditional draft or establish it can be offered unconditionally to `1337isnot1337/bsd-further`.
- Exact checked propositions follow in `Math0.GlobalParity`; each has the shared binders shown (notation `L`, `sign` as exported by the checked module):
```lean
variable [hm : Fact OAI.NumberTheory.RankCircuits.XL.Modularity] [har : Fact OAI.NumberTheory.RankCircuits.Arithmetic] [hlo : Fact OAI.NumberTheory.BSD.RADCOM.LowerShort] (E : WeierstrassCurve ℚ) [E.IsElliptic]
meromorphicOrderAt_L_one : meromorphicOrderAt (L E) 1 = Module.finrank ℤ E.toAffine.Point
analyticOrderAt_L_one : analyticOrderAt (L E) 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞)
rank_eq_analyticOrderNatAt_L_one : Module.finrank ℤ E.toAffine.Point = analyticOrderNatAt (L E) 1
global_parity_conjecture : (-1 : ℂ) ^ Module.finrank ℤ E.toAffine.Point = sign E
even_rank_iff_sign_eq_one : Even (Module.finrank ℤ E.toAffine.Point) ↔ sign E = 1
odd_rank_iff_sign_eq_neg_one : Odd (Module.finrank ℤ E.toAffine.Point) ↔ sign E = -1
rank_pos_of_sign_eq_neg_one : sign E = -1 → 1 ≤ Module.finrank ℤ E.toAffine.Point
central_nonvanishing_iff_rank_zero : L E 1 ≠ 0 ↔ Module.finrank ℤ E.toAffine.Point = 0
central_nonvanishing_iff_finite_points : L E 1 ≠ 0 ↔ Finite E.toAffine.Point
infinite_points_of_sign_eq_neg_one : sign E = -1 → Infinite E.toAffine.Point
two_le_rank_of_central_zero_and_sign_one : L E 1 = 0 → sign E = 1 → 2 ≤ Module.finrank ℤ E.toAffine.Point
rank_one_of_simple_central_zero : L E 1 = 0 → deriv (L E) 1 ≠ 0 → Module.finrank ℤ E.toAffine.Point = 1 ∧ sign E = -1
deriv_L_zero_determines_rank_parity : (Even (Module.finrank ℤ E.toAffine.Point) ↔ 0 < (deriv (L E) 0).re) ∧ (Odd (Module.finrank ℤ E.toAffine.Point) ↔ (deriv (L E) 0).re < 0) ∧ ((deriv (L E) 0).re < 0 → Infinite E.toAffine.Point)
```
