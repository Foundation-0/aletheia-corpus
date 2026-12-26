# Prove `HasseWeilGlobalParityDraft.lean` Strictly on the 1,378-Module `math0#291` Core

## Goal (Zero `Energy.Analytic` / Zero `HasOrder` — 100% Compatible with `math0#291`/`#294`/`#295` CI!)
Our verified `.bsd-parity/CheckGlobalParity.lean` already proved all 13 Global Parity theorems, but imported `Energy.Analytic` and `HasOrder` (outside the 1,378-module `math0#291` subset).
Adapt it cleanly into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/HasseWeilGlobalParityDraft.lean` (scratch build dir `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/.hw-global-parity/`) importing **ONLY** our 1,378-module core (`HasseWeilFE`, `HasseWeilParityDraft`, `HasseWeilZerosDraft`, `HasseWeilRealAxisDraft` + Mathlib)!

## Clean Universal `WeakBSD` Interface (Matches BOTH `FormalConjectures.Millennium.BSD` & `bsd-further`'s `OAI.NumberTheory.BSD.Rat.weakBSD`!)
Define cleanly in `namespace Math0.HasseWeilGlobalParity`:
```lean
def WeakBSDEndpoint (E : WeierstrassCurve ℚ) : Prop :=
  ∃ F : ℂ → ℂ, Meromorphic F ∧ (∀ s : ℂ, 3 / 2 < s.re → F s = E.LSeries s) ∧
    meromorphicOrderAt F 1 = Module.finrank ℤ E.toAffine.Point
```
*(Check exact Mathlib `Meromorphic` / `MeromorphicOn Set.univ` predicate matching `HasseWeil.HasMeromorphicContinuation` in `FormalConjectures` and `OAI.NumberTheory.BSD.WeakBSD` — match `MeromorphicOn F Set.univ` or `∀ z, MeromorphicAt F z` cleanly!)*

Using ONLY `(E : WeierstrassCurve ℚ) [E.IsElliptic] (hbsd : WeakBSDEndpoint E)` (ZERO extra Mordell–Weil hypothesis for theorems 1–12!), prove ALL 13 theorems with ZERO `sorry`/`admit`/`axiom`/`native_decide`:
1. `meromorphicOrderAt_L_one : meromorphicOrderAt (L E) 1 = Module.finrank ℤ E.toAffine.Point`
2. `analyticOrderAt_L_one : analyticOrderAt (L E) 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞)`
3. `rank_eq_analyticOrderNatAt_L_one : Module.finrank ℤ E.toAffine.Point = analyticOrderNatAt (L E) 1`
4. `global_parity_conjecture : (-1 : ℂ) ^ Module.finrank ℤ E.toAffine.Point = sign E`
5. `even_rank_iff_sign_eq_one : Even (Module.finrank ℤ E.toAffine.Point) ↔ sign E = 1`
6. `odd_rank_iff_sign_eq_neg_one : Odd (Module.finrank ℤ E.toAffine.Point) ↔ sign E = -1`
7. `rank_pos_of_sign_eq_neg_one : sign E = -1 → 1 ≤ Module.finrank ℤ E.toAffine.Point`
8. `central_nonvanishing_iff_rank_zero : L E 1 ≠ 0 ↔ Module.finrank ℤ E.toAffine.Point = 0`
9. `infinite_points_of_sign_eq_neg_one : sign E = -1 → Infinite E.toAffine.Point` *(NOTE: `1 ≤ Module.finrank ℤ M → Infinite M` holds for ANY `ℤ`-module `M` without `[Module.Finite ℤ M]`!)*
10. `two_le_rank_of_central_zero_and_sign_one : L E 1 = 0 → sign E = 1 → 2 ≤ Module.finrank ℤ E.toAffine.Point`
11. `rank_one_of_simple_central_zero : L E 1 = 0 → deriv (L E) 1 ≠ 0 → Module.finrank ℤ E.toAffine.Point = 1 ∧ sign E = -1`
12. `deriv_L_zero_determines_rank_parity : (Even (Module.finrank ℤ E.toAffine.Point) ↔ 0 < (deriv (L E) 0).re) ∧ (Odd (Module.finrank ℤ E.toAffine.Point) ↔ (deriv (L E) 0).re < 0) ∧ ((deriv (L E) 0).re < 0 → Infinite E.toAffine.Point)`
13. `central_nonvanishing_iff_finite_points [Module.Finite ℤ E.toAffine.Point] : L E 1 ≠ 0 ↔ Finite E.toAffine.Point` *(and optionally a companion lemma `central_nonvanishing_iff_finite_points_of_rank_eq` taking `Module.rank ℤ E.toAffine.Point = (Module.finrank ℤ E.toAffine.Point : Cardinal)` if needed for cardinal-rank BSD!).*

## Strict Cache & Verification Discipline
- NEVER modify `pr291_repo/.lake/`, `.hw-zeros/`, `.hw-realaxis/`, or `bsd_further_1337/repo/.lake/`! Use read-only `LEAN_PATH` pointing at the warm `#291` + `.hw-zeros` + `.hw-realaxis` caches!
- Compile with Lean 4.34.1 `-DautoImplicit=false -DwarningAsError=true` (0 warnings, 0 sorries, 0 custom axioms).
- Run `$HOME/.local/bin/leanchecker -v HasseWeilGlobalParityDraft` (RC=0).
- Verify `#print axioms` on ALL 13 theorems reports ONLY `[propext, Classical.choice, Quot.sound]`.
- Run import audit confirming ONLY the exact same **1,378 OAI modules** of `HasseWeilFE`/`HasseWeilZeros`/`HasseWeilRealAxis` (ZERO outside `HasseWeilRat`!).

Write a crisp `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_HW_GLOBAL_PARITY_1378.md`.
