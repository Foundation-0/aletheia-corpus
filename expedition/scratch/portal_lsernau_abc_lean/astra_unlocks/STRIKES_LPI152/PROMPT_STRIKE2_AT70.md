# STRIKE 2 (LPI-152): Discharge `Few p` (p > 1800) to Make `at70` (or Sharpest 70/71/72) Unconditional in Lean 4

## Context & Existing Files
- Working repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/`
- Prior tightening work & pilots:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/FermatSharp.lean`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/build_sharp.py`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/DEEP_GENERATIVE_PEEL_LPI149/LPI151_ASTRA_SEAM_DEEPDIVE.md` (check `Rescued Tail` for `at70` & `window_gram`!)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/DEEP_GENERATIVE_PEEL_LPI149/S6_FIVE_PATH_CONVERGENCE_BRAID.md` (`84 -> 74 -> 72` derivation)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/src/New/Vojta/AuxiliaryPolynomial/Gibbs.lean` and related `Vojta/Abc/` files

## Objective
1. Inspect how `lsernau/abc-lean` proves its unconditional `abc` bound (`2^(2^89)`) and our earlier `84` sharpening, plus Astra's conditional `at70` theorem (`at70 (count : ∀ p [Fact p.Prime], 1800 < p → Few p) (x : ℚ) (h₀ : x≠0) (h₁ : x≠1) : absLogHeight₁ x ≤ 2·logRadical x + 2^(2^70)`).
2. Attempt to **discharge the strict Gibbs count `Few p` for every prime `p > 1800`** (using `S3`'s strict first-moment inequality eq. (4) / Legendre duality / exact tail bounds) so `at70` becomes **100% UNCONDITIONAL** in Lean 4 (ZERO `sorry`, ZERO extra hypotheses, `#print axioms` = `[propext, Classical.choice, Quot.sound]`).
3. If `70` hits an exact arithmetic obstruction on `Few p`, systematically test `71`, `72`, `73`, `74` and prove the **SHARPEST 100% UNCONDITIONAL** compiled Lean 4 bound possible (plus keep the conditional `at70` theorem cleanly separated if `70` stays conditional, with the exact minimal remaining lemma stated cleanly!).
4. Also derive the corresponding tightened unconditional **Fermat's Last Theorem** explicit exponent threshold (`N > 2^(2^K) + 6`) from your sharpest unconditional `abc` theorem.
5. Save everything in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/AbcSharp70.lean`.
6. **CRITICAL LEAN SERIALIZATION (`K-06`):** Always run Lean checks via:
   `flock /tmp/aletheia_lean_abc.lock lake env lean [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/AbcSharp70.lean`
   from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/`. NEVER run full `lake build`.
7. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/STRIKE2_SUMMARY.md` (STRICTLY <= 30 lines: sharpest unconditional constant compiled, exact `#print axioms`, FLT threshold, and exact gap if `70` remained conditional).
