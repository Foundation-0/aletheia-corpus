# LPI-170 Strike S6: S1×S4 Power-Sum Braid & T2 Basis-Swap Test on Rational abc (91/8)

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/SOP27_PEEL_SUMMARY.md`, `S1Rational.lean`, and `InternalEngineBeyondAbc.lean` (keep reads targeted!).

## Two Concrete Frontier Targets (<= 300s wall time, pinned Lean v4.36.0)
Use `LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"` and `LEAN_PATH` including `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/.lake/build/lib/lean` and its `.lake/packages/*/.lake/build/lib/lean` plus `$LEAN_SYSROOT/lib/lean`.

### Target 1 (S1 T2 Basis-Swap on `91/8 = 11.375`)
1. Inspect `S1Rational.lean` to see the exact dyadic rational splitting / ceiling arithmetic that produced `e = min(⌊23t/2⌋+82, ⌊91t/8⌋+84)` (slope `91/8 = 11.375`).
2. Run a tiny exact `fractions.Fraction` Python sweep (0 floats!) over all admissible dyadic/integer jet-depth & rational splitting choices permitted by the upstream lemmas in `abc-lean` (T2 basis swap!).
3. Either:
   - **BEAT `91/8`** with a strictly tighter compiled Lean 4 theorem (`S6RationalTighter.lean`, `leanchecker -v` PASS, `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`, `0` sorry), OR
   - **CERTIFY `TRUE_BEDROCK`** for `91/8` (or exact asymptotic infimum slope $s_*$) with an exact $\mathbb{Q}$ proof showing why no admissible splitting in this certificate drops below $s_*$.

### Target 2 (S1 × S4 Braid: `power_sum_index` × `dotProduct_pow_ne_zero`)
1. Inspect `dotProduct_pow_ne_zero` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/src/Lib/Recurrence/PowerSum.lean` (or `New/Corollaries/...`) and `power_sum_index` in `InternalEngineBeyondAbc.lean`.
2. Test whether `dotProduct_pow_ne_zero` can genuinely discharge or eliminate the `h(b)` denominator / no-vanishing-subsum requirement in `power_sum_index` (producing a compiled `S6PowerSumBraid.lean` theorem with `leanchecker -v` PASS), OR identify the exact hypothesis mismatch / obstruction (honest Law-4 accounting!).

## Deliverables
- Any compiled `.lean` file(s) (`S6RationalTighter.lean` and/or `S6PowerSumBraid.lean`), verified with `leanchecker -v` and `#print axioms`.
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S6_BRAID_AND_T2_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S6_SUMMARY.md` (`<=25` lines)
- Clean up `/tmp/lpi170_s6*` before exiting. Do NOT modify git repos or push to GitHub.
