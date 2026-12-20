# LPI-170 Strike S1 Continuation: Verify & Report InternalEngineBeyondAbc.lean + S1Rational.lean

Your prior run ALREADY wrote:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/InternalEngineBeyondAbc.lean` (24 KB)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S1Rational.lean` (7.1 KB)
and reported discovering an additional logarithmic tail saving inside the short tangent theorem!

## Strict Scope & Budget (<= 300s wall time)
1. Inspect `InternalEngineBeyondAbc.lean` and `S1Rational.lean` (and any `/tmp` olean caches you created).
2. Finish any remaining edits/proofs cleanly (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`), compile with pinned Lean `v4.36.0` (`LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"`), run `leanchecker -v` on every produced module, and capture `#print axioms` for every public theorem (must be strictly subset of `[propext, Classical.choice, Quot.sound]`).
3. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S1_INTERNAL_ENGINE_REPORT.md` (full mathematical & Lean audit: exact tower-collapse / logarithmic short-tangent tail saving, $k$-term / rational / Vojta / Skolem lift, verbatim theorem signatures, `#print axioms`, `leanchecker -v` output, SOP-27 peel on what classical assumptions were dropped, honest `N0`/`N1`/`N2` scope).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S1_SUMMARY.md` (`<=25` lines: exact theorems, constants/savings, `leanchecker -v` & axiom verdict, recommended `Foundation-0/math0` PR target).
4. Clean up any `/tmp/lpi170_s1*` olean build directories BEFORE exiting. Do NOT push to GitHub or modify git repos.
