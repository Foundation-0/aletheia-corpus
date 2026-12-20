# LPI-170 Strike S6 Finalize (<= 120s): Verify Already-Compiled S6RationalTighter.olean & Write Reports

`S6RationalTighter.lean` is ALREADY COMPILED to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S6RationalTighter.olean` (1.4 MB) and `/tmp/lpi170_s6_env.sh` holds the exact Lean environment! DO NOT recompile unless needed.

## Strict 3-Step Finish (<= 120s)
1. Source `/tmp/lpi170_s6_env.sh`, add `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier` to `LEAN_PATH`, run:
   - `leanchecker -v S6RationalTighter`
   - `#print axioms` on every public theorem in `S6RationalTighter.lean`
   - Check zero forbidden tokens (`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`) in `S6RationalTighter.lean`.
   - Extract the Target 2 (`dotProduct_pow_ne_zero` × `power_sum_index`) audit findings already in `s6_vibe_finish.log` (or quick 10s signature grep on `PowerSum.lean` & `InternalEngineBeyondAbc.lean`).
2. Immediately write BOTH:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S6_BRAID_AND_T2_REPORT.md` (exact new slope beating `91/8` + asymptotic infimum over step `k`, verbatim theorem signatures from `S6RationalTighter.lean`, `leanchecker -v` & `#print axioms` output, Target 2 `dotProduct_pow_ne_zero` × `power_sum_index` hypothesis match/obstruction verdict, honest Law-4 `N0/N1/N2`).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S6_SUMMARY.md` (`<=25` lines).
3. Clean up `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S6RationalTighter.olean` and `/tmp/lpi170_s6*` AFTER `leanchecker -v` completes and reports are written. Do NOT touch git repos or push to GitHub.
