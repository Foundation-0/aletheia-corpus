# LPI-170 Strike S6 Continuation: Finish `181/16` (or Better) Rational abc & S1×S4 Power-Sum Braid

Your prior run ALREADY discovered:
- With induction step `k=16`, `slope = 91/8 = 11.375` is exact optimal (`(2*90+2)/16`).
- Changing the induction step to `k=32` (or higher `k`) beats `91/8` -> **`181/16 = 11.3125`** (or even tighter exact rational slope — check your `/tmp/lpi170_s6_sweep.py` / `/tmp/lpi170_s6_steps.py` / `/tmp/lpi170_s6_verify.py`!).
- And you already drafted `/tmp/lpi170_s6_S1test.lean` (7.4 KB)!

## Strict Scope & Budget (<= 240s wall time)
1. Inspect `/tmp/lpi170_s6_S1test.lean` and `/tmp/lpi170_s6_{sweep,steps,verify,analysis}.py`.
2. Promote the strongest strictly tighter rational `abc` exponent (e.g. `181/16` or exact optimal `k` step you found!) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S6RationalTighter.lean`, compile with pinned Lean `v4.36.0`, run `leanchecker -v` exit 0, and verify `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]` (`0` sorry/admit/axiom/native_decide).
   - Also record the exact $\mathbb{Q}$ infimum limit of this induction family (`lim_{k→∞} slope(k)`)!
3. Finish Target 2 (`dotProduct_pow_ne_zero` × `power_sum_index` hypothesis audit / braid): either compile `S6PowerSumBraid.lean` (if compatible within budget) or record the exact verified hypothesis obstruction / match with verbatim Lean signatures.
4. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S6_BRAID_AND_T2_REPORT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S6_SUMMARY.md` (`<=25` lines)
5. Clean up `/tmp/lpi170_s6*` BEFORE exiting. Do NOT modify git repos or push to GitHub.
