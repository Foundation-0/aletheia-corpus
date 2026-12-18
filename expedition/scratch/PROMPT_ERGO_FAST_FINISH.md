# Task: Fast 3-Minute Finish — Amazon Ergo Bell Periods (`vibe/mistral-5-0-flash`)

Previous run `ergo_bell_harvest_m5flash.log` timed out at 600s (likely waiting on Lean/Mathlib build or `host_resource_guard`).
**CRITICAL:** DO NOT rebuild Mathlib from scratch! Look in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/refs/` or find an existing prebuilt Mathlib project (e.g. `~/Projects/math0` or `~/Projects/expedition/scratch/neon_erdos_hunt/lean_erdos600` or `[REDACTED_SECRET:unix_home_path]/Projects/formal-conjectures` — check `find ~/Projects -maxdepth 3 -name ".lake"`) so `lake env lean BellPeriods.lean` compiles in **<15 seconds**!

## Fast Steps
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/verify_bell_periods.py` (10.4 KB) and `BellPeriods.lean` (6.2 KB) and inspect the last 100 lines of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_harvest_m5flash.log` (to harvest any findings already computed!).
2. Run Ergo's unmodified `verify_bell_periods.py` (`python3 -I -B`, `-I -O -B`, `-I -B -W error` — 3x R4 parity, record untouched pass/fail + SHA-256 + check for bare asserts / `__pycache__`).
3. Compile Ergo's unmodified `BellPeriods.lean` using an EXISTING cached `.lake`/Mathlib workspace (via a temp copy inside that project or `LEAN_PATH` — leave the host project clean afterward!) under `host_resource_guard.py --pool lean --min-mem-gib 8 --timeout-seconds 180`. Record untouched pass/fail, exact `#print axioms`, and `leanchecker --fresh` if `.olean` builds cleanly! (If Mathlib version mismatches, apply the minimal compatibility fix ONLY AFTER recording Ergo's untouched result!)
4. Inspect `defect2.py`, `v2diff.py`, `v2dist.py`, `halfperiod.py`, `digits2.py`, `order_explore.py` to summarize Ergo's exact 2-adic valuation & odd-$p$ Hensel/Wieferich discoveries.
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/FINDINGS.md` (**STRICTLY `<=35` lines**) and `REPORT.md` with:
   - Honest **Amazon Ergo Benchmark Scorecard** (untouched Python pass/fail, untouched Lean pass/fail, math depth, speed vs rigor).
   - Verbatim proved theorems ($a(2^s)$, odd-$p$ lifting, Hankel cyclic vector $\det(B_{i+j})=\prod k!$, `OEIS/54767.lean` `a 1..a 5`).
   - Honest Law-4 novelty (`N0`/`N1` vs Hall 1934 / Williams 1945 / Levine–Dalton 1962 / Lunnon–Pleasants–Stephens 1979 / Montgomery–Nahm–Wagstaff 2010).
   - 3x R4 SHA-256 + Lean/axiom receipt + SHA-256 of `REPORT.md`. (DO NOT push or open any PRs!)
