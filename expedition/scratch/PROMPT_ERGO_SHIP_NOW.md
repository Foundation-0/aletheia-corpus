# Task: 2-Minute Guaranteed Ship — Amazon Ergo Bell Periods (`vibe/mistral-5-0-flash`)

**HARD RULE (Zero Timeout Guarantee):** Do **NOT** run `lake build` or download/compile Mathlib! Previous harvests spent 480–600s compiling Lean/Mathlib. Wrap any single `lean` invocation in `timeout 45s` — if it doesn't compile in 45s using an already-built `.lake`, STOP Lean immediately and report the exact status honestly!

## Exact 4-Step Plan (Finish in <2 minutes!)
1. **Extract already-computed findings first:** Run a tiny 10-line Python script on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_fast_finish.log` (254 KB) to see what Lean/Python tests ALREADY ran in that log!
2. **Audit & 3x R4 Verify Ergo's `verify_bell_periods.py` (10.4 KB):**
   - Run unmodified `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/verify_bell_periods.py` with `python3 -I -B`, `-I -O -B`, `-I -B -W error` (3x R4 parity!). Record untouched exit code, check count, SHA-256, bare-assert count, and `__pycache__` count.
3. **Audit Ergo's `BellPeriods.lean` (6.2 KB) + `defect2.py`/`v2diff.py`/`halfperiod.py`/`order_explore.py`/`refs/`:**
   - Read `BellPeriods.lean` completely (it's only ~180 lines!) to inspect every theorem, proof tactic, and check for `sorry`/`admit`/`axiom`/`native_decide`.
   - Try AT MOST ONE `timeout 45s` compile using an ALREADY-BUILT `.lake` workspace (check `refs/` or `~/Projects/expedition/scratch/neon_erdos_hunt/lean_erdos600` — leave that dir spotless afterward!). If `timeout 45s` exits 0, capture `#print axioms`; if it times out or has Mathlib version mismatch, record the exact error/version honestly and MOVE ON immediately!
4. **Write BOTH Deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/`:**
   - `FINDINGS.md` (**STRICTLY `<=35` lines**):
     * **Amazon Ergo Benchmark Scorecard:** untouched `verify_bell_periods.py` verdict, `BellPeriods.lean` code & compile verdict, mathematical depth, speed vs rigor rating.
     * **Exact Theorems Proved:** verbatim formulas for $a(2^s)$, odd-$p$ Hensel/Wieferich lifting $a(p^s)$, Hankel cyclic vector $\det(B_{i+j})=\prod k!$, `OEIS/54767.lean` `a 1..a 5`.
     * **Honest Law-4 Novelty (`N0`/`N1`)** citing Hall 1934 / Williams 1945 / Levine–Dalton 1962 / Lunnon–Pleasants–Stephens 1979 / Montgomery–Nahm–Wagstaff 2010.
     * **Receipts:** 3x R4 SHA-256 + `BellPeriods.lean` status + SHA-256 of `REPORT.md`.
   - `REPORT.md`: Complete proof writeup, SOP-27 Why-Peel bedrock for the $p=2$ $a(2)=3\to a(4)=12$ jump, tables, honest Ergo benchmark breakdown, and staged `OEIS/54767.lean` PR note (DO NOT push or open any PRs!).
