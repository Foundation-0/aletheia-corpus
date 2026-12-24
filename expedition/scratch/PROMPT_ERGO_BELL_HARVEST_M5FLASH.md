# Task: Audit, Verify & Harvest Amazon Ergo's Bell Periods Work (`vibe/mistral-5-0-flash`)

`hermes/amazon/ergo-1.0` just completed deep Phase 1 & Phase 2 research in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/`, producing:
- `verify_bell_periods.py` (10.4 KB)
- `BellPeriods.lean` (6.2 KB)
- 12 exploration scripts (`defect2.py`, `v2diff.py`, `v2dist.py`, `halfperiod.py`, `checkbell.py`, `direct_periods.py`, `order_explore.py`, etc.) + `probe.lean` + `refs/`
before hitting the 900s timeout just prior to writing `FINDINGS.md` and `REPORT.md`.

## Steps (Be 100% Honest About What Ergo Wrote vs What You Fixed!)
1. **Audit Ergo's `verify_bell_periods.py` AS-WRITTEN FIRST:** Run `python3 -I -B verify_bell_periods.py` first and record whether Ergo's unmodified script passed cleanly on first try! Check for bare `assert`s, exact `int` arithmetic, and completeness (Touchard + Hankel cyclic vector $\det(B_{i+j})=\prod k!$, $p=2$ exact tower $a(2^s)$, odd-$p$ Hensel/Wieferich lifting $a(p^s)$, `OEIS/54767.lean` `a 1..a 5` + composite LCM). Fix any minor issues ONLY after recording Ergo's untouched result, then run **3x R4 parity** (`-I -B`, `-I -O -B`, `-I -B -W error`, identical SHA-256, `0` `__pycache__`, `0` bare `assert`s).
2. **Audit & Kernel-Verify Ergo's `BellPeriods.lean` AS-WRITTEN FIRST:** Inspect `BellPeriods.lean` (and `refs/` to see which Lean/Mathlib project Ergo was testing against — e.g., look at `probe.lean` or `refs/`). Test compiling Ergo's unmodified `BellPeriods.lean` under:
   `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --pool lean --min-mem-gib 8 --timeout-seconds 300 -- <build cmd>`
   Record whether Ergo's unmodified `BellPeriods.lean` compiled with `0 sorry`, `0 warnings`, `0 custom axioms`, `0 native_decide`! If any tiny fix is needed to compile cleanly and pass `$HOME/.local/bin/leanchecker --fresh`, apply & record the exact diff! Check `#print axioms` on every main theorem.
3. **Also inspect `defect2.py`, `v2diff.py`, `halfperiod.py`, `digits2.py`, `refs/`** to make sure NONE of Ergo's novel mathematical findings (especially its 2-adic valuation law / half-period defect proof for $a(2^s)$!) are missed.
4. **Write Deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/`:**
   - `FINDINGS.md` (**STRICTLY `<=35` lines**):
     * **Amazon Ergo Benchmark Scorecard:** exact pass/fail of Ergo's untouched `verify_bell_periods.py` & `BellPeriods.lean`, proof quality, speed vs rigor verdict.
     * **Exact Theorems Proved:** verbatim formulas for $a(2^s)$ (incl. $a(2)=3, a(4)=12, a(8)=24, a(2^s)=3\cdot 2^s$ for $s\ge 2$ or exact law), odd-$p$ lifting $a(p^s)$, Hankel cyclic vector, `OEIS/54767.lean` `a 1..a 5`.
     * **Honest Law-4 Novelty (`N0`/`N1`):** what is classical (Hall 1934, Williams 1945, Levine–Dalton 1962, Lunnon–Pleasants–Stephens 1979, Montgomery–Nahm–Wagstaff 2010) vs newly Lean-formalized / tightened.
     * **Receipts:** 3x R4 parity SHA-256, `BellPeriods.lean` build + `leanchecker --fresh` + axioms receipt, SHA-256 of `REPORT.md`.
   - `REPORT.md`: complete mathematical proof writeup, SOP-27 Why-Peel bedrock for the $p=2$ $a(2)=3\to a(4)=12$ 4x jump, tables, honest Ergo benchmark breakdown, and staged `google-deepmind/formal-conjectures` `OEIS/54767.lean` PR note (DO NOT push or open any PR!).
