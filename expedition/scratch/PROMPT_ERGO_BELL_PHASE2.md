# Phase 2 (FINALIZE & SHIP): Bell Number Periods mod $p^s$ (`amazon/ergo-1.0`)

You already completed deep Phase-1 exploration in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/` (creating `probe.lean`, `explore.py`, `explore2.py`, `direct_periods.py`, `order_explore.py`, `defect2.py`, `digits2.py`, `v2diff.py`, `v2dist.py`, `halfperiod.py`, `checkbell.py`, `refs/`).

**CRITICAL TIME DISCIPLINE:** You have a 12-minute budget. Do NOT keep running open-ended exploration scripts. Immediately inspect your existing scripts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/`, harvest every exact theorem/formula/valuation law you discovered, and SHIP all four deliverables below cleanly!

## Deliverables (All in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/`)
1. **`verify_bell_periods.py`:** Self-contained, clean exact-`int` verification script (ZERO bare `assert`s — use explicit `if not cond: raise RuntimeError(...)`; ZERO `__pycache__`) that proves & verifies:
   - Exact Touchard congruence + Hankel determinant $\det(B_{i+j})_{0\le i,j<p} = \prod_{k=0}^{p-1} k! \not\equiv 0 \pmod p$ cyclic-vector reduction (showing the minimal polynomial of $B_n \bmod p$ is ALWAYS degree $p$: $x^p - x - 1 \pmod p$, never smaller!).
   - Exact $p=2$ tower law for $a(2^s)$ (e.g. $a(2)=3, a(4)=12, a(8)=24, \dots$ and your exact 2-adic valuation law / half-period defect theorem from `defect2.py`/`v2diff.py`/`halfperiod.py`!).
   - Exact odd-$p$ Hensel / prime-power lifting law $a(p^s)$ (exact values for $p=3, 5, 7, 11$ and prime powers $p^2, p^3, \dots$, plus exact algebraic characterization of when $a(p^2) = p \cdot a(p)$ vs Wieferich-like exceptions!).
   - Exact computation & verification of `a 1, a 2, a 3, a 4, a 5` (and small composite $m$ via LCM!) matching `google-deepmind/formal-conjectures` `FormalConjectures/OEIS/54767.lean`.
   - Run 3x R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm identical SHA-256 and RC=0.
2. **`BellPeriods.lean`:** Clean, sorry-free, axiom-free Lean 4 proof (check `probe.lean` / local Lean workspace in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/` or standalone `lean` binary — keep zero `sorry`, zero custom `axiom`, zero `native_decide`) formalizing your sharpest proved results (at minimum: exact period values `a 1`, `a 2`, `a 3`, `a 4`, `a 5` and the Touchard recurrence / cyclic-vector or 2-adic / prime-power lifting theorem!). Verify compilation (`lake build` or `lean`) + `leanchecker --fresh` if `.olean` is built (remember: serialize builds, 1 slot).
3. **`FINDINGS.md` (STRICTLY `<=35` lines):**
   - Exact statements of every theorem proved (verbatim formulas for $a(2^s)$, odd-$p$ lifting, Hankel cyclic vector, `OEIS/54767.lean` gaps filled).
   - Honest Law-4 classification (`N0`/`N1`/`N2`, citing prior art: Hall 1934, Williams 1945, Levine–Dalton 1962, Lunnon–Pleasants–Stephens 1979, Montgomery–Nahm–Wagstaff 2010 — state clearly what is classical vs what is new/tighter/newly Lean-formalized!).
   - Exact 3x R4 parity SHA-256 + Lean verification status + SHA-256 of `REPORT.md`.
4. **`REPORT.md`:** Complete mathematical proof writeup (including SOP-27 Why-Peel bedrock for why $p=2$ has the $a(2)=3 \to a(4)=12$ 4x jump while $a(2^s)$ doubles for $s\ge 3$, exact tables, Lean formalization summary, and staged PR note for `google-deepmind/formal-conjectures` `OEIS/54767.lean` — DO NOT push or open any PR!).
