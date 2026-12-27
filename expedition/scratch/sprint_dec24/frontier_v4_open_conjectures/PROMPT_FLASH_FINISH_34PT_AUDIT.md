# Finish Independent Cross-Family Adversarial Audit — 34-Point Kalmanovich-Nivasch Record

A prior cross-family audit run already built the audit harness in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v4_open_conjectures/audit/`
including `audit_line_even_34.py`, `run_audit.sh`, `lean_replay/`, `logs/`, `negctl_deliverable/`, and `primary/`, but hit its session-turn limit before sealing the final verdict report.

## Your Mission (DO NOT modify `../deliverable/`!)
1. Inspect `audit/run_audit.sh`, `audit/audit_line_even_34.py`, `audit/logs/`, and `audit/lean_replay/`.
2. Execute (or complete executing) the independent verification of `../deliverable/` — checking:
   - Exact integer general-position (no 3 collinear) and exact line-all-even property for all $\binom{34}{2} = 561$ pairs across the 34 points (independent zero-shared-code check).
   - Lean 4 fresh kernel replay (`LineEven34.lean`, checking 0 `sorry`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`, and exact axioms).
   - Exact `SHA256SUMS` verification of `../deliverable/`.
   - **R4 bare-assert & 3-mode parity audit** of `../deliverable/verify_conjecture_result.py` (explicitly count all bare `assert` statements and verify whether `-I -O -B` strips checks — flag any bare asserts clearly as a pre-ship `BLOCKER` to fix before opening the PR!).
   - Negative controls (perturbed points / collinear triples / odd-line witnesses must be rejected).
   - Prior-art / Law-4 honesty check (34 strictly improves the prior 36-point record on Kalmanovich-Nivasch Problem 5.1; verify exact citation and scope).
3. Write the complete, sealed audit verdict report to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v4_open_conjectures/audit/AUDIT_LINE_EVEN_34_VERDICT.md`
   with top-line verdict (`PASS`, `PASS_WITH_PRE_SHIP_FIX`, or `FAIL`), full numerical & Lean replay receipts, and exact pre-ship remediation list.
