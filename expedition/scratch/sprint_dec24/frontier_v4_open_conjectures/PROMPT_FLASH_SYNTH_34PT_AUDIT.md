# Synthesize Already-Completed 34-Point Kalmanovich-Nivasch Audit Logs into Verdict Report

**IMPORTANT — DO NOT re-run `leanchecker`, `lean`, or `run_audit.sh`!**
All heavy verification logs and Lean kernel replays have ALREADY completed and are saved in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v4_open_conjectures/audit/logs/`
and
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v4_open_conjectures/audit/lean_replay/`

## Fast Synthesis Checklist (Complete in < 120 seconds!)
1. Read the completed audit logs in `audit/logs/`:
   - `sha256sum_c.log`
   - `lean_compile.log`, `leanchecker.log`, `leanchecker_paranoid.log`
   - `verifier_1.log`, `verifier_2.log`, `verifier_3.log` (and `.err` files)
   - `r4_verify_1.log`, `r4_verify_2.log`, `r4_verify_3.log`, `r4_unguarded_*.log`, `run_all.log`
2. Run a quick fast static scan (takes < 5 seconds!) on `../deliverable/`:
   - Count ALL bare `assert` statements across every `.py` file in `../deliverable/` (list exact filenames & line numbers — flag any bare assert clearly as a `PRE_SHIP_BLOCKER` violating R4 `-I -O -B` parity!).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on the markdown files in `../deliverable/` (`README.md`, `FINDINGS.md`, `PROOF_AND_THEOREM.md`, `DIMENSION_LOWER_BOUND.md`, `LEAN4_BLUEPRINT.md`).
   - Grep `../deliverable/` for `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, or em-dashes (`\u2014`).
   - Run a 1-second independent check in Python (using pure `int`) verifying the 34 points in `../deliverable/` (`seeds.json` or `LineEven34.lean`) are in 3D general span (rank 3 affine), 34 distinct points, and every line through any 2 of the 34 points contains an EVEN number of points of the set!
3. Write the sealed audit verdict report to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v4_open_conjectures/audit/AUDIT_LINE_EVEN_34_VERDICT.md`
   including:
   - Top-line verdict (`PASS`, `PASS_WITH_PRE_SHIP_FIX`, or `FAIL`)
   - Exact evidence table from the completed `audit/logs/` + fast independent Python check
   - Exact list of pre-ship remediation items (especially exact bare-assert file:line counts and any `apros`/hygiene items) before shipping to `Foundation-0/math0` and preparing the upstream `google-deepmind/formal-conjectures` PR!
