# Fast Sealed Independent Audit — Anti-Prior Sub-34 Uniqueness & Obstructions (Complete in < 300s!)

A prior audit run already verified 4,000 random trials of the central-symmetry proof steps (`OK: 4000 trials (case1=1373, case2=2627), all proof-step checks held`) before hitting the 900s deadline.
First clean up `/tmp/mech_test.py` if present, then execute a **fast, bounded, complete audit** of:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v4_open_conjectures/anti_prior_sub34/deliverable/`
(Keep every individual shell check under 45 seconds so the entire audit finishes well under 300 seconds!)

## Bounded Direct Checklist
1. `sha256sum -c SHA256SUMS` inside `deliverable/`.
2. Bare `assert` scan on `audit.py` and `verify.py` (must be 0).
3. 3-mode Python parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) on `verify.py` and `audit.py` (confirm `control34.txt` PASS and `near12.txt` fails exact 3 directions).
4. Fast `-O3` compile & run check (with `timeout 45` each, deleting `/tmp` binaries afterward): compile & run `verify.cpp` on `control34.txt` & `near12.txt`, and inspect `four.cpp`, `box.cpp`, `layers.cpp` for integer overflow / UB (run any that finish within `timeout 45`, e.g., `four.cpp` / `layers.cpp`, and record exact runtime + output vs `logs/`).
5. Mathematical review of the central-symmetry obstruction proof in `ANTI_PRIOR_SUB34_REPORT.md` (check center-in-set vs center-out-of-set, odd/even plane points, and any hidden edge cases).
6. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `FINDINGS.md`, `README.md`, and `ANTI_PRIOR_SUB34_REPORT.md`, and grep `deliverable/` for `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, or em-dashes (`\u2014`).

## Output
Write the complete verdict to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v4_open_conjectures/anti_prior_sub34/AUDIT_FLASH_VERDICT.md`
with top-line verdict (`PASS`, `PASS_WITH_MINOR_FIXES`, or `FAIL`), check table, mathematical critique of the central-symmetry proof, and exact pre-ship fixes if any.
