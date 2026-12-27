# Blinded Independent Verification Audit

You are an independent, adversarial verifier auditing a sealed pure-mathematics and formal-verification deliverable. Do NOT modify any file inside the source deliverable directory.

## Source Deliverable (READ-ONLY)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v16_epidemic_error_threshold/deliverable/`

## Isolated Working Snapshot
Use SSD directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v16_epidemic_error_threshold/` (NEVER `/tmp`). Remove any stale copy first, copy the entire source deliverable into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v16_epidemic_error_threshold/pkg/`, set `TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v16_epidemic_error_threshold/tmp` (create it first), and run EVERY build, replay, and check strictly inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v16_epidemic_error_threshold/pkg/`.

## Environment Constraints
- Export on every command: `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 NUMEXPR_NUM_THREADS=4 TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v16_epidemic_error_threshold/tmp`
- NEVER run `pkill`, `killall`, or `leanchecker --help`.
- Use system `python3` if pure stdlib; if scientific packages are imported, use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`.

## Required 7-Point Verification Checklist
1. **Pre-Audit Checksums & Cleanliness:**
   - Inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v16_epidemic_error_threshold/pkg/`, verify `sha256sum -c SHA256SUMS` (every line `OK`, zero failures; claimed 28/28 OK).
   - Confirm zero `.lake/`, `__pycache__/`, `.pyc`, or `.html` files exist in source or snapshot prior to building.
2. **Static Hygiene & Leak Scan:**
   - AST-scan every `.py` file: confirm total `ast.Assert` count = `0`.
   - Scan all files in `pkg/`: confirm zero absolute home paths (`/home/`), zero usernames, zero em-dashes (U+2014 `—`), zero internal tracking codes (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`, `V1`..`V20` word-boundary), zero model/vendor/CLI names.
3. **3-Mode Python Parity & Certificate Replay:**
   - Run `verify_bio_threshold.py` (and `bio_threshold_cert_checker.py` as applicable) in all 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
   - Confirm all 3 modes exit `0`, produce 0 bytes stderr, produce identical stdout hashes across modes, and match `receipt.json`.
   - Verify exact counts match `FINDINGS.md` and `receipt.json` (claimed: 18 kinds, 51 genuine accepted, 109 tampered rejected with predicted faults, 36 malformed refused, 20,581 exhaustive checks, all 63 fault tags occurring).
4. **Formal Verification (`Init`-only Lean 4, Fresh Kernel, Independent Axiom Audit):**
   - Confirm every `.lean` file in `lean/` uses `Init`-only imports (zero Mathlib, zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`).
   - Run `bash lean/check.sh` once inside `pkg/` and verify exit code `0`, zero warnings, and fresh-kernel replay pass.
   - Write and run your OWN independent `#print axioms` audit script (do not rely solely on `check.sh`!): parse every `theorem` declaration across ALL `.lean` files in `lean/` (`BioThreshold.lean`, `BioThreshold/*.lean`, `BioThreshold/Suite/*.lean`), generate an independent `.lean` file printing `#print axioms` for every declared theorem, run `lake env lean` on it, verify exact theorem count (`claimed: 535`, 324 theory + 211 certificate suite), zero missing, zero `sorryAx`, zero custom axioms (only subset of `{propext, Classical.choice, Quot.sound}`).
5. **Independent Zero-Shared-Code Mathematical Spot-Audit:**
   - Write a standalone stdlib Python script importing NOTHING from `pkg/` that independently recomputes and checks EVERY headline mathematical claim and witness in `FINDINGS.md` and `EPIDEMIC_ERROR_THRESHOLD_REPORT.md`:
     - Spectral & Immunization: `R = 109/19` uniform threshold `> 90/109`; hub of size 1 + rest size 9 -> `91/100` targeted vs `> 900/109` uniform, dose floor `9/10`; nine leaves `8/9` vs uniform `20/3`.
     - Nonlinear SIS & SIR: `b = 1/2, g = 1/5` endemic equilibrium `3/5`; SIR `h = 1/2` peak `>= 33673/200000` at step 19 and end `<= 184789/1000000` (overshoot `> h I / (h + I)`); isolation timing peak 10 -> best 10, peak 19 -> best 18.
     - Eigen Error Catastrophe & Length Ceiling: 100 sites `A/a = 4` -> `(99/100)^100 > 1/4 > (49/50)^100`; 40 sites `A/a = 10` back-mutation drop `> 40000x` from `19/20` to `47/50`; `A/a = 10` exact integer max genome length `229` at `99/100` and `44` at `19/20`.
     - RAF & Hypercycle Compartmentalization: 5-reaction RAF pruning leaves ring of 3; well-mixed parasite ratio from 1 among 99 (`a=1, b=2`) >= `99199/19701` after 1000 rounds; variance threshold `(b-a)P^2(1-P)/(a(1-P)+bP) = 1/12` at `a=1, b=2, P=1/2` -> variance `4/25` lifts `1/2` to `91/159`, variance `1/100` drops `1/2` to `38/87`; `N` random founders threshold `(N-1)(b-a)P < a` -> `3` founders lifts `1/10` to `7/58`, `20` founders drops `1/2` to `61/139`.
     - Verify every Lean file:line anchor cited in `FINDINGS.md` actually matches the named theorem in the corresponding `.lean` file!
     - Confirm honest scope/boundaries (discrete steps, no data fit) and `N0`/`N1` attribution with zero `N2` claims.
6. **External Prose Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `FINDINGS.md`, `README.md`, and `EPIDEMIC_ERROR_THRESHOLD_REPORT.md`. Require `0 failures, 0 warnings`.
7. **Post-Audit Cleanup & Source Integrity:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v16_epidemic_error_threshold/` completely after saving your report.
   - Verify `sha256sum -c SHA256SUMS` inside the read-only source deliverable still passes `28/28 OK` untouched.

## Output Report
Write a concise, evidence-backed audit verdict (`<= 90 lines`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v16_epidemic_error_threshold/AUDIT_FLASH_VERDICT.md`

Start line 1 with `VERDICT: PASS` or `VERDICT: FAIL` (or `VERDICT: PASS_WITH_FIXES`), include a 7-row pass/fail summary table with exact counts/exit codes, list any defect with exact `file:line`, and finish with a 1-line ship recommendation.
