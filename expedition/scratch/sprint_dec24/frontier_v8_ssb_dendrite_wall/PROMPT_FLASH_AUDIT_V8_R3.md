# Independent Cross-Family Adversarial Audit — V8-R3 Solid-State Battery Finite-Thickness & Reverse-Pulse Tightening

You are an independent cross-family mechanics, numerical, and formal-verification auditor.
Audit the sealed Round 3 deliverable directory:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v8_ssb_dendrite_wall/r3_deliverable/`

## Verification Checklist (Execute Directly — Zero Trust of Prior Claims)
1. **Integrity & Checksums:**
   - Run `sha256sum -c SHA256SUMS` inside `r3_deliverable/` and report exact pass/fail count.
   - Verify `../deliverable/` was NOT modified.
2. **Code Hygiene & 3-Mode Python Parity:**
   - Scan `ssb_r3_solver.py` and `verify_r3_certificates.py` for bare `assert` statements (must be 0; flag any bare assert as a `BLOCKER`).
   - Run `verify_r3_certificates.py` under all three interpreter modes:
     - `python3 -I -B`
     - `python3 -I -O -B`
     - `python3 -I -B -W error`
     confirming exit 0, byte-identical receipt, and 18/18 tampered negative controls rejected.
3. **Lean 4 Fresh Kernel Replay (`FiniteThicknessLimit.lean`):**
   - Inspect `FiniteThicknessLimit.lean` for `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, `implemented_by`, or vacuous theorems.
   - Replay with `lean` and `$HOME/.local/bin/leanchecker --fresh`, verifying all 14 theorems pass with standard axioms only and match `lean_replay.txt`.
4. **Independent Physical & Numerical Spot-Check (in `/tmp`, delete before exit):**
   - Independently check the finite-thickness magnification factor for a 20 µm crack at `h = 50, 100, 200 µm` (claimed `+88.3%`, `+21.9%`, `+6.0%`) against standard Tada-Paris-Irwin / Fett-Munz strip weight functions!
   - Spot-check the continuous-depth envelope guarantee (`<= 0.9 K_Ic` across all `[0, 20 µm]`) on a dense independent grid for at least 3 designs in `r3_certificates.json`.
   - Spot-check the reverse-pulse vs DC crossover boundary rule (claimed 24/24 field cases sign-matched) and verify Law-4 honesty on the stripping empirical factor (`0.660–0.684`, marked `PARTIAL`).
5. **External Hygiene & `apros` Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `R3_SSB_FINITE_THICKNESS_REPORT.md`.
   - Grep `r3_deliverable/` for `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `V8`, or em-dashes (`\u2014`).

## Output
Write your concise, evidence-backed verdict to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v8_ssb_dendrite_wall/AUDIT_FLASH_R3_VERDICT.md`
with top-line verdict (`PASS`, `PASS_WITH_MINOR_FIXES`, or `FAIL`), exact check table, and exact pre-ship fixes before shipping to `[REDACTED_SECRET:private_org_ref]`.
