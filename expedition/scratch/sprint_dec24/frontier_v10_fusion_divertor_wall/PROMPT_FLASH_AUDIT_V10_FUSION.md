# Independent Cross-Family Adversarial Audit — V10 Tokamak Fusion Divertor Detachment & MARFE Stability Wall

You are an independent cross-family physics, numerical, and formal-verification auditor.
Audit the sealed deliverable directory:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v10_fusion_divertor_wall/deliverable/`

## Verification Checklist (Execute Directly — Zero Trust of Prior Claims)
1. **Integrity & Checksums:**
   - Run `sha256sum -c SHA256SUMS` inside `deliverable/` and report exact pass/fail count.
2. **Code Hygiene & 3-Mode Python Parity:**
   - Scan `divertor_solver.py` and `verify_divertor_certs.py` for bare `assert` statements (must be 0; flag any bare assert as a `BLOCKER`).
   - Run `verify_divertor_certs.py` under all three interpreter modes:
     - `python3 -I -B`
     - `python3 -I -O -B`
     - `python3 -I -B -W error`
     confirming exit 0, byte-identical receipt/output, 72 steady states enclosed, 97 claims proved, and 26/26 tampered inputs rejected.
3. **Lean 4 Fresh Kernel Replay (`DivertorStability.lean`):**
   - Inspect `DivertorStability.lean` for `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, `implemented_by`, or vacuous theorems.
   - Run `bash replay_lean.sh` (or direct `lean` + `$HOME/.local/bin/leanchecker --fresh`), verify all 19 theorems pass with standard axioms only, and confirm output matches `lean_replay.txt`.
4. **Independent Physics & Math Spot-Check (in `/tmp`, delete before exit):**
   - Independently verify the reduced Lengyel window law $f_X / f_t = R^2 [1 + (L_d/L_m)(1 + 1/R)]^{4/7}$ and the power-step scaling $m^{10/7} = f_X / f_t$ (confirming `m = 2` fails at $R=1$ and fits at $R=2$, `m = 3` fails at $R=2$ and fits at $R=3$).
   - Spot-check the two-species convex-hull obstruction (does mixing $N + Ne$ or $N + Ar$ truly lie strictly between the parents in both window width and $Z_{\mathrm{eff}}$ cost for the 1D Lengyel integral?).
   - Check Law-4 honesty: confirm 1D model limitations vs 2D/3D SOLPS-ITER, credit to Lipschultz et al. (2016), and falsifiability statements are clean and honest.
5. **External Hygiene & `apros` Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `FUSION_DIVERTOR_STABILITY_REPORT.md`.
   - Grep the entire `deliverable/` folder for `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `V10`, or em-dashes (`\u2014`).

## Output
Write your concise, evidence-backed verdict to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v10_fusion_divertor_wall/AUDIT_FLASH_VERDICT.md`
with top-line verdict (`PASS`, `PASS_WITH_MINOR_FIXES`, or `FAIL`), exact check table, independent spot-check summary, and exact pre-ship fixes before shipping to `[REDACTED_SECRET:private_org_ref]`.
