# Task: Bounded Independent Cross-Family Audit of V6 UniversalCert Grand Unification Deliverable

Perform an independent, adversarial, bounded verification of:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v6_universal_cert_grand_unification/deliverable/`

Write your verdict report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v6_universal_cert_grand_unification/AUDIT_FLASH_VERDICT.md`

## Hard Safety & Timing Rules (CRITICAL)
- **NEVER** run `pkill` or `killall` (sibling workers share this host).
- **NEVER** run `leanchecker --help` (it loads full Mathlib and eats >14 GiB RAM).
- **NEVER** edit any file inside `deliverable/`. Do ALL builds/runs in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v6_universal` and delete it cleanly when done.
- Cap EVERY shell command with `timeout 60` (`timeout 120` max for `lean/check.sh` / `lake build` / `leanchecker --fresh`). Note: `UniversalCertUnification.lean` imports core/Init ONLY (zero Mathlib!), so fresh build + replay is fast!
- Zero model/vendor/CLI names anywhere in `AUDIT_FLASH_VERDICT.md`.

## Mandatory Audit Checks
1. **Checksums (`SHA256SUMS`):** Run `sha256sum -c SHA256SUMS` inside `deliverable/` before and after audit (12/12 OK).
2. **Static Hygiene:**
   - Bare `assert` scan across `*.py` (`rg -n '^\s*assert\b'`).
   - Forbidden string scan across all files: `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, em-dashes (U+2014 via Python `'\u2014'`), AI model/vendor/CLI names, or internal sibling scratch paths.
3. **3-Mode Python Parity & Certificate Audit (in SSD copy `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v6_universal`):**
   - Copy `deliverable/` to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v6_universal`.
   - Run `verify_universal_unification.py` in all 3 modes with `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`:
     - `timeout 60 python3 -I -B verify_universal_unification.py`
     - `timeout 60 python3 -I -O -B verify_universal_unification.py`
     - `timeout 60 python3 -I -B -W error verify_universal_unification.py`
   - Confirm exit 0, empty stderr, byte-identical stdout across all 3 modes, 25/25 genuine certificates accepted and 32/32 tampered certificates rejected with expected obstruction tags.
4. **Lean 4 Formal Verification (in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v6_universal/lean`):**
   - Scan `*.lean` for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`.
   - Count named `theorem` declarations in `UniversalCertUnification.lean` (verify 317).
   - Run `timeout 120 bash check.sh` (or `timeout 120 lake build` + `timeout 120 lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh`).
   - **MANDATORY:** Because `leanchecker --fresh` does NOT fail on `sorry`/`axiom`, independently verify `#print axioms` on EVERY named theorem in `UniversalCertUnification.lean` (confirming ZERO `sorryAx` and ZERO custom axioms — at most `[propext, Classical.choice, Quot.sound]`).
5. **Independent Zero-Shared-Code Mathematical Spot-Audit:**
   - Spot-check in `UniversalCertUnification.lean` and via a tiny temp Python check:
     (a) Shared-budget optimal common margin formula `(sum r_i/L_i - B) / sum 1/L_i` (verify KKT/algebraic optimality & uniqueness on a 3-domain exact rational instance);
     (b) Positive-circuit / strict-linear-barrier alternative (verify exact Farkas duality / separation witness);
     (c) Interval & affine abstract-interpretation soundness theorem (`ir_checker.py` + Lean theorem statement — verify no vacuous hypothesis or division-by-zero hole);
     (d) Exact boundary claims (`every_bound_fits` honesty check, and GENERIC reachability strict gap).
6. **External Prose Gate (`apros`):**
   - Run `timeout 45 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `UNIVERSAL_CERT_UNIFICATION_REPORT.md`. Record exact pass/fail and warning counts.
7. **Cleanup & Verdict:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v6_universal`.
   - Re-verify `sha256sum -c SHA256SUMS` inside `deliverable/` (must still be 12/12 OK).
   - Write `AUDIT_FLASH_VERDICT.md` with clear top-line verdict (`PASS`, `PASS_WITH_PRE_SHIP_FIX`, or `FAIL`), full check table, spot-audit summary, and itemized pre-ship fixes if any.
