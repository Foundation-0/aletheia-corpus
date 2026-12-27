# Task: Fast Bounded Cross-Family Audit of Loxo-Rel vs RoPE Deliverable (R2)

Perform an independent, adversarial, bounded verification of:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi392_loxo_rel_vs_rope/deliverable/`

Write your verdict report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi392_loxo_rel_vs_rope/AUDIT_FLASH_VERDICT.md`

## Hard Safety & Timing Rules (CRITICAL)
- **NEVER** run `pkill` or `killall` (sibling workers share this host).
- **NEVER** run `leanchecker --help` (loads full Mathlib and eats >14 GiB RAM).
- **NEVER** edit any file inside `deliverable/`.
- **NEVER** build Mathlib in `/tmp` (tmpfs fills up) or compile Mathlib from source! Use SSD temp dir `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi392` and run `lake exe cache get` FIRST (Mathlib v4.37.1 `.ltar` cache is already warm at `~/.cache/mathlib`!).
- Delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi392` cleanly before finishing.
- Zero model/vendor/CLI names anywhere in `AUDIT_FLASH_VERDICT.md`.

## Mandatory Audit Checks
1. **Checksums (`SHA256SUMS`):** Run `sha256sum -c SHA256SUMS` inside `deliverable/` before and after audit (13/13 OK).
2. **Static Hygiene:**
   - Bare `assert` scan across `*.py` (`rg -n '^\s*assert\b'`).
   - Forbidden string scan across all files: `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, em-dashes (U+2014 via Python `'\u2014'`), AI model/vendor/CLI names, or internal sibling scratch paths.
3. **3-Mode Python Parity (in SSD copy `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi392`):**
   - Copy `deliverable/` to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi392`.
   - Run `verify_exact_oracle.py` in all 3 modes with `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1` (use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` if needed):
     - `timeout 45 python3 -I -B verify_exact_oracle.py`
     - `timeout 45 python3 -I -O -B verify_exact_oracle.py`
     - `timeout 45 python3 -I -B -W error verify_exact_oracle.py`
   - Confirm exit 0, empty stderr, byte-identical stdout across all 3 modes.
4. **Fast Lean 4 Verification (in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi392/lean`):**
   - Scan `*.lean` for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`.
   - Count named `theorem` declarations in `LoxoRelVsRope.lean`.
   - Run `timeout 90 lake exe cache get` FIRST (unpacks pre-built Mathlib from `~/.cache/mathlib` — DO NOT compile Mathlib from source!).
   - Run `timeout 90 lake build` (should take ~16s!).
   - Run `timeout 90 lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh --verbose` (exit 0).
   - **MANDATORY:** Independently verify `#print axioms` on EVERY named theorem in `LoxoRelVsRope.lean` (compare the theorem names in `LoxoRelVsRope.lean` against `CheckAxioms.lean` AND run `timeout 60 lake env lean CheckAxioms.lean`) — confirm ZERO `sorryAx` and ZERO custom axioms!
5. **Independent Zero-Shared-Code Mathematical & Statistical Spot-Audit (small script inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi392/spot.py`):**
   - Independently verify from `results.json`: 16 paired seeds × 512 examples, exact percentages (`99.78%` vs `12.32%`, `13.84%` vs `99.93%`, `76.07%` vs `9.33%`, `76.07%` vs `37.44%`), exact paired differences (`+7165/8192`, `-7052/8192`, `+5468/8192`, `+3165/8192`), exact two-sided sign-test p-values (`1/32768`, `697/32768`), and Holm-adjusted p-values across 252 tests (`63/8192`, `1`).
   - Independently verify algebraically: (a) Lorentz lift $\eta(g_m p, g_n q) = \eta(p, g_{n-m} q)$ with indefinite signature; (b) $a_+(\Delta)^2 + a_-(\Delta)^2 = 2$ for $a_\pm(\Delta) = \sqrt{2\sigma(\mp 2\gamma\Delta)}$; (c) Hankel matrix full rank growth for unclipped $a_+(\Delta)$ at $\gamma \neq 0$ (e.g., $n=1..5$ nonzero determinants/singular values).
6. **External Prose Gate (`apros`):**
   - Run `timeout 45 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `LOXO_REL_VS_ROPE_REPORT.md`. Record exact pass/fail and warning counts.
7. **Cleanup & Verdict:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi392`.
   - Re-verify `sha256sum -c SHA256SUMS` inside `deliverable/` (must still be 13/13 OK).
   - Write `AUDIT_FLASH_VERDICT.md` with clear top-line verdict (`PASS`, `PASS_WITH_PRE_SHIP_FIX`, or `FAIL`), full check table, spot-audit summary, and itemized pre-ship fixes if any.
