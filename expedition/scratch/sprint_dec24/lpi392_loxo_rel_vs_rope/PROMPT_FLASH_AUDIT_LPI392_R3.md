# Task: Final Fast Seal of Independent Cross-Family Audit of Loxo-Rel vs RoPE Deliverable (R3)

`[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi392/` ALREADY contains the clean copy of `deliverable/` AND the pre-built `lean/.lake/build/lib/lean/LoxoRelVsRope.olean`!
Complete the final checks ONCE (do NOT re-run `leanchecker` twice!), clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi392/`, and write your verdict immediately to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi392_loxo_rel_vs_rope/AUDIT_FLASH_VERDICT.md`

## Hard Safety & Timing Rules
- **NEVER** run `pkill` or `killall`.
- **NEVER** run `leanchecker --help`.
- **NEVER** edit any file inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi392_loxo_rel_vs_rope/deliverable/`.
- Zero model/vendor/CLI names in `AUDIT_FLASH_VERDICT.md`.

## Fast Verification Checklist (run each step ONCE, finish in < 3 minutes!)
1. **Checksums & Hygiene inside `deliverable/`:**
   - `sha256sum -c SHA256SUMS` (13/13 OK).
   - Confirm 0 bare `assert`s in `*.py`, 0 forbidden strings (`/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, em-dash U+2014).
2. **3-Mode Python Parity (in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi392`):**
   - Run `verify_exact_oracle.py` in `-I -B`, `-I -O -B`, `-I -B -W error` (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`, using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` if needed). Confirm exit 0, empty stderr, byte-identical stdout.
3. **Lean 4 Final Confirmation (in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi392/lean`):**
   - Confirm 0 forbidden Lean constructs (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`).
   - Run `timeout 60 lake build` (incremental check on existing `.olean` — should take <10s!).
   - Run `timeout 180 lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh LoxoRelVsRope` ONCE (exit 0).
   - Run `timeout 45 lake env lean CheckAxioms.lean` AND verify every `theorem` name in `LoxoRelVsRope.lean` is covered with ZERO `sorryAx` and ZERO custom axioms (only subset of `[propext, Classical.choice, Quot.sound]`).
4. **Independent Zero-Shared-Code Spot-Audit (one fast `<10s` Python script in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi392/spot.py`):**
   - Independently verify from `results.json`: 16 paired seeds × 512 examples, exact percentages (`99.78%` vs `12.32%`, `13.84%` vs `99.93%`, `76.07%` vs `9.33%`, `76.07%` vs `37.44%`), exact paired differences (`+7165/8192`, `-7052/8192`, `+5468/8192`, `+3165/8192`), exact two-sided sign-test p-values (`1/32768`, `697/32768`), and Holm-adjusted p-values across 252 tests (`63/8192`, `1`).
   - Independently verify algebraically: Lorentz lift $\eta(g_m p, g_n q) = \eta(p, g_{n-m} q)$, spinor conservation $a_+(\Delta)^2 + a_-(\Delta)^2 = 2$, and full Hankel rank growth for unclipped $a_+(\Delta)$ at $\gamma \neq 0$ ($n=1..5$).
5. **External Prose Gate (`apros`):**
   - Run `timeout 30 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, `LOXO_REL_VS_ROPE_REPORT.md` inside `deliverable/`.
6. **Cleanup & Write Verdict:**
   - `rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi392 /tmp/ca.out /tmp/aai.out`
   - Re-verify `sha256sum -c SHA256SUMS` inside `deliverable/` (13/13 OK).
   - Immediately write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi392_loxo_rel_vs_rope/AUDIT_FLASH_VERDICT.md` with clear top-line verdict (`PASS`, `PASS_WITH_PRE_SHIP_FIX`, or `FAIL`), check table, spot-audit summary, and itemized fixes if any.
