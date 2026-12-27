# Task: Bounded Independent Cross-Family Audit of Loxo-Rel vs RoPE Deliverable

Perform an independent, adversarial, bounded verification of:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi392_loxo_rel_vs_rope/deliverable/`

Write your verdict report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi392_loxo_rel_vs_rope/AUDIT_FLASH_VERDICT.md`

## Hard Safety & Timing Rules (CRITICAL)
- **NEVER** run `pkill` or `killall` (sibling workers share this host).
- **NEVER** run `leanchecker --help` (it loads Mathlib and consumes >14 GiB RAM).
- **NEVER** edit any file inside `deliverable/`. Do ALL builds/runs in `/tmp/audit_lpi392` and delete `/tmp/audit_lpi392` when done.
- Cap EVERY shell command with `timeout 45` (`timeout 60` max for `lake build` and `leanchecker --fresh`).
- Zero model/vendor/CLI names anywhere in `AUDIT_FLASH_VERDICT.md`.

## Mandatory Audit Checks
1. **Checksums (`SHA256SUMS`):** Run `sha256sum -c SHA256SUMS` inside `deliverable/` before and after the audit (all 13 files must pass OK).
2. **Static Hygiene:**
   - Bare `assert` scan across `*.py` (`rg -n '^\s*assert\b'`).
   - Forbidden string scan across all files: `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, em-dashes (U+2014), AI model/vendor/CLI names, or internal sibling scratch paths.
3. **3-Mode Python Parity & Data Integrity:**
   - Copy `deliverable/` to `/tmp/audit_lpi392`.
   - Run `verify_exact_oracle.py` in all 3 modes with `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1` (use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` if needed):
     - `timeout 45 python3 -I -B verify_exact_oracle.py`
     - `timeout 45 python3 -I -O -B verify_exact_oracle.py`
     - `timeout 45 python3 -I -B -W error verify_exact_oracle.py`
   - Confirm exit 0, empty stderr, byte-identical stdout across all 3 modes.
4. **Lean 4 Formal Verification (in `/tmp/audit_lpi392/lean`):**
   - Scan `*.lean` for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`.
   - Count named `theorem` declarations in `LoxoRelVsRope.lean`.
   - Run `timeout 60 lake build` (check `lakefile.lean` first; note if `Init`-only it builds in seconds!).
   - Run `timeout 60 lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh` (with module target if needed; exit 0).
   - **MANDATORY:** Because `leanchecker --fresh` does NOT fail on `sorry`/`axiom`, independently verify `#print axioms` on EVERY named theorem (run `CheckAxioms.lean` or your own fresh `#print axioms` runner over all parsed theorem names from `LoxoRelVsRope.lean`) and confirm ZERO `sorryAx` and ZERO custom axioms!
5. **Independent Zero-Shared-Code Mathematical & Statistical Spot-Audit (write a tiny temp Python script in `/tmp/audit_lpi392_spot.py`, delete after):**
   - Independently verify from `results.json`: (a) 16 paired seeds, 512 examples/seed; (b) exact paired differences and two-sided sign-test p-values (`1/32768`, Holm across 252 tests = `252/32768 = 63/8192` for the 16/16 tasks; `697/32768` for 13/16 -> Holm `1`); (c) exact percentages (`99.78%` vs `12.32%`, `13.84%` vs `99.93%`, `76.07%` vs `9.33%`, `76.07%` vs `37.44%`).
   - Independently verify the algebraic identities: (a) Lorentz lift $\eta(g_m p, g_n q) = \eta(p, g_{n-m} q)$ with indefinite signature; (b) $a_+(\Delta)^2 + a_-(\Delta)^2 = 2$ for $a_\pm(\Delta) = \sqrt{2\sigma(\mp 2\gamma\Delta)}$; (c) Hankel matrix numerical/exact rank growth for unclipped $a_+(\Delta)$ at $\gamma \neq 0$ (e.g. $H_{n\times n}$ full rank for $n=1..6$, contradicting fixed low-rank linear state).
6. **External Prose Gate (`apros`):**
   - Run `timeout 45 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `LOXO_REL_VS_ROPE_REPORT.md`. Record exact pass/fail and warning counts.
7. **Cleanup & Verdict:**
   - Remove `/tmp/audit_lpi392` and `/tmp/audit_lpi392_spot.py`.
   - Re-verify `sha256sum -c SHA256SUMS` inside `deliverable/` (must still be 13/13 OK).
   - Write `AUDIT_FLASH_VERDICT.md` with clear top-line verdict (`PASS`, `PASS_WITH_PRE_SHIP_FIX`, or `FAIL`), full check table, spot-audit summary, and itemized pre-ship fixes if any.
