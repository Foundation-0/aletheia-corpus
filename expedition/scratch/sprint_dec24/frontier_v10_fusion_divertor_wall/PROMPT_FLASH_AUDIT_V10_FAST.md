You are performing a fast, bounded (< 360 seconds total; cap EVERY single shell command to <= 45 seconds!) independent cross-family audit of the Tokamak Fusion Divertor Stability Wall deliverable in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v10_fusion_divertor_wall/deliverable/`

Write your complete verdict to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v10_fusion_divertor_wall/AUDIT_FLASH_VERDICT.md`

### Bounded Independent Checklist (target total runtime ~120-240s!)
1. **Checksums:** Run `sha256sum -c SHA256SUMS` inside `deliverable/`. Report exact count passed/failed.
2. **Static Hygiene & Bare-Assert Scan:**
   - Grep all `.py` files in `deliverable/` for bare `assert` (`rg -n '^\s*assert\b'`).
   - Grep all files in `deliverable/` for forbidden strings (`/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, U+2014 em-dashes `—`, and model/vendor/CLI names).
3. **3-Mode Python Parity:** Run the deliverable's verification script(s) in all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, each capped under 45s) and verify byte-identical outputs, 72 steady states enclosed, 97 claims proved, 26/26 tampered controls rejected!
4. **Independent Lean 4 Audit (FAST & RIGOROUS):**
   - Inspect all `.lean` files in `deliverable/` for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`, or vacuous hypotheses. Count named `theorem`s.
   - Check if `lake build` + `$HOME/.local/bin/leanchecker --fresh` finishes cleanly inside a temp copy `/tmp/audit_v10_lean` with a strict `timeout 60` cap; ALSO run a quick `#print axioms` check on all named theorems (confirm ZERO `sorryAx` and ZERO custom axioms!), then delete `/tmp/audit_v10_lean` immediately so `deliverable/` stays pristine!
   - Spot-check the mathematical statements of the headline theorems (R=1->2 detachment window expansion, two-species convex-hull obstruction, seeding hysteresis `R in [1.24, 1.72]`, and Lipschultz et al. 2016 prior-art attribution).
5. **External Prose Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on every Markdown file in `deliverable/`. Report exact pass/fail and line numbers of any failures.
6. **Final Verdict:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v10_fusion_divertor_wall/AUDIT_FLASH_VERDICT.md` immediately with top-line verdict (`PASS`, `PASS_WITH_PRE_SHIP_FIX`, or `FAIL`), check table, mathematical spot-audit notes, and exact itemized pre-ship fixes (if any). Do NOT stall — write the verdict file cleanly well before the 600s deadline!
