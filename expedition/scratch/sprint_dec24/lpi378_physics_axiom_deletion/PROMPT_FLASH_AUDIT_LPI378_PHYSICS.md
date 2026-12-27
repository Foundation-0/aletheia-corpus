You are performing an independent cross-family mathematical, formal-verification, and engineering audit of the Physics Axiom-Deletion deliverable in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi378_physics_axiom_deletion/deliverable/`

Write your complete audit verdict to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi378_physics_axiom_deletion/AUDIT_FLASH_VERDICT.md`

### Required Independent Checks (keep every single shell command bounded under 90s!)
1. **Checksums:** Run `sha256sum -c SHA256SUMS` inside `deliverable/`. Report exact count passed/failed.
2. **Bare-assert & static hygiene scan:** Check `verify_axiom_deletion.py` and `run_all.py` for ANY bare `assert` statements (`rg -n '^\s*assert\b'`). Also grep all files in `deliverable/` for forbidden strings: `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, U+2014 em-dashes (`—`), and model/vendor/CLI names.
3. **3-Mode Python Parity:** Run `run_all.py` (or `verify_axiom_deletion.py`) in all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm byte-identical receipts, 17/17 exact models passing, and 31/31 tampered negative controls rejected for the exact pre-named reason! (Clean up any temp files created in `/tmp`.)
4. **Independent Lean 4 Audit (CRITICAL):**
   - Inspect `lean/AxiomDeletionPhysics.lean` and `lean/ExactRing.lean` for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or suspicious vacuous hypotheses!
   - Inspect `lean_replay.txt` AND run a fresh `lake build` + `$HOME/.local/bin/leanchecker --fresh` (or `deliverable/lean/check.sh` if present — verify it runs `--fresh` and checks axiom footprints!). Confirm exact theorem count and confirm axiom footprint is at most `{propext, Quot.sound}` (or standard axioms with ZERO `sorryAx` / custom axioms).
   - **Mathematical spot-audit of headline theorems** (line-by-line inspection of the actual Lean statement types, NOT just trusting `FINDINGS.md`):
     - Check Theorem at ~L393 / L422 (Delete force: `M H M H x = -w x` -> `x = 0` and `v x b = -M H v` -> `b = 0`) — check hypotheses for non-vacuity!
     - Check Theorem at ~L825 / L880 (Exact necessary & sufficient GENERIC reachability characterization: `F = J e + M s <-> F.e = 0 and (F.s > 0 or F = 0 or (F.s = 0 and e not along s))`) — verify it is a genuine bidirectional iff with symmetric PSD `M`, skew `J`, and degeneracy `M e = 0, J s = 0`!
     - Check L699/L720 (First/Second Law degeneracy characterization), L905/L1087 (friction/arrow), L1105/L1198 (external clock vs horizon metric), L1449 (discrete shell `2/(N^2+1) <= d <= 8/N^2`), L1518/L1547/L1562 (closed-orbit / in-plane drift), L1599/L1639 (lossless wave), L1670/L1704 (symmetry/locality).
5. **External Prose Gate (`apros`):** Run `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `AXIOM_DELETION_PHYSICS_REPORT.md`. Record exact pass/fail counts and any warnings or blockers.
6. **Final Verdict:** Start `AUDIT_FLASH_VERDICT.md` with an explicit top-line verdict (`PASS`, `PASS_WITH_PRE_SHIP_FIX`, or `FAIL`), a structured check table, exact line-referenced mathematical audit notes on the Lean statements, and an explicit itemized list of any pre-ship fixes required (or confirm "No pre-ship fixes required").
