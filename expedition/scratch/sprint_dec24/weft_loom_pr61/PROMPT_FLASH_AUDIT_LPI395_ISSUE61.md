Conduct a rigorous, independent, blinded verification audit of the graph-conditioned inference pilot deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_loom_pr61/deliverable`

Write your structured verdict report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_loom_pr61/AUDIT_FLASH_VERDICT.md`

## Non-Negotiable Audit Rules
- NEVER modify any file inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_loom_pr61/deliverable`.
- Run all builds, scripts, and checks inside an isolated SSD copy: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_issue61` (NEVER use `/tmp`).
- NEVER run `pkill` or `killall`. NEVER run `leanchecker --help` (it replays Mathlib and exhausts RAM).
- Cap threads: `export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4`.

## Mandatory Checks (All 7 Required)
1. **Pre-audit Checksums:** In `deliverable/`, verify `sha256sum -c SHA256SUMS` (`40/40 OK`). Copy `deliverable/` cleanly to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_issue61/pkg`.
2. **Static Hygiene Scan (across all 40 files in `pkg/`):**
   - Zero bare `assert` statements in any `*.py` file (verify via Python `ast` parse, not grep alone!).
   - Zero forbidden strings: `/home/`, personal usernames, internal IDs (`LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`), em-dashes (U+2014), or model/vendor/CLI names. (Inspect any substring hit carefully to distinguish genuine leaks from ordinary words.)
   - Confirm no stray `.lake/`, `__pycache__/`, `.pyc`, or archive/zip files inside `deliverable/`.
3. **3-Mode Python Parity & Oracle Integrity (inside `pkg/`):**
   - Run `verify_exact_oracle.py` in all 3 modes:
     - `python3 -I -B verify_exact_oracle.py`
     - `python3 -I -O -B verify_exact_oracle.py`
     - `python3 -I -B -W error verify_exact_oracle.py`
   - Confirm exit 0, empty stderr, and byte-identical stdout across all 3 modes.
   - Read `verify_exact_oracle.py`, `exact_checker.py`, and `analysis_plan.py` to confirm real recomputation/checking (no hardcoded pass outputs, no skipped assertions, exact independent stack evaluator check, honest handling of timing file).
4. **Lean 4 Formal Verification (inside `pkg/lean/`):**
   - Scan `GraphCapacityObstructions.lean` for forbidden constructs: `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`, and check imports (confirm core/`Init`-only vs Mathlib).
   - Run `lake build` (0 errors, 0 warnings) and `lake env leanchecker --fresh GraphCapacityObstructions` ONCE (exit 0).
   - Write and run your OWN independent `#print axioms` audit script checking EVERY single named `theorem` (and `lemma`, if any) in `GraphCapacityObstructions.lean`: count total declared theorems vs total checked, and confirm ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`, zero custom axioms!
5. **Independent Zero-Shared-Code Spot-Audit (write your own standalone script outside `pkg/`, importing NOTHING from `pkg/`):**
   - Parse `experiments/seed_*.jsonl` and `results.json` directly from scratch:
     - Confirm 8 paired seeds and 512 held-out expressions total, and recompute exact headline solve counts (`512/512` learned controller / fixed tape / retrieval, `241` left fold, `164` random reductions, `96/96` cache/recompile vs `73/96` rewiring retention).
     - Recompute the two-sided exact sign-test p-value (`1/128` for 8/8 signs) and verify Holm adjustment across the `870` comparisons (confirm all adjusted p-values equal `1` and check gate table H1-H7 matches `results.json` & `FINDINGS.md`).
     - Re-verify at least two exact algebraic witnesses (e.g., H5 rank-8 maps carrying 8 vs 4 directions at gain 1, H6 rectified 3-way third differences `1` vs `0`, and sensor erasure / neighboring-sensor recovery) from scratch in exact rational/integer arithmetic.
6. **External Prose Gate (`--dupes --strict`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py pkg/README.md pkg/FINDINGS.md pkg/DESIGN_NOTE.md pkg/GRAPH_CONDITIONED_INFERENCE_REPORT.md pkg/notes/index.md --dupes --strict` and record exact failures and warnings for every file.
7. **Cleanup & Post-Audit Checksums:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_issue61`.
   - Re-verify `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_loom_pr61/deliverable && sha256sum -c SHA256SUMS)` (`40/40 OK`).

## Output Format for `AUDIT_FLASH_VERDICT.md`
- Top-line verdict: `PASS`, `PASS_WITH_PRE_SHIP_FIX`, or `FAIL`.
- Complete 7-row check table with exact counts, exit codes, theorem counts, and axiom breakdown.
- Independent zero-shared-code spot-audit summary.
- Exact itemized pre-ship fixes (or "None") if any issue is found.
