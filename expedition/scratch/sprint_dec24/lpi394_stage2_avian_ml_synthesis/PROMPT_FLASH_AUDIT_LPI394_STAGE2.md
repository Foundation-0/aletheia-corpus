Conduct a rigorous, independent, blinded cross-family verification audit of the sequence-operators and decode-scheduling transfer study deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi394_stage2_avian_ml_synthesis/deliverable`

Write your structured verdict report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi394_stage2_avian_ml_synthesis/AUDIT_FLASH_VERDICT.md`

## Non-Negotiable Audit Rules
- NEVER modify any file inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi394_stage2_avian_ml_synthesis/deliverable`.
- Run all builds, Lean checks, and Python scripts inside an isolated SSD copy: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi394_stage2` (NEVER use `/tmp`).
- NEVER run `pkill` or `killall`. NEVER run `leanchecker --help` (it replays Mathlib and exhausts RAM).
- Cap threads: `export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4`.

## Mandatory Checks (All 7 Required)
1. **Pre-audit Checksums:** Verify `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi394_stage2_avian_ml_synthesis/deliverable && sha256sum -c SHA256SUMS)` (`15/15 OK`). Copy cleanly to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi394_stage2/pkg`.
2. **Static Hygiene Scan (across all 16 files in `pkg/`: 15 manifest + `SHA256SUMS`):**
   - Python `ast` parse of `run_benchmarks.py` and `verify_exact_oracle.py` confirming **0 bare `assert` statements**.
   - Scan all 16 files for forbidden strings: `/home/`, personal usernames, internal IDs (`LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`), em-dashes (U+2014), or model/vendor/CLI names. Inspect any hit carefully to separate genuine leaks from ordinary words.
   - Confirm no stray `.lake/`, `__pycache__/`, or `.pyc` files inside `deliverable/`.
3. **3-Mode Python Parity & Oracle Integrity (inside `pkg/`):**
   - Run `verify_exact_oracle.py` in all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`): confirm exit 0, empty stderr, byte-identical stdout across all 3 modes, AND byte-identical match to `oracle_replay.txt`.
   - Also run `bash check_replay.sh` inside `pkg/` (or confirm `run_benchmarks.py` reproduces in all 3 modes cleanly in an isolated subdir without clobbering `deliverable/`).
   - Inspect `verify_exact_oracle.py` and `run_benchmarks.py` to confirm real independent checks (no hardcoded pass outputs, real `13,276` checks, real raising checks).
4. **Lean 4 Formal Verification (inside `pkg/lean/`):**
   - Scan `SequenceTransfer.lean` for forbidden constructs: `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`. Confirm imports (`Init` only vs Mathlib) and count exact `theorem` (and `lemma`, if any) declarations (`37` expected).
   - Run `bash check.sh` (which runs `lake build`, `lake env leanchecker --fresh`, and axiom checks — run `leanchecker --fresh` ONCE!).
   - Write and run your OWN independent `#print axioms` audit script checking EVERY SINGLE declared theorem in `SequenceTransfer.lean`: confirm declared count == checked count (`37/37`) and ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`, zero custom axioms!
5. **Independent Zero-Shared-Code Spot-Audit (standalone script outside `pkg/`, importing NOTHING from `pkg/`):**
   - Parse `results.json` directly from scratch:
     - Recompute EVERY row of the headline table in `FINDINGS.md`:
       - Offset 5, 512 tokens, step `15/8`: Centred `929/1024` vs One-sided `820/1024`
       - Tracking, same setting: Centred `857/1024` vs Diagonal `968/1024`
       - Consensus depth 64: Calibrated `3638/4096` vs Mean `4096/4096`
       - Source depth 64: Calibrated `2927/4096` vs Dense `4096/4096`
       - Feedback agreement lag 8: Safe `2131/4096` vs Replay `4096/4096`
       - Joint retrieval length 256: Order 2 `1587/2048` vs Hybrid `2048/2048`
       - Latest binding length 256: Order 2 `1788/2048` vs Pure `2036/2048`
       - Seven stages total ticks: Two credits `49965` vs Barrier `55522`
     - Verify slot counts (`3,180` Order 2 vs `510` dense vs `14` exact table) and rotating-straggler savings (`480, 960, 1440` vs floors `464, 944, 1424`).
     - Independently recompute all `1,988` two-sided exact sign tests across the 16 paired seeds and Holm-Bonferroni correction, verifying zero rejections and confirming `16/16` signs -> raw `1/32768`, Holm `1988/32768 = 497/8192`.
     - Independently verify from scratch: (a) discrete centred directed sufficient condition `4 q^2 < b^2 p (4 - p)` implies Schur stability of the 2x2 centred complex update on concrete rational points; (b) critical delay `tau_c` at `K = 4/25, eta = 1/10, chi = 1` lies strictly in `(0.631488627830684, 0.631488627830685)`.
6. **External Prose Gate (`--dupes --strict`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py pkg/README.md pkg/FINDINGS.md pkg/AVIAN_ML_SYNTHESIS_REPORT.md --dupes --strict` and report exact failures and warnings per file.
7. **Cleanup & Post-Audit Checksums:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi394_stage2`.
   - Re-verify `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi394_stage2_avian_ml_synthesis/deliverable && sha256sum -c SHA256SUMS)` (`15/15 OK`).

## Output Format for `AUDIT_FLASH_VERDICT.md`
- Top-line verdict: `PASS`, `PASS_WITH_PRE_SHIP_FIX`, or `FAIL`.
- Complete 7-row check table with exact counts, exit codes, theorem counts, and axiom breakdown.
- Independent zero-shared-code spot-audit summary.
- Exact itemized pre-ship fixes (or "None").
