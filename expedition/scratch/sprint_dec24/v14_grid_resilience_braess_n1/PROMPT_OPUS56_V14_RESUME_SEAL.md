# Resume & Seal Deliverable (`v14_grid_resilience_braess_n1/deliverable/`)

Your previous run completed almost the entire deliverable (all 12 Lean files with 233 theorems, `lean_replay.txt`, both Python checkers, `receipt.json`, `README.md`, `FINDINGS.md`, and `GRID_RESILIENCE_BRAESS_N1_REPORT.md`) before hitting the wall-clock timeout right while running the prose gate and sealing `SHA256SUMS`.

## Critical Rule
**PRESERVE all existing verified files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v14_grid_resilience_braess_n1/deliverable/` — do NOT rewrite Lean or Python code unless an actual verification check fails!**

## Exact Remaining Steps to Seal
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v14_grid_resilience_braess_n1/deliverable/` and confirm whether `lean/.lake` or `__pycache__` exist.
2. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `FINDINGS.md`, `README.md`, and `GRID_RESILIENCE_BRAESS_N1_REPORT.md`. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and edit ONLY what is needed until all 3 Markdown files pass with **0 failures, 0 warnings**, zero em-dashes (U+2014), zero `/home/` paths, zero internal IDs (`V1`..`V20`, `LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`), zero model/vendor/CLI names.
3. Verify zero bare `ast.Assert` in all `.py` files, confirm 3-mode Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`) exits 0 with 0 stderr and matches `receipt.json`, and verify `lean_replay.txt` matches the current Lean sources (if all `.lean` files are untouched and `lean_replay.txt` is newer than all `.lean` files, no rebuild is needed; otherwise run `bash lean/check.sh` once and save output to `lean_replay.txt`, NEVER running `leanchecker --help`).
4. Verify zero `.html`, `.lake/`, `__pycache__/`, or `.pyc` files remain inside `deliverable/` (delete `deliverable/lean/.lake` and any `__pycache__` before hashing!).
5. Generate `deliverable/SHA256SUMS` covering every file in `deliverable/` (excluding `SHA256SUMS` itself) and confirm `sha256sum -c SHA256SUMS` passes 100% OK with zero failures.
6. Confirm `deliverable/FINDINGS.md` exists and reflects exact verified counts, and report a crisp 6-line completion summary.
