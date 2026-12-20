# Final Commit & 3× R4 Motif Test Receipt for `Foundation-0/verge` M3 Hardening

**STRICT SCOPE:** Stay strictly inside `$PWD`. Do NOT push, do NOT run `gh`, and DO NOT re-run heavy M9/full-Lean benchmarks (already verified).

Execute ONLY these fast steps (<60s total):
1. Remove any leftover `.git/r4-tmp` directory if present.
2. Run ONLY the M3 motif scanner Python tests (`tests/test_motif_empty_and_tactic_noise.py`, `tests/test_motif_lake_exclusions.py`, and `tests/test_motif_scanner.py` if it exists) under all three R4 flags:
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B ...`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B ...`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error ...`
   (Use `PYTHONPATH=.` if needed for `-I` imports.) Record exact pass counts & exit codes.
3. Run hygiene scan on `verge/lean_motif_scanner.py`, `tests/test_motif_lake_exclusions.py`, and `tests/test_motif_empty_and_tactic_noise.py` (confirm 0 internal IDs `LPI-|SOP-|EXP-|CS-|KG-|AUDIT-|Track S`, 0 `/home/` paths, 0 model/CLI names, 0 `Co-Authored-By`, `git diff --check` exit 0, no `__pycache__`).
4. Stage `verge/lean_motif_scanner.py`, `tests/test_motif_lake_exclusions.py`, `tests/test_motif_empty_and_tactic_noise.py` and commit on branch `feat/m3-empty-guard-and-tactic-noise-diag`:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com" git commit -m "feat(m3): handle zero eligible theorems cleanly and tag kernel-tactic expansion motifs"`
5. Confirm `git status -sb` is clean and write a `<=20` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/verge_foundation0/RECEIPT_VERGE_M3_HARDENING.md` with commit SHA, base SHA (`73a9d24`), modified/added files, exact 3× R4 test results, and `RG_EXIT=1`.
