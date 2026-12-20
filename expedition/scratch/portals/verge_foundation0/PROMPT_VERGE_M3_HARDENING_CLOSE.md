# Closer: Test, Commit, and Write Receipt for `Foundation-0/verge` M3 Hardening

**STRICT SCOPE:** Stay strictly inside `$PWD` (`scratch/pr_stage/pr_verge_m3_empty_and_tactic_tag/repo`). Do NOT push or run `gh`.

Your working tree ALREADY has edits in `verge/lean_motif_scanner.py`, `tests/test_motif_lake_exclusions.py`, and new file `tests/test_motif_empty_and_tactic_noise.py` on branch `feat/m3-empty-guard-and-tactic-noise-diag` (based on `73a9d24`).

Execute ONLY these steps:
1. Run the motif scanner & repo tests under all three R4 flags (`-I -B`, `-I -O -B`, `-I -B -W error`, checking how `.github/workflows/` runs tests in this repo — e.g., `python3 -I -B tests/test_motif_empty_and_tactic_noise.py`, `tests/test_motif_lake_exclusions.py`, and existing M3 motif scanner tests). Fix any failing test or `-W error` / bare `assert` issue cleanly.
2. Verify all required invariants:
   - Zero eligible theorems (`k_before == 0`) returns clean empty report (no `K_after must be positive` crash),
   - `k_before > 0` with `k_after <= 0` still fails closed,
   - `likely_kernel_tactic_noise` + exact rational `Fraction` `domain_head_ratio` work deterministically with zero floats and zero breaking changes to existing fields/scoring.
3. Verify hygiene: `git diff --check`, zero internal IDs (`LPI-`, `SOP-`, `EXP-`, `CS-`, `KG-`, `AUDIT-`, `Track S`), zero `/home/` paths, zero model/CLI names, zero `Co-Authored-By`, no `__pycache__/` untracked files.
4. Stage `verge/lean_motif_scanner.py`, `tests/test_motif_lake_exclusions.py`, `tests/test_motif_empty_and_tactic_noise.py` and commit cleanly with:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com" git commit -m "feat(m3): handle zero eligible theorems cleanly and tag kernel-tactic expansion motifs"`
5. Confirm `git status -sb` is clean and write a `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/verge_foundation0/RECEIPT_VERGE_M3_HARDENING.md` with commit SHA, base SHA (`73a9d24...`), modified/added files, exact 3× R4 test results, and hygiene status.
