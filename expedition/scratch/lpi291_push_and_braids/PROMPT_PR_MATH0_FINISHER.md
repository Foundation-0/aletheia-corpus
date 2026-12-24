# Finisher for `Foundation-0/math0` PR (`feat/uniform-odd-girth-spectral-turan-union-closed`)

Your prior run ALREADY created the worktree `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi291_push_and_braids/math0-pr-studies` on branch `feat/uniform-odd-girth-spectral-turan-union-closed` (off `origin/main` `321577c`) and staged files across the 3 study directories under `studies/`:
1. `studies/odd-girth-uniform-bound-and-cut-redundancy/`
2. `studies/weighted-spectral-turan-rank3/`
3. `studies/union-closed-three-sets-classification/`

Finish cleanly within 240 seconds (do NOT rewrite files that are already complete!):
1. Inspect all 3 study folders in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi291_push_and_braids/math0-pr-studies/studies/` and complete any missing/unfinished `REPORT.md`, `README.md`, verifier script, or Lean file from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi290_why_peel_push/{c1_odd_girth,c2_spectral_turan_verge,c4_union_closed_verge,c5_blinded_audit}/`. Do NOT copy huge graph tables from `c2_spectral_turan_verge/work/`.
2. Run every Python verifier in all 3 studies from its own study directory under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` if needed) and verify bit-identical stdout and `rc=0`.
3. Compile all 5 Lean files (`WeightedSpectralTuranCounterexample.lean` and `UnionClosedTriples{Bounds,6A,6B,6C}.lean`) with `lean` (`rc=0`, `0 sorry`).
4. Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py` on every added `.md`, `.py`, `.lean`, `.c` file -> ALL must report `ok=True` (`dash=0`, `home=[]`, `id=[]`, `priv=[]`). Verify zero `__pycache__` and zero edits to `site/`.
5. Commit cleanly, push `feat/uniform-odd-girth-spectral-turan-union-closed` to `origin`, open a clean `apros`-audited PR on `Foundation-0/math0` via `gh pr create`, and remove the temporary worktree (`git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree remove --force [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi291_push_and_braids/math0-pr-studies` after confirming clean push!).
6. Write `<=20` line receipt `RECEIPT_PR_MATH0.md` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi291_push_and_braids/` with PR URL, commit SHA, R4 hashes for all 3 studies, Lean results, and hygiene check.
