`tests/test_library_interning.py` ALREADY PASSES 100% (`"tests": 4, "verdict": "PASS"`) when `TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-tmp` is used (avoiding `/tmp` tmpfs disk quota).

Complete ONLY these final verification & commit steps inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_wt` (do NOT modify Verge source or tests unless a 3-mode parity diff appears):
1. Ensure `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-tmp` exists and run ALL three R4 parity modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-tmp LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1` on:
   - `tests/test_library_interning.py`
   - `tests/test_verge_independent.py`
   - `tests/test_di1_and_oracles.py`
   Verify exit `0` and byte-identical stdout across all three modes for each test, recording the 3 SHA-256 digests.
2. Append concise, factual `## Verification` bullets at the end of `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_pr_body.md` (strictly following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: ZERO em/en dashes, ZERO internal IDs, ZERO host paths, ZERO model/vendor names).
3. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_wt/README.md [REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_pr_body.md` -> MUST report `0 failure(s), 0 warning(s)`.
4. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge-verify.*` and `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-tmp`, confirm zero `__pycache__`, zero untracked junk, and zero em/en dashes or host paths in `git diff`.
5. Stage all intended files (`git add -A`) and make ONE clean local commit on `feat/hash-cons-dag-and-library-interning` with:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
   Do NOT run `git push` or `gh pr create`.
6. Write a compact `<=15`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/VERGE_ITEMS23_FINISH_RECEIPT.md` with commit SHA, 3-mode R4 SHA-256 digests, and `apros` gate result.
