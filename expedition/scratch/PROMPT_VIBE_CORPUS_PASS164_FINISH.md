Finish SOP-8 `aletheia-corpus` Pass #164 cleanly (the compiler pass already updated the working tree under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus`).

Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition`. Execute these exact steps:
1. Check `git -C publish/aletheia-corpus status -sb` and `git -C publish/aletheia-corpus diff --stat` to confirm there are NO unintended mass deletions (`D ` count == 0 or only legitimately retired files) and check the active branch name + open PRs (`gh pr list -R Foundation-0/aletheia-corpus --state open --limit 5`).
2. Run the compiler `--verify-only` in all three R4 `-I` parity modes (exact 3× -I verification):
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B tools/compile_aletheia_corpus.py --verify-only`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B tools/compile_aletheia_corpus.py --verify-only`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error tools/compile_aletheia_corpus.py --verify-only`
   (If `--verify-only` reports stale artifacts because ledgers/crystals updated after `task-54211`, re-run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B tools/compile_aletheia_corpus.py` once, then re-run all three `--verify-only` modes.)
3. Verify checksums & secret-scrub receipt inside `publish/aletheia-corpus`:
   - `(cd publish/aletheia-corpus && sha256sum -c SHA256SUMS | tail -n 5)` (must exit 0!)
   - Inspect `publish/aletheia-corpus/SECRET_SCRUB_RECEIPT.json` and confirm `0` secrets leaked and `0` private-repo leaks (`PRIV=0`).
4. Check clean mergeability against `origin/main` via `git -C publish/aletheia-corpus fetch origin` and `git -C publish/aletheia-corpus merge-tree --write-tree origin/main HEAD` (must exit 0).
5. Stage all changes in `publish/aletheia-corpus`, commit with `git -C publish/aletheia-corpus commit -s -m "sync(corpus): Pass #164 — LPI-93/94/95, tropical valuation & second-wall Lean proofs, V0 PRs"` (if on `main` and branch-protected, create/update a clean sync branch matching the open PR or `sync/pass-164`).
6. Push with a standalone `git -C publish/aletheia-corpus push ...` command. If pushing to a branch that does not yet have an open PR, open/update the PR on `Foundation-0/aletheia-corpus` cleanly (no internal host paths, no secrets).
7. Write a concise <=8-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vibe_corpus_pass164_receipt.txt` containing:
   - branch, commit SHA, push status / PR URL
   - 3× `-I` `--verify-only` exit codes
   - `sha256sum -c SHA256SUMS` result + `SECRET_SCRUB_RECEIPT.json` secret count
   - `merge-tree` exit code and modified file count.
