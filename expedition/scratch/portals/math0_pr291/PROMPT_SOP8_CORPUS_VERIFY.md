Run the `SOP-8` secret-scrubbed corpus compile & verification check in `$HOME/Projects/expedition/publish/aletheia-corpus`:

1. Inspect `tools/compile_aletheia_corpus.py --help` and check `git status` and `git branch` inside `$HOME/Projects/expedition/publish/aletheia-corpus`.
2. Run the corpus compiler cleanly (compiling latest ledgers/discoveries if needed, then verifying with all 3 Python isolation modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` with `--verify-only`).
3. Verify `sha256sum -c SHA256SUMS` (if present) and confirm `SECRET_SCRUB_RECEIPT.json` reports `0` secrets.
4. DO NOT push or run `gh pr create` (report whether any files changed vs `HEAD` so the coordinator can decide whether to push).
5. Write a concise receipt (`<=20` lines) to:
   `$HOME/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_SOP8_CORPUS_VERIFY.md`.
