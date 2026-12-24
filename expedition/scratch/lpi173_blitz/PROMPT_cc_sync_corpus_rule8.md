# Dedicated Rule-8 Sync — Foundation-0/aletheia-corpus

Complete a clean, secret-scrubbed Rule-8 compile and verification of `$HOME/Projects/expedition/publish/aletheia-corpus` reflecting all latest findings, PRs (`math0#201`–`#267`, `continuum#90`), `PI_IDEAS_LEDGER.md`, `AUDIT_LOG.md`, and `frontier_portals.md`.

## Steps
1. Inspect `$HOME/Projects/expedition/publish/aletheia-corpus` (`git status -s`, `git branch --show-current`, `git remote get-url origin`) and locate the corpus compiler script (check `$HOME/Projects/expedition/scripts/` or `publish/aletheia-corpus/scripts/` for `compile_aletheia_corpus.py` or similar).
2. Run the corpus compiler cleanly to regenerate the secret-scrubbed corpus, `CORPUS_MANIFEST.json`, `SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json`, and `README.md`.
3. Verify strictly:
   - `3x` runs with `PYTHONDONTWRITEBYTECODE=1 python3 -I -B <compiler> --verify-only` (all `rc=0`)
   - `cd "$HOME/Projects/expedition/publish/aletheia-corpus" && sha256sum -c SHA256SUMS` (`rc=0`, 0 failures)
   - `SECRET_SCRUB_RECEIPT.json` reports `0` secrets found and `0` host-path leaks (`[REDACTED_SECRET:unix_home_path]`).
   - Check `git status -s` shows 0 merge conflicts and 0 untracked stray files.
4. Commit locally in `$HOME/Projects/expedition/publish/aletheia-corpus` (DO NOT `git push`! The coordinator pushes standalone) with:
   - `GIT_AUTHOR_NAME="Ahraz Arifuddin"` `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"`
   - `GIT_COMMITTER_NAME="Ahraz Arifuddin"` `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
   - Clean commit message summarizing the synced wave (no `Co-Authored-By`, no internal model/CLI names).
5. Write a concise `<=12L` receipt to `$HOME/Projects/expedition/scratch/lpi173_blitz/cc_sync_corpus_rule8/RECEIPT.md` listing: branch, commit SHA, `3x --verify-only` status, `sha256sum -c` status, `SECRET_SCRUB_RECEIPT.json` secret count, and file count.
