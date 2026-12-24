You are finishing the **SOP-8 `Foundation-0/aletheia-corpus` Sync** (resuming cleanly after a 600s timeout mid-compile).

TASKS:
1. Verify open WIP row count in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` is `<= 25` (confirming `Wave 2A`, `Wave 2B`, `Wave 2C`, and `E1-EigenSWA-Tangent` are present and completed rows are closed; finish any remaining queue edit if needed).
2. Check if any leftover corpus compiler process is running (`pgrep -fa compile_aletheia_corpus`); if none, run the official secret-scrubbed corpus compiler in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` to completion cleanly (do NOT rush — you have a 1500s timeout!).
3. Verify ALL `SOP-8` gates on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus`:
   - `SECRET_SCRUB_RECEIPT.json` reports `0` secrets.
   - `3x` verify-only parity (`-I -B`, `-I -O -B`, `-I -B -W error` on `--verify-only`) exits `0` on all 3 runs.
   - `sha256sum -c SHA256SUMS` exits `0` (`0` mismatches, `0` missing/unlisted drift).
4. Commit and push cleanly to the existing open sync PR branch (check `gh pr list --repo Foundation-0/aletheia-corpus --state open` and `git branch` first; NEVER force-push `main`; use `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`).
5. Write a concise receipt (<= 20 lines, ZERO em dashes) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_CORPUS_AND_QUEUE_CLEAN.md`
   recording exact WIP count, `SECRET_SCRUB_RECEIPT.json` secret count, `3x --verify-only` + `sha256sum -c` results, commit SHA, and PR URL.
