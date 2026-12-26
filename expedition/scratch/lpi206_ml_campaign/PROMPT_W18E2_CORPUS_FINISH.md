# W18-E2 — Fast Finish `Foundation-0/aletheia-corpus` `SOP-8` Sync (From Already-Merged `34dfc5ab9`)

## Current State (Already Merged — Do NOT Redo Merge!)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` is ALREADY on branch `corpus-sync-123-dec08-harvest` with `origin/main` cleanly merged at `34dfc5ab9` (zero conflicts), and PR `#5` on `Foundation-0/aletheia-corpus` tracks `corpus-sync-123-dec08-harvest`.
Note that `W18-R3B` just completed `LPI-223` & `LPI-224` updates to `PI_IDEAS_LEDGER.md` / `PI_INBOX.jsonl` / `AUDIT_LOG.md`, and the headline paper was just published live on AlphaXiv (`https://www.alphaxiv.org/abs/2612.value-brake-bit-allocation-qwen25`).

## Exact Fast Execution Plan (Finish Well Within 20 Minutes!)
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus`:
   - Check `git status -sb` and locate the repo's secret-scrubbed corpus compiler script (e.g., inside `publish/aletheia-corpus/` or `expedition/scripts/` — check git log of `9d52a6d41` and `827e6cc17` to see the exact command used!).
   - Clean up any stray untracked temp files (`expedition/scratch/lpi206_ml_campaign/.w18a5_make_report.py`, `.w18r1_tmp/` — do NOT commit `.w18r1_tmp/` or temporary logs if the compiler excludes them!).
2. Run the repo's secret-scrubbed corpus compiler cleanly to sync the latest ledgers (`PI_IDEAS_LEDGER.md`, `PI_INBOX.jsonl`, `EXPERIMENTATION_QUEUE.md`, `frontier_portals.md`, `AUDIT_LOG.md`) and latest Wave 15–18 artifacts (NO weights, NO `/home/<user>` leaks, NO secrets).
3. Run the mandatory `SOP-8` verification gates:
   - `3× -I --verify-only` (confirm all 3 exit `0`)
   - `sha256sum -c SHA256SUMS` (confirm `0` failures; run once cleanly, don't waste time re-hashing unnecessarily)
   - Verify `SECRET_SCRUB_RECEIPT.json` reports `0` secrets!
4. Commit cleanly (**NO force-push**!) with:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
5. Push `corpus-sync-123-dec08-harvest` to `origin` and update PR `#5` title/summary (`gh pr edit 5 -R Foundation-0/aletheia-corpus ...`) cleanly.
6. Check `w14b2-corpus-stage` (`find [REDACTED_SECRET:unix_home_path]/Projects -maxdepth 4 -name "*w14b2*" 2>/dev/null`) — report its exact path, size, and whether ALL its unique commits/content are now safely captured in `corpus-sync-123-dec08-harvest` (do NOT delete it yet!).

## Output Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18E_CORPUS_SYNC.md` in strictly **`<= 18 lines`**: PR `#5` URL, branch, commit SHA, `3× -I --verify-only` PASS, `sha256sum -c SHA256SUMS` PASS, `SECRET_SCRUB_RECEIPT.json` `0` secrets, and exact path/size/safe-to-delete verdict for `w14b2-corpus-stage`.
