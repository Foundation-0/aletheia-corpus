# W14-B2 · Finish Ledger Hygiene & `Foundation-0/aletheia-corpus` Sync (`codex/gpt-6.1-terra`)

## Context
`W14-B` (`w14b_ledger_corpus_sync.log`) updated the disk-backed ledgers and started the `publish/aletheia-corpus` rebuild (~4 GB) before hitting the `600s` timeout. This resumed run has `1200s` timeout!

## Steps
1. Check what `W14-B` already updated in:
   - `cartography/PI_IDEAS_LEDGER.md`
   - `cartography/EXPERIMENTATION_QUEUE.md` (verify strict `<=25` open WIP cap!)
   - `cartography/UPSTREAM_PR_QUEUE.md`
   - `cartography/frontier_portals.md`
   - `verification/AUDIT_LOG.md`
   Also ensure the finalized `331/331` (`0` pending) `Moissanite-Labs/weft` audit verdict from `scratch/lpi206_ml_campaign/RECEIPT_W13C_WEFT_LXE.md` (`HOLD / CONDITIONAL ONLY`: `#275` synthetic MoE router-pinning upgrade, `#242` merged synthetic adaptive CG) is cleanly reflected in `PI_IDEAS_LEDGER.md` / `UPSTREAM_PR_QUEUE.md` / `AUDIT_LOG.md`!
2. Inspect `publish/aletheia-corpus/` git status (`git -C publish/aletheia-corpus status -s`), see if the prior rebuild left a partial build or temp dir, and run the canonical secret-scrubbed corpus compiler cleanly to completion (`3x -I --verify-only`, `sha256sum -c SHA256SUMS`, confirm `SECRET_SCRUB_RECEIPT.json` has `0` secrets and `0` conflicts).
   - Check how the corpus compiler is invoked cleanly (look at `scripts/` or `publish/aletheia-corpus/` README/history — e.g. incremental/fast flags if supported, or full rebuild with plenty of time in our 1200s window!).
3. If `publish/aletheia-corpus` passes `3x -I --verify-only`, `sha256sum -c SHA256SUMS`, and `0` secrets, commit with `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"` and push cleanly to `origin` (NO force-push!). If remote diverged or there is any conflict, report honestly and do not force-push.
4. Write `scratch/lpi206_ml_campaign/RECEIPT_W14B_LEDGER_CORPUS_SYNC.md` (`<=22` lines): exact updated ledger SHAs, WIP cap count (`<=25`), `audit-check` status on new entries, and `aletheia-corpus` verify/scrub/SHA256/commit/push receipt.
