# W18-E — Clean SOP-8 Reconciliation & Wave 15–18 Sync of Foundation-0/aletheia-corpus (Zero Force-Push)

## Objective
Reconcile `Foundation-0/aletheia-corpus` cleanly with `origin/main` (**NO force-push**) and sync our latest Waves 15–18 ledgers (`PI_IDEAS_LEDGER.md`, `EXPERIMENTATION_QUEUE.md`, `frontier_portals.md`, `AUDIT_LOG.md`) via the secret-scrubbed corpus compiler per `SOP-8`.

## Exact Rules
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` (`git status`, `git branch -vv`, `git log --oneline -5`, open PRs on `Foundation-0/aletheia-corpus`).
2. Check if there is an existing `w14b2-corpus-stage` directory (e.g., under `$HOME/Projects/expedition/scratch/` or `$HOME/Projects/` — do NOT delete anything until cleanly merged/pushed and verified!).
3. Reconcile any diverged local branch (`corpus-w14b2-ledger-sync` or create a fresh branch off `origin/main` e.g. `corpus-w18e-ledger-sync`) cleanly against `origin/main` with **ZERO force-push** and **ZERO conflicts**.
4. Run the repo's secret-scrubbed corpus compiler (`3× -I --verify-only`, `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` `0` secrets, `0` `/home/<user>` paths, `WEIGHTS=0`).
5. Commit with `GIT_AUTHOR_NAME="Ahraz Arifuddin"`, `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"`, `GIT_COMMITTER_NAME="Ahraz Arifuddin"`, `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`, push cleanly, and open or update the Draft/ready PR on `Foundation-0/aletheia-corpus` cleanly.
6. Report in **`<= 18 lines`** to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18E_CORPUS_SYNC.md`: PR URL, branch, commit SHA, `3× -I --verify-only` PASS, `sha256sum -c SHA256SUMS` PASS, `SECRET_SCRUB_RECEIPT.json` `0` secrets, and whether `w14b2-corpus-stage` (`7.0G`) is now safe to delete (do NOT delete it yet — just report its path, size, and whether all its unique content is captured!).
