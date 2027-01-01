# Task: Execute SOP-8 Secret-Scrubbed `Foundation-0/aletheia-corpus` Sync

## 1. Mandatory Inputs
Read `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/corpus-compiler.md` completely first and follow its exact SOP-8 procedure!

## 2. Objective
Compile, verify, and push a clean, lossless, secret-scrubbed archival snapshot of the current `[REDACTED_SECRET:unix_home_path]/Projects/expedition` state (capturing the year-end closeout: PRs `#122`-`#124`, 5/5 standalone Lean 4.37.1 + `leanchecker --fresh` Crown Lock, RTX 3080 EGHA honest `NO-GO`, and `Foundation-0/f0#108`) to `Foundation-0/aletheia-corpus` (`main`).

## 3. Mandatory Verification Gates (All Must Pass Before Push)
1. Check `git status` and `git fetch origin` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus`; verify zero merge conflicts against `origin/main` (`git merge-tree --write-tree` if needed).
2. Run the exact secret-scrubbed corpus compiler specified in `profiles/corpus-compiler.md` (with `PYTHONDONTWRITEBYTECODE=1`).
3. Verify:
   - `3x -I --verify-only` (or exact deterministic verification command from `profiles/corpus-compiler.md`) passes with exit code `0`.
   - `sha256sum -c SHA256SUMS` (if present/generated) passes `100%`.
   - `SECRET_SCRUB_RECEIPT.json` confirms `0` leaked secrets (`chabi/*`, `.env`, SSH keys, Meta `HOLD_PRIVATE_TOS`, tokens).
   - `WEIGHTS=0` (no binary model weights accidentally included).
4. Commit (with DCO sign-off if required by profile) and push cleanly to `origin/main` of `Foundation-0/aletheia-corpus` (standalone `git push` command, no chaining).
5. Write a concise receipt (<=25 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SOP8_CORPUS_SYNC_RECEIPT.md` with:
   - Commit SHA pushed to `Foundation-0/aletheia-corpus` `main`
   - Exact files changed / added summary
   - `SECRET_SCRUB_RECEIPT.json` secret count (`0`)
   - Verification commands & exit codes (`0`)
   - `git status --short` confirming clean tree.
