# Worker Brief: `corpus-p89` — Rule-8 Secret-Scrubbed Archival Sync to `Foundation-0/aletheia-corpus#1` (Pass 89)

## Mission & Strict Resource Constraints
- **CPU-ONLY ARCHIVAL SYNC.** NEVER touch GPU, PyTorch, HF models, `epistemic_rag.sqlite`, `track-s191-luminabench-exact/`, or `track-s192-p231-exact-math/` (wait — `s191-r2-fix` already finished and `council-s191-r2` is read-only, while `s192-r2-fix` is actively editing `track-s192-p231-exact-math/`, so do NOT modify anything in `track-s192-p231-exact-math/` — only compile committed/finished snapshots cleanly, or exclude `track-s192-p231-exact-math/` temporary partial edits if needed!).
- **NO CLAUDE.** Zero `unix_home_path` leaks. Keep context `< 300K`.

## Procedure (`SOP-8` Standard)
1. Locate the `aletheia-corpus` compiler script and working clone (check `$HOME/Projects/expedition/publish/aletheia-corpus` or `$HOME/Projects/aletheia-corpus`, plus `git status` & `gh pr view 1 -R Foundation-0/aletheia-corpus --json state,headRefOid,baseRefName 2>/dev/null` and verify `gh repo view Foundation-0/aletheia-corpus --json isPrivate --jq .isPrivate 2>/dev/null` == `false`!).
2. Run the secret-scrubbed corpus compiler cleanly to fold Pass 89 (`VALUE_CAPTURE_LEDGER.json v1.2.83`, `UNIFIED_OPERATOR_ATLAS.md §6.92`, `UNLOCK_FRONTIER.md`, `UNLOCK_TREE.json`, `EXPERIMENTATION_QUEUE.md`, `AUDIT_LOG.md`, `KAIZEN_CHANGELOG.md`, `AUDIT-S189-SILISPHERE-V5-R3.md`, `track-s190-cellular-es-actquant/` Stage-1 verdict/report, `AUDIT-S191-LUMINABENCH-R1.md`, `AUDIT-S192-P231-MATH-R1.md`).
   - Strict privacy isolation: ZERO private repo contents, ZERO tokens/credentials/emails/home paths (`SECRET_SCRUB_RECEIPT.json` `0` secrets).
3. Run ALL verification gates BEFORE pushing:
   - **3-mode `-I` `--verify-only` parity:** `-I -B`, `-I -O -B`, `-I -B -W error`!
   - **`sha256sum -c SHA256SUMS`** (`100%` OK!).
   - **`SECRET_SCRUB_RECEIPT.json`** (`0` secrets, `0` leaks!).
   - **Collaborator-branch conflict check:** `git fetch origin` + `git merge-tree` against `origin/main` and any collaborator branches (`RC=0`, zero conflicts!).
   - `git commit -s` and push to the existing `Foundation-0/aletheia-corpus#1` PR branch (NEVER `--force`, NEVER `--admin`).
4. Verify live `gh pr view 1 -R Foundation-0/aletheia-corpus --json headRefOid,state 2>/dev/null` matches pushed SHA.

## Mandatory Completion Handoff (`SOP-17`)
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (pushed commit SHA, tracked file count, `SHA256SUMS` count, `SECRET_SCRUB_RECEIPT` `0` secrets, `3x -I --verify-only` PASS, `merge-tree RC=0`) AND call `swarm_wait` in the **same final turn**!
