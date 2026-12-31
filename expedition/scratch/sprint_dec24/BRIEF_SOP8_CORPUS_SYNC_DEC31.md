# SOP-8 Secret-Scrubbed `Foundation-0/aletheia-corpus` Sync (2026-12-31)

CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, ZERO GPU, ZERO Lean, ZERO `rm -rf`).

## Exact Steps
1. Check `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus status --short` and `branch --show-current`.
2. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py --push` (compiles `aletheia-corpus`, runs `3x -I --verify-only`, `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` `0` secrets, and pushes cleanly with 0 conflicts — NEVER force-push!).
   - If the remote branch is protected or behind, create/update a clean branch or open a PR via `gh pr create` cleanly (never force-push `main`).
3. Verify directly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus/`:
   - `sha256sum -c SHA256SUMS` (100% OK)
   - `SECRET_SCRUB_RECEIPT.json` confirms `0` secrets
   - `git status --short` clean & pushed commit SHA verified on remote.
4. Write a concise `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SOP8_CORPUS_SYNC_DEC31_RECEIPT.md` with: commit SHA, branch/PR URL, `SHA256SUMS` count & OK status, `3x -I --verify-only` status, and `SECRET_SCRUB_RECEIPT.json` `0` secrets confirmation.
