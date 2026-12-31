# SOP-8 Secret-Scrubbed `Foundation-0/aletheia-corpus` Wave Sync (2026-12-31 07:45Z)

CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, ZERO GPU, ZERO Lean, ZERO `rm -rf`).
Wave context: syncs freshly shipped & verified wave PRs (`Foundation-0/math0#527`, `#528`, `#529`, `#530`, `siliconcordat/loom#16`, `Moissanite-Labs/weft-loom#98`, `#99`, `Foundation-0/n0sys#2`, `OPUS-70` audit verdict `2ff94203e582`, updated canon ledgers).

## Exact Steps
1. Check `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus status --short` and `branch --show-current`.
2. Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py --push` (compiles `aletheia-corpus`, runs `3x -I --verify-only`, `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` `0` secrets, and pushes cleanly with 0 conflicts — NEVER force-push!).
   - If the remote branch is protected or behind, create/update a clean branch or open a PR via `gh pr create` cleanly (never force-push `main`).
3. Verify directly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus/`:
   - `sha256sum -c SHA256SUMS` (100% OK)
   - `SECRET_SCRUB_RECEIPT.json` confirms `0` secrets
   - `git status --short` clean & pushed commit SHA verified on remote.
4. Write a concise `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SOP8_CORPUS_SYNC_DEC31B_RECEIPT.md` with: commit SHA, branch/PR URL, `SHA256SUMS` count & OK status, `3x -I --verify-only` status, and `SECRET_SCRUB_RECEIPT.json` `0` secrets confirmation.
