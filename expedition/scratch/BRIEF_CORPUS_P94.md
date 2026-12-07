# Brief: `corpus-p94` — Pass 94 Rule-8 Secret-Scrubbed Archival Sync

## Objective
Run the Rule-8 secret-scrubbed archival sync of Hyperspheric Fold Pass 94 (`VCL v1.2.88`, `UNIFIED_OPERATOR_ATLAS.md §6.97`, `UNLOCK_FRONTIER.md §10`, `epistemic_rag.sqlite` `1,038N/14,802E`, `aletheia#136`, `math0#57`, `S207..S209`, `Kaizen #48-#49`) to `Foundation-0/aletheia-corpus` (verify `isPrivate == true` / INTERNAL repo, open PR `#1`).

## Procedure (CPU-Only, Zero GPU/PyTorch/Claude)
1. Locate the existing secret-scrubbed corpus compiler script and prior Pass 93 sync pattern in `$HOME/Projects/expedition/` (check `tools/` or recent `git log` in the local `aletheia-corpus` checkout / `$HOME/Projects/aletheia-corpus`).
2. Confirm zero uncommitted surprises and inspect `Foundation-0/aletheia-corpus` PR `#1` head (`d6c80540f20c`) and collaborator state (`git merge-tree` / zero conflicts).
3. Run the corpus compiler cleanly with `PYTHONDONTWRITEBYTECODE=1`, verify:
   - `3x -I --verify-only` deterministic bit-identical parity
   - `sha256sum -c SHA256SUMS` 100% PASS
   - `SECRET_SCRUB_RECEIPT.json` reports `0` live secrets (`0` `unix_home_path` leaks)
   - `git merge-tree` against `main` / PR `#1` clean (`RC=0`)
4. Commit signed-off (`git commit -s`), push cleanly to the PR `#1` branch (NEVER `--force`, NEVER `--admin`), and verify remote head SHA matches local head.
5. Keep total context `<250K` (bounded reads, redirect verbose output to `$HOME/.cache/`).

## Done Criteria
Post a `<=8`-line / `<=1,500 B` `@coordinator [done]` message on the board containing:
- Commit SHA pushed to `Foundation-0/aletheia-corpus#1`
- File count, `SHA256SUMS` pass ratio, `SECRET_SCRUB_RECEIPT.json` live secret count (`0`), `3x -I` verify hash, and `merge-tree` RC
- Immediately call `swarm_wait` in the same final turn.
