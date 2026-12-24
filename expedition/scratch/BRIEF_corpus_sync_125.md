# Worker Brief: `corpus-sync-125` — `SOP-8` `Foundation-0/aletheia-corpus#5` Pass `#125`

## Profile & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/corpus-compiler.md` (and read `scratch/FINDINGS_CORPUS_SYNC_124_DEC08.md` to mirror Pass `#124`'s exact flags & exclusions cleanly).
- **Hard Privacy & Security Exclusions (ZERO tolerance):**
  - `0` WC HALO private files (`halo_hf_space_stage`, `halo_3seed_results_dec08`, `modal_run_halo_3seed_dec08.py`, `HALO_X_POSTS_DRAFT*`, `FINDINGS_HALO_*`, `WC_HACKATHON_*`, `halo-private`, `wc-opti`, `wc-spec`, `wc-showcase`).
  - `0` Meta `HOLD_PRIVATE_TOS` `0600` raw outputs, `0` `chabi/*`/`.env`/SSH keys, `0` model weights, `0` `__pycache__`, `0` `/home/<user>` paths, `0` live secrets (`SECRET_SCRUB_RECEIPT.json` `live_secrets_remaining == 0`).
  - Note: Check `PR_READINESS_DEC08.md` and `FINDINGS_U1..U5` — ensure no private WC repo names/hashes or live secrets sneak in if excluded by policy, and verify `tools/compile_aletheia_corpus.py` scrubs everything cleanly.
- **HOST RAM GUARD:** Keep RAM light, `PYTHONDONTWRITEBYTECODE=1`, standalone `BypassSandbox: true` for `git push` / `gh` (no `&&`/`;`/`||`/`$(...)`).

## Mission (`SOP-8` Pass `#125`)
1. Run `tools/compile_aletheia_corpus.py` with `--swarm-max-seq 7332` into the `Foundation-0/aletheia-corpus` `PR #5` branch (strict fast-forward atop Pass `#124` `6ecfdb72a5cde57c5bb3c52374c1dd877e2ddbf9`, signed-off `git commit -s`), capturing the completed Dec-8 queued unlock wave (`U-1` prereg, `U-2` `silikernels#25`, `U-3`/Row-16 `siliquant#146`, `U-5` + Cycle 16/17 systemic `epistemic_web_indexer.py` cure & rebuilt `epistemic_rag.sqlite`).
2. Verify all `SOP-8` hard gates:
   - `3x` isolated `--verify-only` (`python3 -I -B`) bit-exact manifest parity.
   - `sha256sum -c SHA256SUMS` 100% OK.
   - `SECRET_SCRUB_RECEIPT.json` `live_secrets_remaining: 0`.
   - Zero files `>= 95 MiB`, zero conflicts (`git merge-tree` `RC=0` vs `origin/main` and `PR #2`), `PR #5` `PRIVATE`, `OPEN/MERGEABLE/CLEAN`.
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_CORPUS_SYNC_125_DEC08.md` (`<=18L`: commit SHA, file count, max size, `3x` verify SHA, `SHA256SUMS` count, secret count, `sha256`), post `[done]` (`<=8L`, `<=1,500 B`) on the board, and call `swarm_wait` in the same final turn.
