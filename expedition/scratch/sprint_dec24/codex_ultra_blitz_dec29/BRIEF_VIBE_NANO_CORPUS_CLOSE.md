# Brief: Finalize SOP-8 `aletheia-corpus` Sync (Remove Comment Needle, Log PR #113 + Savant 4M, 3× `--verify-only`, Push)

## Context
Working directory: `$HOME/Projects/expedition/publish/aletheia-corpus`

The previous Nano worker already updated `PI_IDEAS_LEDGER.md`, `AUDIT_LOG.md`, `frontier_portals.md`, and `COMPUTE_CREDITS.md` for PR #112 (`math0#496`) and `continuum#102/#106`, and diagnosed the exact `compile_aletheia_corpus.py` RC=2 failure: a comment added to `tools/compile_aletheia_corpus.py` literally contained an excluded privacy-needle string (like `[REDACTED_EXCLUDED:peer_doc]`).

## Exact Checklist (Fast — Target < 6 Minutes!)
1. **Log PR #113 (`Foundation-0/math0#497`) and `SAVANT-4M-DEC30` in Expedition ledgers FIRST:**
   - Read `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/qwen4_deletion_covering_bd/MATH0_DELETION_COVERING_PR_RECEIPT.md` (48L).
   - Append concise verified entries to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` and `$HOME/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (under `LPI-426`) for:
     * **PR #113 (`Foundation-0/math0#497`):** Binary Deletion Covering (`studies/binary-deletion-covering/`, commit `ac249e6b4b82`, exact $M(2..7)=2,2,6,10,16,24$, $35 \le M(8) \le 44$, 3× R4 `d5ba018d...`, pure-`Init` Lean 4.37.1 `leanchecker --fresh` RC=0 83s, `SHA256SUMS` 8/8, `apros 0/0`).
     * **`SAVANT-4M-DEC30` (`LPI-426`):** 4M retroactive holospheric convergence sweep completed (`SAVANT_4M_HOLOSPHERIC_DEC30_REPORT.md`, 86,205 B, SHA-256 `e398ffd9db2d`, pinned via `--mark-savant-sweep` at `2026-12-30T02:39:36Z`, cadence 5 compactions).
   - Confirm `cartography/EXPERIMENTATION_QUEUE.md` open WIP `<= 25`.
2. **Fix `tools/compile_aletheia_corpus.py` comment / exclusion needles cleanly:**
   - Inspect `git diff tools/compile_aletheia_corpus.py` in `$HOME/Projects/expedition/publish/aletheia-corpus`.
   - Ensure zero literal privacy-needle strings appear in comments or code of `tools/compile_aletheia_corpus.py` (use neutral prose comments or `chr`/pattern composition if an exclusion regex is genuinely needed, and never trip the post-scrub scanner!).
3. **Run Full Secret-Scrubbed Corpus Build + 3× `--verify-only` + `SHA256SUMS`:**
   - Run `python3 -I -B tools/compile_aletheia_corpus.py` -> MUST exit `RC=0`.
   - Run **3× `--verify-only` parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` on `tools/compile_aletheia_corpus.py --verify-only`) -> MUST all exit `RC=0` with deterministic output and 0-byte stderr.
   - Run `sha256sum -c SHA256SUMS` -> MUST be 100% OK.
   - Verify `SECRET_SCRUB_RECEIPT.json` reports `0` secrets remaining.
4. **Commit & Push `Foundation-0/aletheia-corpus`:**
   - Check `git log -n 3 --oneline` and branch protection on `Foundation-0/aletheia-corpus`.
   - Follow repo convention (if `main` accepts direct sync push, commit & push directly; if branch-protected, push a clean sync branch & open PR with `apros --dupes --strict 0/0` body ending with `Posted via an automated research workflow on behalf of ahrazzle.`).
5. **Write Receipt:**
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/SOP8_CORPUS_SYNC_DEC30_RECEIPT.md` with exact commit SHA (or PR URL), 3× `--verify-only` status/SHA-256, `SHA256SUMS` count, `SECRET_SCRUB_RECEIPT.json` `0` secrets, `EXPERIMENTATION_QUEUE.md` WIP count, and confirmation of PR #112/#113 + `SAVANT-4M-DEC30` ledger entries.
