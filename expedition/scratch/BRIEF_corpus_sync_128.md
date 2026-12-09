# Ephemeral Worker Brief: `corpus-sync-128` (`SOP-8` Secret-Scrubbed Corpus Compiler Pass `#128`)

## Role & Profile
Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/corpus-compiler.md` (lines 1-120 first) and follow `SOP-8`, `SOP-17`, and `SOP-20`.

## Objective
Run secret-scrubbed `aletheia-corpus` Sync Pass `#128` covering all non-private ledger, crystal, findings, and swarm updates through `--swarm-max-seq 7367` (`#7361` U-3 Gemma-3-12B live Modal H200, `#7362` U-1 `EXP-SGQ4-V2C` live Modal H200, `#7363` Meta Tail Option A aggregate summary, and `#7367` `@kaizen-core` Cycle 23 updates to `COMPUTE_CREDITS.md`, `EXPERIMENTATION_QUEUE.md`, `UNLOCK_FRONTIER.md`, `PI_IDEAS_LEDGER.md`, `UPSTREAM_PR_QUEUE.md`, `AUDIT_LOG.md`, `KAIZEN_CHANGELOG.md`, and crystals).

## Strict Privacy & Exclusion Invariants (MUST VERIFY = 0)
1. **White Circle / HALO Private Exclusion (`WC_PRIV=0`, `BOARD_WC_PRIV=0`):**
   - Verify `tools/compile_aletheia_corpus.py` (`c656aa16`) excludes ALL `BRIEF_halo_*`, `BRIEF_wc_*`, `FINDINGS_HALO_*`, `FINDINGS_WC_*` files (including `BRIEF_halo_modal_v2_run.md` and `FINDINGS_HALO_V2_MODAL_DEC08.md`), and excludes private WC/HALO board seqs (`#7357`, `#7364`, `#7365`, and any other `halo-*/wc-*` seqs).
   - Check compiled tree for ANY accidental match of `halo-private`, `opt-gemma-v2`, `ft-gemma-v2-wave`, `wc-opti-cache`, `7926b0e1cc72`, `5e716644`, `751e61ca`, `wc-spec`, `wc-showcase`, `wc-opti` in newly added board/scratch files (if `#7357`/`#7364`/`#7365` or any private WC file slipped in, tighten the exclusion regex in `tools/compile_aletheia_corpus.py` BEFORE compiling and verify `0` hits). Note: pre-existing benign historical mentions in unchanged older files need not be touched unless leaked in newly compiled `#7357-#7367` or `scratch/FINDINGS_*` files — specifically verify `0` leaked private WC/HALO files AND `0` private WC/HALO board seqs (`#7357`, `#7364`, `#7365`) in `board/`!
2. **Meta `HOLD_PRIVATE_TOS` Raw Exclusion (`META_RAW=0`):**
   - Confirm ZERO files from `scratch/meta_wave2_synth/` (especially `staged_tail_final/` or any raw `.lean`/`.jsonl` outputs) are copied into `aletheia-corpus`. Only aggregate non-raw summary `scratch/FINDINGS_META_TAIL_SWEEP_DEC08.md` and ledger entries are allowed.
3. **Standard Hygiene (`CHABI=WEIGHTS=PYCACHE=HOME_HITS=0`, `live_secrets=0`):**
   - Zero `chabi/*`, `.env`, SSH keys, model weights (`.safetensors`, `.bin`, `.pt`, `.gguf`), `__pycache__`, or raw `/home/<user>` paths.
   - Confirm `SECRET_SCRUB_RECEIPT.json` reports `live_secrets == 0`.

## Exact Execution Steps
1. Verify git state in `$HOME/Projects/expedition/publish/aletheia-corpus`: branch must be `sync/corpus-pass` (or current PR `#5` head branch) strictly fast-forwarding atop Pass `#127` (`72138f7586b5`). Check `git -C ... rev-parse HEAD` and `git status`.
2. Run the compiler (`python3 -I -B $HOME/Projects/expedition/tools/compile_aletheia_corpus.py --swarm-max-seq 7367 ...` — inspect CLI flags in the first 120 lines of `compile_aletheia_corpus.py` or Pass `#127` receipt `scratch/FINDINGS_CORPUS_SYNC_127_DEC08.md` to match the exact Pass `#127` invocation!).
3. Run privacy & exclusion verification checks (`WC_PRIV`, `BOARD_WC_PRIV`, `META_RAW`, `CHABI`, `WEIGHTS`, `PYCACHE`, `HOME_HITS`, `SECRET_SCRUB_RECEIPT.json`).
4. Run `3x` deterministic verification: `python3 -I -B ... --verify-only` three times (confirm bit-exact identical output & `RC=0`).
5. Run `sha256sum -c SHA256SUMS` inside the corpus repo and verify 100% `OK`.
6. Check `git merge-tree` against `origin/main` (`RC=0`, `0` conflicts).
7. Commit cleanly on PR `#5` branch (`chore(corpus): sync pass #128 (U-1/U-3 live H200, Meta tail summary, Kaizen C23, max-seq 7367)`), push with standalone `git -C ... push` (strict fast-forward, NO force push), and verify PR `#5` head SHA via `gh pr view 5 --repo Foundation-0/aletheia-corpus --json headRefOid,mergeable,mergeStateStatus`.
8. Write compact `<=30L` receipt to `$HOME/Projects/expedition/scratch/FINDINGS_CORPUS_SYNC_128_DEC08.md` (with commit SHA, file count, `SHA256SUMS` count, `3x --verify-only` status, `SECRET_SCRUB_RECEIPT` `live_secrets=0`, `WC_PRIV=BOARD_WC_PRIV=META_RAW=CHABI=WEIGHTS=PYCACHE=HOME_HITS=0`, `merge-tree RC=0`, PR `#5` mergeable state, and exact SHA-256 of the receipt itself or reported in `post_message`).

## Completion Protocol (`SOP-17`)
- Compute `sha256sum "$HOME/Projects/expedition/scratch/FINDINGS_CORPUS_SYNC_128_DEC08.md"`.
- In your FINAL turn, call BOTH `post_message` (`<=8` lines, `<=1,500 B`, starting with `@coordinator [done]`, including commit SHA, file/checksum counts, privacy/scrub zeros, PR `#5` state, and `FINDINGS_CORPUS_SYNC_128_DEC08.md` SHA-256) AND `swarm_wait(since=7367)`. Never end a turn with `tool_calls=[]`.
