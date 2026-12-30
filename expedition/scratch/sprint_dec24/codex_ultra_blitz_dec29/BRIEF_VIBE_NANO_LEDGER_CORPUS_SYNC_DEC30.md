# Brief: SOP-7/8 Ledger, Queue WIP Cap & `aletheia-corpus` Sync (PRs #108–#111)

## Goal
Four new verified GitHub PRs have landed since the last ledger & corpus sync. Synchronize all disk-backed research ledgers (SOP-7), enforce the `<= 25` open WIP cap in `EXPERIMENTATION_QUEUE.md` (SOP-12), and run a verified secret-scrubbed `aletheia-corpus` sync (SOP-8).

## Primary Receipts to Read (T^0 Sources)
Read these 4 receipts in `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/`:
1. **PR #108 (`Foundation-0/math0#494`):** `opus_strike06_witt_golay_f4_lean/MATH0_OPUS_S06_PR_RECEIPT.md`
2. **PR #109 (`Foundation-0/physics0#31`):** `opus07_hubbard_doped_patch_sdp/PHYSICS0_OPUS07_PR_RECEIPT.md`
3. **PR #110 (`Moissanite-Labs/weft-loom#89`):** `astra3_multilane_spinor_graph_gpu/ASTRA3_PR_RECEIPT.md`
4. **PR #111 (`Foundation-0/math0#495`):** `qwen4_matroidal_kst_f2/MATH0_KST_F2_PR_RECEIPT.md`

(Also check if `vibe_ready3_f4_hermitian_metacyclic_sieve/` or `meta08`/`meta09` have receipts missing from `AUDIT_LOG.md`, and note any gaps.)

## Tasks
1. **Update `$HOME/Projects/expedition/verification/AUDIT_LOG.md`:**
   - Check the tail of `AUDIT_LOG.md` first so you match the exact existing formatting and avoid duplicates.
   - Append crisp, verified entries for any of PRs `#108` (`math0#494`), `#109` (`physics0#31`), `#110` (`weft-loom#89`), `#111` (`math0#495`) not yet logged, recording exact PR URL, commit SHA, Lean theorem count & `leanchecker --fresh` RC=0 (where applicable), 3x R4 SHA-256, NVML metrics (for `#110`), honest Law-4 scope, and `apros 0/0`.
2. **Update `$HOME/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` & `frontier_portals.md`:**
   - Record shipped progress for the corresponding threads (keeping parent threads `ALIVE` where broader research remains open per SOP-12, never prematurely closing broad PI threads).
   - Update `frontier_portals.md` for `1337isnot1337/solved-conjectures#3204` (`math0#495` shipped!) and any newly verified status on Hubbard doped SOS (`physics0#31`) and SpinorFlow+Graph Coprocessor (`weft-loom#89`).
3. **Enforce `<= 25` Open WIP Cap in `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`:**
   - Count currently open (`OPEN`/`QUEUED`/`IN_PROGRESS`) rows.
   - Mark rows corresponding to already-shipped PRs (`#108`–`#111` and any earlier shipped rows still marked open) as `SHIPPED` / move to completed section so the open count is strictly `<= 25`.
4. **SOP-8 `aletheia-corpus` Sync:**
   - Locate `compile_aletheia_corpus.py` under `$HOME/Projects/expedition/` and run it cleanly to update `$HOME/Projects/expedition/publish/aletheia-corpus` (or verify how recent SOP-8 syncs run in `scripts/`).
   - Run 3x verification (`python3 -I -B <compiler> --verify-only`), verify `sha256sum -c SHA256SUMS` inside `publish/aletheia-corpus`, and verify `SECRET_SCRUB_RECEIPT.json` shows `0` secrets.
   - Check `git status` in `$HOME/Projects/expedition/publish/aletheia-corpus`; if clean, 0 secrets, 0 conflicts, and on `main` (or default branch) with new commits/changes, commit and push cleanly to `Foundation-0/aletheia-corpus` (if branch-protected, report status cleanly rather than force-pushing).
   - Also run `$HOME/.local/bin/aletheia audit-check` if fast (remember `--safety-max-file-bytes 33554432` if passing `AUDIT_LOG.md`, and skip `--include-host-hygiene` on `AUDIT_LOG.md`).

## Constraints
- Zero Lean builds, zero GPU usage, lightweight CPU/RAM only.
- NEVER overwrite or truncate existing history in `AUDIT_LOG.md`, `PI_IDEAS_LEDGER.md`, or `frontier_portals.md` — append/update surgically only!
- ZERO `/home/<user>` paths or secrets introduced into `aletheia-corpus`.

## Deliverable
Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/nano_ledger_sync_dec30/LEDGER_CORPUS_SYNC_DEC30_RECEIPT.md` (<= 40 lines) with:
- Exact entries added to `AUDIT_LOG.md`, `PI_IDEAS_LEDGER.md`, `frontier_portals.md`,
- Before/after open WIP count in `EXPERIMENTATION_QUEUE.md` (confirming `<= 25`),
- 3x `--verify-only` parity, `sha256sum -c SHA256SUMS` result, `SECRET_SCRUB_RECEIPT.json` secret count (`0`),
- `aletheia-corpus` commit SHA and push status.
