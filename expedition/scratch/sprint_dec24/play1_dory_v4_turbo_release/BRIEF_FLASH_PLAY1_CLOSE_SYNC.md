# Brief: FLASH_PLAY1_CLOSE_SYNC (Close Play 1 in Ledgers + Preregister Play 3 + SOP-8 Corpus Sync)

**CRITICAL VIBE TOOL RULE:** NEVER call `self.wait`; run synchronous bash commands only.

Play 1 (`Dory-2.0-4B` `SphereMap v4-Turbo`) has just published live on Hugging Face AND opened a 25/25 CI-green Ready PR #44 in `Moissanite-Labs/kernels`! Execute a clean, CPU-only ledger closeout + Play 3 SHA-256 preregistration + `SOP-8` `Foundation-0/aletheia-corpus` sync.

## Verified Primary Receipts to Reference
- Play 1 live publish receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play1_dory_v4_turbo_release/NANO_PUBLISH_PLAY1_RECEIPT.md`
  - Live HF URL: `https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4`
  - Live HF Commit: `38d42c50c71f0a4b56bd292f5ecb4bbe04f9fb3c` (`private=False`, `63` siblings, `trackDownloads=True`, `PUBLISH_HF_ARTIFACT_COMPLETE=PASS`)
  - Collections: BOTH `ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008` AND `ahrazzle/siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768`
  - Live GitHub PR #44: `https://github.com/Moissanite-Labs/kernels/pull/78` (READY, branch `feat/dory-v4-turbo-runtime`, commit `0870bb1cdbc4f284d4e9d18016b77212db2bb2bf`, 19 files `cuda/dory_v4_turbo`, `apros 0/0`, **25/25 CI+CodeQL PASS** — 44 consecutive green org PRs on first push!)
- Play 1 blinded audit: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play1_dory_v4_turbo_release/BLINDED_AUDIT_PLAY1.md` (PASS, R1=0, R2=0)
- Play 3 harvest dossier: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/PLAY3_ORDA_ASKA_HARVEST.md`
- Play 3 preregistration brief: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/BRIEF_ASTRA_PLAY3.md`

## Tasks
1. **Update Ledgers cleanly (append-only / surgical status updates):**
   - `cartography/EXPERIMENTATION_QUEUE.md`: Mark row 128 (`PLAY1_DORY_V4_TURBO_HF_RELEASE`) **DONE/SHIPPED** with live HF URL/SHA + PR `Moissanite-Labs/kernels#78`, and mark row 129 (`PLAY3_UNIFIED_ADAPTIVE_GRAPH_ARCH`) **IN_PROGRESS** (confirm open WIP strictly `<= 25`).
   - `cartography/PI_IDEAS_LEDGER.md`: Update `LPI-412` Play 1 status to `SHIPPED` (live HF + `kernels#78`) and note Play 3 `PLAY3_ORDA_ASKA_HARVEST.md` complete & `ASTRA_PLAY3_UNIFIED_ARCH` launched.
   - `verification/AUDIT_LOG.md`: Append a clean entry recording:
     - Play 1 live HF release SHA (`38d42c50c71f0a4b56bd292f5ecb4bbe04f9fb3c`) + `kernels#78` SHA (`0870bb1cdbc4f284d4e9d18016b77212db2bb2bf`) + blinded audit SHA-256,
     - Exact SHA-256 preregistration of `BRIEF_ASTRA_PLAY3.md` AND `PLAY3_ORDA_ASKA_HARVEST.md`.
2. **Verify Local Health Gates:**
   - `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py` (must be `HEALTHY`, open WIP `<= 25`)
   - `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py` (`4/4` PASS)
   - Verify appended `AUDIT_LOG.md` slice passes `aletheia audit-check --safety-scan` with `0` leaks.
3. **SOP-8 `Foundation-0/aletheia-corpus` Secret-Scrubbed Sync:**
   - Follow the exact existing corpus sync procedure used in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/FLASH_LEDGER_CORPUS_SYNC_DEC28D_RECEIPT.md` (read that receipt first so you use the exact canonical script, flags, `3x -I --verify-only`, `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` `0` secrets, and branch push to `Foundation-0/aletheia-corpus`!).
   - NEVER use `aletheia-corpus` as a source for profiles or touch any other repo.

## Deliverable
Write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play1_dory_v4_turbo_release/FLASH_PLAY1_CLOSE_SYNC_RECEIPT.md` with exact WIP count, `PLAY3` preregistration SHA-256, corpus sync SHA + `0` secrets confirmation, and all check exit codes.
