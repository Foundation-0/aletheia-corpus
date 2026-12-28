# Brief: FLASH_PLAY3_CLOSE_AND_SYNC (Close Play 3 in Ledgers + Preregister Play 2 Wave 1 + SOP-8 Corpus Sync)

**CRITICAL VIBE TOOL RULE:** NEVER call `self.wait`; run synchronous bash commands only.

Play 3 (`PLAY3_UNIFIED_ADAPTIVE_GRAPH_ARCH`) has shipped cleanly as Ready PR #45 (`Moissanite-Labs/weft-loom#87`, 8/8 CI+CodeQL PASS) along with the live `orda-aska` Apple Silicon M1 Max follow-up issue (`Moissanite-Labs/weft-loom#88`), blinded audit PASS (`BLINDED_AUDIT_PLAY3.md`), and mandatory SOP-25×SOP-27 Why-Peel (`SOP27_WHY_PEEL_PLAY3_UNIFIED_ARCH.md`).

Execute a clean CPU-only ledger closeout, Play 2 Wave 1 SHA-256 preregistration, and `SOP-8` `Foundation-0/aletheia-corpus` sync.

## Verified Primary Receipts to Reference
- Play 3 ship receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/NANO_SHIP_PLAY3_RECEIPT.md`
  - PR #45: `https://github.com/Moissanite-Labs/weft-loom/pull/87` (READY, head `f3e3e3f7e5975231f538f453c5568de02bf28767`, 109/109 SHA256SUMS, `apros 0/0`, 8/8 CI+CodeQL PASS)
  - `orda-aska` M1 Max Issue: `https://github.com/Moissanite-Labs/weft-loom/issues/88` (`apros 0/0`)
  - Blinded audit: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/BLINDED_AUDIT_PLAY3.md` (PASS, R1=0, R2=0)
  - SOP-27 Why-Peel: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/SOP27_WHY_PEEL_PLAY3_UNIFIED_ARCH.md`
- Play 2 frontier scout: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/PLAY2_FRONTIER_TARGETS.md`
- Play 2 Wave 1 briefs:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/BRIEF_ASTRA_PLAY2_FMM.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/BRIEF_OPUS56_PLAY2_EIM1.md`

## Tasks
1. **Update Ledgers cleanly:**
   - `cartography/EXPERIMENTATION_QUEUE.md`: Close row 129 (`PLAY3_UNIFIED_ADAPTIVE_GRAPH_ARCH`) as **DONE / SHIPPED** (`weft-loom#87` + M1 Max issue `#88` + honest `5 PASS / 2 PARTIAL / 1 KILLED` scorecard + `SOP27_WHY_PEEL_PLAY3_UNIFIED_ARCH.md`), and mark row 130 (`PLAY2_OPEN_FRONTIER_FMM_QLDPC_LEAN`) **IN_PROGRESS** (confirm open WIP strictly `<= 25`).
   - `cartography/PI_IDEAS_LEDGER.md`: Update `LPI-412` Play 3 -> `SHIPPED` and Play 2 -> `IN_PROGRESS` (Wave 1: Rank 1 FMM ternary search + Rank 3 EIM-1 `math0` pure-math Lean certification).
   - `verification/AUDIT_LOG.md`: Append a clean entry recording Play 3 PR #45 + M1 Max issue #88 + blinded audit SHA-256 + SOP-27 Why-Peel SHA-256 + exact SHA-256 preregistrations of `PLAY2_FRONTIER_TARGETS.md`, `BRIEF_ASTRA_PLAY2_FMM.md`, and `BRIEF_OPUS56_PLAY2_EIM1.md`.
2. **Verify Local Health Gates:**
   - `epistemic_health_check.py` (`HEALTHY`, open WIP `<= 25`)
   - `crystal_formula_check.py` (`4/4` PASS)
   - Appended `AUDIT_LOG.md` slice passes `aletheia audit-check --safety-scan` (`0` leaks).
3. **SOP-8 `Foundation-0/aletheia-corpus` Secret-Scrubbed Sync:**
   - Follow the exact canonical procedure from `FLASH_PLAY1_CLOSE_SYNC_RECEIPT.md` (`compile_aletheia_corpus.py --include-torus`, 3-mode `-I --verify-only`, `sha256sum -c --status SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` `0` secrets, commit as `shahid arifuddin <shahid@askaconsult.com>` with zero `Co-Authored-By`, push to `origin corpus/sync-2026-12-24-clean`).

## Deliverable
Write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/FLASH_PLAY3_CLOSE_SYNC_RECEIPT.md`.
