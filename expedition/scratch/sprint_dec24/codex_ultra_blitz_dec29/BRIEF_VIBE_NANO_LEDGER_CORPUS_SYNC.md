# Mission: SOP-7/8 Ledger, Audit Log & `aletheia-corpus` Mechanical Sync (Dec 29 Codex ULTRA Blitz Wave)

You are performing a clean, accurate, disk-backed documentation & corpus sync (SOP-7 + SOP-8) for the verified discoveries and shipped PRs from the 2026-12-29 blitz.

## Hard Rules
- **NO GPU (`CUDA_VISIBLE_DEVICES=""`) and NO Lean builds.**
- **Zero fabrication / zero speculation:** Read the actual receipt files and report headers on disk to verify every SHA-256, PR URL, theorem count, and verdict before writing a single line!
- Follow `AGENTS.md` SOP-7, SOP-8, SOP-12, and Law 4 (tag `N0`/`N1`/`N2`, honest `KILL` / `PASS` verdicts, exact oracle types).
- Do NOT overwrite or delete existing entries in `PI_IDEAS_LEDGER.md`, `AUDIT_LOG.md`, or `frontier_portals.md` — ONLY append/update cleanly!
- Keep `cartography/EXPERIMENTATION_QUEUE.md` within its `<= 25` open WIP cap if you touch it.

## Verified Primary Receipts to Log (Inspect Each Directly First!)
1. **`Foundation-0/math0#453`** — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/MATH0_DOOR22_EXT_VISIBILITY_PR_SHIPPED_RECEIPT.md` (131 pure-Init Lean 4.37.1 theorems, `7/7 leanchecker --fresh RC=0`).
2. **`Moissanite-Labs/kernels#84`** — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door28_compute_multiplier_synthesis/KERNELS_DOOR28_M1MAX_PR_RECEIPT.md` + live RTX 3080 verdict `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door28_compute_multiplier_synthesis/gpu/STAGE1_VERDICT.json` (honest `KILL` on `z21_q` `0.974x`, live wins on `zorn_q` `2.140x` `21/21`, fused `CSp(1)` scan `33.2x`, `rank_bmm` `1.153x`).
3. **`Door 30` LIVE RTX 3080 5/5 PASS + `Moissanite-Labs/kernels` PR & `#84` Comment** — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door30_door26b_kalman_so3_triton/KERNELS_DOOR30_PR_AND_84_COMMENT_RECEIPT.md` + `gpu/STAGE1_VERDICT.json` (`100%` drift cut, `3.69x tok/s`, `4.48x tok/J`, `+95.1..96.4 pp` on `2T`, `83.04s`, `0 B` leak).
4. **`Foundation-0/math0#454`** — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door32_quantum_tcount_records/MATH0_DOOR32_TCOUNT_PR_RECEIPT.md` (8 verified original-width Clifford+T quantum circuit records on `meamy/feynman`, R4 3/3 PASS).
5. **`Foundation-0/quotient-lp-bounds#32`** — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door33_spherical_codes_dim22_23/QUOTIENT_LP_DOOR33_PR_RECEIPT.md` (80 distinct exact-rational spherical code improvements clearing Cohn's live 12-place table across dims 21-24, `2,824,408` pairs verified).
6. **`Door 31` (6 Verified qLDPC CSS Frontier Records)** — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door31_qldpc_challenge_records/DOOR31_QLDPC_CHALLENGE_RECORDS_REPORT.md` (and `QLDPC_PRS_SHIPPED_RECEIPT.md` if present by the time you read it).
7. **`Door 29` (651 Pure-Init Lean 4.37.1 Theorems)** — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door29_lean_door25_door21/receipts/`.
8. **`Door 34` (Rank-2 `ShtukaOf` Integral Comparison + Reversible Hall + 4D Ladder)** — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door34_rank2_shtukaof_overtake/DOOR34_RANK2_SHTUKAOF_OVERTAKE_REPORT.md`.

## Steps
1. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` with a clean dated section (`2026-12-29 Codex ULTRA Blitz Wave — Live RTX 3080, qLDPC, Spherical Codes, Clifford+T, Lean & ShtukaOf`) recording every verified PR URL, SHA, exact verdict (`PASS` / `KILL`), and artifact SHA-256.
2. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` cleanly to record the status of these active breakthroughs under the living LPI threads (never prematurely close parent threads!).
3. Run `aletheia audit-check` (if installed at `$HOME/.local/bin/aletheia`) on `AUDIT_LOG.md` (`--safety-max-file-bytes 33554432`, without `--include-host-hygiene` on `AUDIT_LOG.md` per SOP-11 tooling notes).
4. Check `Foundation-0/aletheia-corpus` sync script in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/` (e.g. `compile_aletheia_corpus.py` or `sync_aletheia_corpus.sh` — inspect how SOP-8 corpus sync is normally invoked in `expedition/`), run it cleanly (`3x -I --verify-only`, `0` secrets, `sha256sum -c SHA256SUMS`), and push ONLY if clean with zero conflicts & zero secrets!
5. Write a concise sync receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/WAVE_SYNC_DEC29_1730Z_RECEIPT.md`
