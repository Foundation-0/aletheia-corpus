# SOP-7 Ledger Update + SOP-8 `aletheia-corpus` Sync (Wave Dec 30 08:50Z)

## Objective
Update the expedition disk-backed ledgers (`SOP-7` / `SOP-12`) and run the secret-scrubbed `Foundation-0/aletheia-corpus` sync (`SOP-8`) for the latest verified shipments and active breakthroughs.

Work inside `$HOME/Projects/expedition`. Pure CPU only; do NOT touch GPU, Lean, or any running worker directories except read-only inspection of the receipt files listed below.

## Authoritative Receipts to Record (Read These Exact Files First)
1. **`Foundation-0/physics0#38` (SHIPPED LIVE, Lean 4.37.1 + Double-Family `AUDIT_PASS`):**
   `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/hubbard_halffilled_u8_n1_sos/OPUS19_PHYSICS0_SHIP_RECEIPT.md`
2. **`Foundation-0/continuum#106` & `#102` Third-Bounce Ping-Pong (SHIPPED LIVE):**
   `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus20_continuum102_third_bounce/OPUS20_CONTINUUM_PINGPONG_RECEIPT.md`
3. **`Moissanite-Labs/weft-loom#94` (`ASTRA-16-GPU` SHIPPED LIVE):**
   `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra16_gpu_promotion/ASTRA16_WEFT_PR_SHIP_RECEIPT.md`
4. **`OPUS-21` 2D Hubbard Mott Curve $U \in [0, 12]$ (COMPLETE, `IN_BLINDED_AUDIT` — do NOT mark `AUDIT_PASS` yet):**
   `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hubbard_halffilled_mott_curve/OPUS21_MOTT_CURVE_REPORT.md`
5. **`ASTRA-17` Real Grothendieck Constants $K_G(4..8)$ (COMPLETE, `IN_BLINDED_AUDIT` — do NOT mark `AUDIT_PASS` yet):**
   `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/grothendieck_kg_frontier/ASTRA17_GROTHENDIECK_REPORT.md`

## Step-by-Step Tasks
1. **Update `cartography/PI_IDEAS_LEDGER.md`:** Append/update concise entries recording the 3 live PRs (`physics0#38`, `continuum#106`/`#102`, `weft-loom#94`) and the 2 active discoveries currently in cross-family blinded audit (`OPUS-21` Mott curve, `ASTRA-17` Grothendieck $K_G(4..8)$), preserving all existing threads intact.
2. **Update `cartography/EXPERIMENTATION_QUEUE.md` (CRITICAL `<= 25` OPEN WIP CAP!):**
   - Check the current count of open rows in `EXPERIMENTATION_QUEUE.md`.
   - Move/archive completed & shipped rows (`physics0#38`, `continuum#106`, `weft-loom#94`, and any other already-shipped stale rows) to the closed/completed archive section so open WIP is strictly `<= 25` (prefer `<= 20`).
   - Add/update active rows for `OPUS-21` (blinded audit by `ASTRA-19`), `ASTRA-17` (blinded audit by `OPUS-22`), `ASTRA-18-GPU` (Triton 3.9.0 + LFM3-1.7B graph router), and pending `OPUS-8` (`CssCerts.lean` waiting for GPU idle).
3. **Append to `verification/AUDIT_LOG.md`:**
   - Log the exact commits, PR URLs, `3x R4` SHA-256 digests, mutation kill counts, and `apros 0/0` status for the 3 live PRs (`physics0#38`, `continuum#106`, `weft-loom#94`).
   - Log SHA-256 preregistration / pre-audit hashes for `OPUS-21` and `ASTRA-17` clearly tagged `IN_BLINDED_AUDIT` (honest Law-4 accounting!).
4. **Run `aletheia audit-check` on modified files** (remember: pass 1 path at a time, `--safety-max-file-bytes 33554432` on `AUDIT_LOG.md`, skip `--include-host-hygiene` on `AUDIT_LOG.md`).
5. **Run SOP-8 `Foundation-0/aletheia-corpus` Sync:**
   - Inspect `$HOME/Projects/expedition/scripts/` or `$HOME/Projects/expedition/publish/aletheia-corpus/` to locate the exact secret-scrubbed corpus compiler script used in prior waves (check `git log -n 3` inside `$HOME/Projects/expedition/publish/aletheia-corpus/`).
   - Run the compiler, verify `3x -I --verify-only`, verify `sha256sum -c SHA256SUMS`, verify `SECRET_SCRUB_RECEIPT.json` has `0` secrets and `0` git conflicts.
   - Commit and push to `Foundation-0/aletheia-corpus` ONLY if all checks pass cleanly (0 secrets, 0 conflicts). If any issue occurs, report it honestly without forcing a push.

## Deliverable
Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/sync_dec30_0850z/SOP7_SOP8_SYNC_RECEIPT.md` (`<= 40` lines) summarizing:
- Exact line/row counts (`EXPERIMENTATION_QUEUE.md` open WIP count),
- `AUDIT_LOG.md` & ledger update status,
- `aletheia-corpus` commit SHA (if pushed), `SECRET_SCRUB_RECEIPT.json` secret count, `SHA256SUMS` pass count, and any warnings.
