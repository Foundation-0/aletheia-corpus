# W14-B · Disk-Backed Ledger + `Foundation-0/aletheia-corpus` Sync (`SOP-8` / `SOP-12`, `codex/gpt-6.1-terra`)

## Mission (`SOP-7`, `SOP-8`, `SOP-12`)
Sync all completed milestones from `W11-A` through `W14-ORG` into the disk-backed ledgers in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` AND run the secret-scrubbed `Foundation-0/aletheia-corpus` sync (`SOP-8`).

## Source Receipts to Record (Read ONLY these compact receipts!)
1. `scratch/lpi206_ml_campaign/RECEIPT_W12B_GLIMMER_PUBLIC.md` — `https://huggingface.co/ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral` LIVE PUBLIC (`bc6a33f67791`, `36/36` `SHA256SUMS`, bit-identical upstream tokenizer, linked on `Moissanite-Labs/siliglimmer#1`).
2. `scratch/lpi206_ml_campaign/RECEIPT_W12C_LXE_PR_LIVE.md` — `https://github.com/lxe/inference-optimization/pull/25` LIVE (`c6bb7e4dc8a9`, `hA16BG128` + `siliglimmer-cathedral-v1`, `7/7` tests PASS).
3. `scratch/lpi206_ml_campaign/RECEIPT_W14_ORG_TRANSVERSE_PR.md` — `https://github.com/Moissanite-Labs/transverse-interp/pull/35` LIVE (`a5b6befb9828`, `12/12` R4 ×3 PASS, `0` bare asserts, `0` leaks).
4. `scratch/lpi206_ml_campaign/RECEIPT_W11A.md` (Peel 4, `3/3 R4` PASS), `scratch/lpi206_ml_campaign/RECEIPT_W12A.md` (Peel 5, `3/3 R4` PASS), `scratch/lpi206_ml_campaign/RECEIPT_W13A.md` (Peel 6, `3/3 R4` PASS, SHA `4b348cdd1f4c84bf6581ef16253bc2a28e76ccd0358657a47331d53aac4e5f54`).
5. `scratch/lpi206_ml_campaign/RECEIPT_W13B_MODDED_NANOGPT.md` & `scratch/lpi206_ml_campaign/RECEIPT_W13D_PRIME_INTELLECT.md` (speedrun portals + `E1`/`E2`/`E5` `ReLU²` `(c, c⁻²)` gauge ↔ Dyadic Cathedral bridge).
6. `scratch/lpi206_ml_campaign/RECEIPT_W12D_MOISSANITE_LXE.md` & `scratch/lpi206_ml_campaign/LXE_BATCH_2_3_4_MERGE_AND_POST_PLAN.md` (Batches 2–4 awaiting team merges).
7. `scratch/portal_watch/LATEST_DELTA_SUMMARY.md` (`LPI-140` watcher iter 14, `0` collisions).

## Exact Updates Required
1. **`cartography/PI_IDEAS_LEDGER.md`:** Update `LPI-206`..`LPI-215` status entries cleanly with exact URLs, SHAs, `3/3 R4` verdicts, and open `W14-A` Peel 7 / `E1`/`E5` `ReLU²` gauge follow-ups.
2. **`cartography/EXPERIMENTATION_QUEUE.md`:** Mark completed `W11-A`–`W14-ORG` rows closed/archived and add `W14-A` (Peel 7 `∥W_U` vs `⊥W_U` + `Q +7` inversion) and `W14-C` (`ReLU²` `(c, c⁻²)` gauge ↔ Dyadic Cathedral), strictly preserving the **`<=25` open WIP cap**!
3. **`cartography/UPSTREAM_PR_QUEUE.md`:** Ensure `lxe#25` (`OPEN`), `Moissanite-Labs/transverse-interp#35` (`OPEN`), and Batches 2–4 (`AWAITING_TEAM_MERGE`) are accurately recorded.
4. **`cartography/frontier_portals.md`:** Record `kellerjordan/modded-nanogpt` + Epoch AI speedrun CSV, Prime Intellect NanoGPT speedrun, and `LPI-140` iter 14 delta watermark cleanly.
5. **`verification/AUDIT_LOG.md`:** Append clean, verified `AUDIT` entries for `W11-A`, `W12-A`, `W13-A` (`3/3 R4`), `W12-B` (public Glimmer), `W12-C` (`lxe#25`), `W14-ORG` (`transverse-interp#35`), and `W13-B`/`W13-D` portals (including SHA-256 preregistration for `W14-A` Peel 7 `PROMPT_W14A_PEEL7_UNEMBED_SCALPEL_AND_Q_INVERSION.md`!).
6. **Verify hygiene:**
   - Run `$HOME/.local/bin/aletheia audit-check` on modified ledgers (`--safety-max-file-bytes 33554432` on `AUDIT_LOG.md`; remember NO `--include-host-hygiene` on `AUDIT_LOG.md` `L5496`), confirm `RC=0` and `0` secrets/leaks.
7. **Run `SOP-8` `Foundation-0/aletheia-corpus` sync** using the existing corpus compiler script in `expedition/` (check `scripts/` or `publish/aletheia-corpus/` for the exact compiler invocation — run `3x -I --verify-only`, `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` `0` secrets, commit with `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, and push cleanly if no conflicts — if push fails due to sandbox/remote divergence, report honestly and DO NOT force-push!).

## Deliverable
Write `scratch/lpi206_ml_campaign/RECEIPT_W14B_LEDGER_CORPUS_SYNC.md` (`<=22` lines): exact updated files + SHAs, WIP cap count (`<=25`), `audit-check` RC, and `aletheia-corpus` compiler/scrub/SHA256/push receipt.
