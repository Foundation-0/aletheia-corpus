# Brief: Seal Dec-25 Wave 2 (`LPI-350..353`) into Ledgers, Crystals & Secret-Scrubbed `aletheia-corpus` (`SOP-7`/`SOP-8`)

CPU-only. ZERO GPU usage. ZERO `git push`. ZERO `gh pr create`. DO NOT run `kaizen_mechanical_sync.py` (keep `compactions_since_savant_sweep` truthfully at `2/10`!).

## Verified Receipts to Seal (`T^0`)
Read concisely:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/fiber_unidentifiability/LPI350_PEEL_RECEIPT.md` & `LPI350_PRS_READY_RECEIPT.md` -> Shipped LIVE: `Foundation-0/math0#342` (`6d22b434`) & `Foundation-0/quotient-lp-bounds#30` (`2be009c8`).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_1337_dec25/PORTAL_1337_DEC25_RECEIPT.md` & `WEAVER_1337_DEC25_BRAID.md` -> 215 commits, 854 files, 48 result docs, 421 `.lean`, 9,881 `T^0` claims, 7/7 pillars braided (`9da0601b6855`), `U1..U3` `HOLD/PI_SIGNOFF`.
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/WEFT_AND_E1_STEIN_RECEIPT.md` -> Shipped LIVE: `Moissanite-Labs/weft#556` (`466c648`, `crystalspinor_v2_causal`); `SiliQuant E1` Stein `PARTIAL/HOLD` (`2/6`, scrambled null beat signed `3/6`).
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/LPI353_MODELS_AUDIT_RECEIPT.md`, `DORY2_V7_STAGE2_RECEIPT.md`, `DORY2_V7_STAGE2B_RECEIPT.md`, `QUANT_DORY_STAGE2B_PR_RECEIPT.md`, `INKLING2_S01_LIVE_RECEIPT.md` -> Shipped LIVE: `Moissanite-Labs/quant#218` (`c3599e3`, exact batched parallel rollback `0/288`, WY `2.66e-15`, `A3` `0` leak); `Inkling-2-Mini` `S-01` RTX 3080 live (`4.508` Python PPL vs `99.831` random / `105.445` magnitude in `5.315 GiB`, `6.84 tok/s` eager -> `KILL` on 10 tok/s gate, ready for `torch.compile`/Triton Stage 2).
5. Also note `Foundation-0/math0#341` (`7c81241`, EIM-1 lossless blog) is **MERGED** (`2026-12-25T20:35:12Z`).

## Mission (Batch via Python Scripts to Finish Fast!)
1. **Update Ledgers (`SOP-7`):**
   - `cartography/PI_IDEAS_LEDGER.md`: update `LPI-350..353` rows with all 4 live PR URLs (`math0#342`, `quotient-lp-bounds#30`, `weft#556`, `quant#218`), `E1` `PARTIAL/HOLD`, `1337` braid + `U1..U3` `HOLD/PI_SIGNOFF`, and `Dory-2.0` + `Inkling-2-Mini` live RTX 3080 verdicts (keep `LPI-350..353` `ALIVE` where follow-on work remains, e.g. `LPI-353` Gemma-4/Qwen4/Glimmer + Inkling compiled Stage 2; `LPI-351` pending PI sign-off on `U1..U3`).
   - `cartography/frontier_portals.md`: record Portal `1337isnot1337/solved-conjectures` Dec-25 delta (`5064a184 -> e0a95d72`) + `LPI-353` HF model inventory.
   - `cartography/UPSTREAM_PR_QUEUE.md`: record `U1`, `U2`, `U3` for `1337isnot1337/solved-conjectures` as `HOLD / AWAITING_PI_SIGNOFF`, plus our 4 shipped org PRs.
   - `cartography/EXPERIMENTATION_QUEUE.md`: update row statuses cleanly while strictly keeping open WIP `<= 25`!
   - `verification/AUDIT_LOG.md`: append concise seal entry with exact commit SHAs, PR URLs, oracle SHA-256s, and Law-4 verdicts (`PARTIAL/HOLD` for E1 Stein, `KILL` on speed gate for Inkling eager S-01 / Dory Stage-2B RTN).
   - `cartography/crystals/coordinator_crystal.md`: append compact verbatim equations & active pointers (`oneSidedQuotientLowerBound`, `S = A + K T (V^T - K^T A)`, `Inkling S-01 4.508 vs 99.831/105.445`, 4 shipped PRs) keeping `crystal_formula_check.py` `4/4 PASS`!
2. **Verify System Health:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py` and `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py` (confirm `HEALTHY` and `4/4 PASS`, `<= 25` WIP!).
3. **Compile & Verify `Foundation-0/aletheia-corpus` (`SOP-8`, LOCAL COMMIT ONLY — NO `git push`!):**
   - Run `compile_aletheia_corpus.py --include-torus` (check how `DEC25_WAVE_SEAL_AND_CORPUS_RECEIPT.md` invoked it!), run `3x -I --verify-only`, `sha256sum -c SHA256SUMS`, verify `SECRET_SCRUB_RECEIPT.json` has `0` live secrets, and commit on the existing `corpus/sync-2026-12-24-clean` branch inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` (NO `git push`!).
   - Also check that no scratch `.jsonl` file in the new delta exceeds 45 MB (GitHub soft limit!).
4. **Write Concise Receipt (`<=25 lines`)** at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DEC25_WAVE2_SEAL_RECEIPT.md` with exact corpus commit SHA, `3x --verify-only` & `sha256sum -c` & `SECRET_SCRUB_RECEIPT.json` status, `epistemic_health_check.py` & `crystal_formula_check.py` verdicts, and `compactions_since_savant_sweep` check (`2/10`).
