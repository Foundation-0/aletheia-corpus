# LPI-160 SOP-26 Polish: Watermark Pre-Existing Surprise Backlog + Log Ledgers

## Context
`task-64412` already updated `references/RETRODICTIVE_RECURSIVE_WHY.md`, `rules/AGENTS.md` (`23,981 B < 24,000 B`), and `breakthrough_autopeel_check.py` (passing 18/18 regression tests and `agy plugin validate --strict`), then timed out before finishing the ledger entries and receipt.
Also, live hook output just revealed 54 pre-existing historical `*_receipt.txt` / old `scratch/` files firing 3-per-turn on every tool call while `subq-savant-1.4-free` is already auditing the historical corpus.

## Tasks (Keep Fast & Clean)
1. **Watermark Historical Surprise Backlog in `breakthrough_autopeel_check.py`:**
   - Add a clean default cutoff / baseline watermark for the **new** `__surprise` scan ONLY (e.g. `SURPRISE_BASELINE_UTC = "2026-12-19T04:00:00Z"`, or skip `*_receipt.txt` / files older than that baseline unless `--include-historical-surprises` is passed) so live PreInvocation hooks catch ALL current & future unexpected results (including `lpi159_neural_mediums` and anything new!) without flooding every turn with 50+ historical pre-LPI-160 receipts that `subq-savant` is already auditing.
   - Keep existing breakthrough checks and all 18 regression tests passing (update/add 1 test for the baseline watermark + `--include-historical-surprises`).
   - Run the regression test suite under `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare asserts) and `agy plugin validate --strict [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research`.
   - Verify `wc -c [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` `< 24000`.
2. **Finish Ledger Logging (`SOP-26` + `SOP-12`):**
   - Append `LPI-160` + `SOP-26` Systemic Fix (Option A applied & verified; Alternates B: hard `K-13` ledger closure gate, C: automated external adversarial Bedrock Prosecutor peer) into:
     * `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`
     * `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/KAIZEN_CHANGELOG.md`
3. **Write <= 20-line Receipt:**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi160_false_bedrock_audit/SUMMARY_SOP26_FIX.md` with exact modified files, `AGENTS.md` byte count, test counts/exit codes, and `agy plugin validate` status.
