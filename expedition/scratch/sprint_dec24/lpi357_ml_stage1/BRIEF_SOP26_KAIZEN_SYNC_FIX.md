# SOP-26 Mechanical Fix Brief — kaizen_mechanical_sync.py & devin Paywall Routing

**STRICT H4 / ZERO LOCAL GPU / NO BLOATING AGENTS.md:** Zero Claude usage. Do NOT touch `chabi/`, `AGENTS.md`, or `SKILL.md`. Work carefully with backups and full verification.

## Context (flagged by kaizen-delta-26)
1. **`$HOME/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py`:**
   - Repeat bug 1: `EPISTEMIC_WEB_INDEX.md` (and/or RAG index) is rebuilt *after* `kaizen_delta_manifest.json` is written/hashed, causing the manifest SHA-256 (`2e00a19c0e`) to immediately disagree with the on-disk file (`6e4175d6d1`, 6 seconds later). Fix the execution order (or refresh the manifest hash entry for any index file rebuilt during the same sync run) so `kaizen_delta_manifest.json` hashes ALWAYS match on-disk files when `kaizen_mechanical_sync.py` exits!
   - Repeat bug 2: `[REDACTED_SECRET:private_org_ref]` is missing from the repo list monitored by `kaizen_mechanical_sync.py` (check where local `definition` checkout lives, e.g. under `[REDACTED_SECRET:unix_home_path]/Projects/` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/`, and include it cleanly if present on disk).
2. **`$HOME/.gemini/config/plugins/aletheia-research/data/model_pareto_db.json` (and `scripts/select_pareto_model.py` if relevant):**
   - `devin` CLI returned `rc=1: Error: Upgrade to Pro to access this model` for BOTH `fusion` and `swe-2-1`. Inspect `model_pareto_db.json` and `select_pareto_model.py` to see how unavailable/paywalled models are flagged, and mark `devin/fusion` and `devin/swe-2-1` (and any affected devin models) as paywall-gated / disabled for automatic selection until Pro is active, WITHOUT breaking JSON schema or `select_pareto_model.py` tests!
3. **Also inspect `K-11` warning noted by ledger seal:** `K-11 warning: recent portals P801–P807 lack convergence/braid receipt coverage.` Just report in the receipt why `epistemic_health_check.py` emitted that warning (DO NOT fake receipts — only report the exact check logic and file paths so we can address it honestly!).

## Verification
1. Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py --dry-run` (and confirm zero syntax warnings with `-W error`).
2. Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --help` and a quick sample query verifying `devin` paywalled models are not selected.
3. Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py` and verify `HEALTHY (alerts=0)`.
4. Run `agy plugin validate --strict $HOME/.gemini/config/plugins/aletheia-research` (if `agy` CLI is available) or verify Python syntax across modified plugin scripts.
5. Append a concise 2-line entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/KAIZEN_CHANGELOG.md` and write a `<=20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/SOP26_SYNC_FIX_RECEIPT.md`.
