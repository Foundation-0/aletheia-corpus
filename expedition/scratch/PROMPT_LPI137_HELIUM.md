# LPI-137: Retire Gemini Hydrogen (`gemini-4-hydrogen-*`) and Replace with Gemini Helium (`gemini-helium-*`)

User directive (2026-12-18): "gemini hydrogen is now retired and should never be used - replaced by helium."

Verified canonical swarm model IDs from `swarm{action:"models", all:true}`:
- **ACTIVE replacement IDs:** `gemini-helium-xhigh` (Gemini Helium XHigh), `gemini-helium-high`, `gemini-helium-medium`, `gemini-helium-low`
- **RETIRED / BANNED IDs:** `gemini-4-hydrogen-xhigh`, `gemini-4-hydrogen-high`, `gemini-4-hydrogen-medium`, `gemini-4-hydrogen-low` (NEVER recommend or spawn!)

Execute cleanly in <=15 turns:
1. Inventory all occurrences of `hydrogen` (case-insensitive) across:
   - `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/` (`rules/AGENTS.md`, `skills/aletheia-research/SKILL.md`, `QUICK_REFERENCE.md`, `data/model_pareto_db.json`, `scripts/select_pareto_model.py`, `profiles/*.md`, `references/*.md`, `tests/*.py`)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CLI_PRICING_MASTER_MATRIX.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/COMPUTE_CREDITS.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` & `PI_INBOX.jsonl`
2. Create timestamped backup directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/backups/lpi137-helium-migration-dec18/` and copy every file you plan to edit BEFORE editing.
3. Apply the migration carefully:
   - **`rules/AGENTS.md`**: Replace `gemini-4-hydrogen-xhigh` with `gemini-helium-xhigh` AND include `hydrogen` in the banned list (`0 3.8-flash/argon/hydrogen` or similar). **CRITICAL BYTE BUDGET**: `wc -c rules/AGENTS.md` MUST stay STRICTLY `< 24000` bytes! Check exact byte count before and after (`23966 B` currently — `gemini-4-hydrogen-xhigh` -> `gemini-helium-xhigh` saves 4 bytes!).
   - **`skills/aletheia-research/SKILL.md`**, `QUICK_REFERENCE.md`, `profiles/*.md`, `references/*.md`: Replace any live `gemini-4-hydrogen-*` recommendation/role assignment with `gemini-helium-xhigh` (or matching effort tier `gemini-helium-{low,medium,high,xhigh}`), and mark `gemini-4-hydrogen-*` retired/banned.
   - **`data/model_pareto_db.json`**:
     * Mark `gemini-4-hydrogen-*` entries as retired/banned (`status: "retired"`, `banned: true` / `retired_by: "gemini-helium-xhigh"` — follow the exact schema used for retired/banned models like `argon`/`3.8-flash` in `model_pareto_db.json`!).
     * Add/promote `gemini-helium-xhigh` (and `gemini-helium-high`/`medium`/`low` if schema tracks tiers) as the active routine swarm model replacing `gemini-4-hydrogen-xhigh`.
   - **`scripts/select_pareto_model.py`**:
     * Ensure `select_pareto_model.py` NEVER returns any `gemini-4-hydrogen*` model for ANY task class or fallback!
     * Add/update selftest assertions verifying: (a) `gemini-helium-xhigh` is selectable for routine swarm roles, (b) `gemini-4-hydrogen-*` is rejected/never returned across all task classes!
   - **`scratch/CLI_PRICING_MASTER_MATRIX.md`** & **`cartography/COMPUTE_CREDITS.md`**: Document `LPI-137` retirement of `gemini-4-hydrogen-*` -> `gemini-helium-{low,medium,high,xhigh}`.
   - **`cartography/PI_IDEAS_LEDGER.md`** & **`cartography/PI_INBOX.jsonl`**: Append `LPI-137` (`status: ACTIVE`, 2026-12-18) recording the retirement of Gemini Hydrogen and switch to Gemini Helium (`gemini-helium-xhigh`).
4. Run ALL verification gates in ONE batched command (`PYTHONDONTWRITEBYTECODE=1`):
   - `wc -c [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` (assert `< 24000`)
   - 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `python3 [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --selftest`
   - Run any existing test files in `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/tests/` that reference routing/hydrogen (`pytest` or `python3 -I -B`)
   - `agy plugin validate --strict [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research`
   - `[REDACTED_SECRET:unix_home_path]/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --safety-scan`
   - `rg -in 'hydrogen' [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/` -> verify EVERY remaining mention is strictly an explicit ban/retirement notice (ZERO live recommendations!).
   - Confirm `0` `__pycache__` directories created.
5. Write a compact <=25L receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LPI137_HELIUM_MIGRATION_RECEIPT.md` listing every updated file + SHA-256, `AGENTS.md` exact byte count, selftest counts & 3x R4 SHA-256, `agy plugin validate --strict` verdict, remaining `hydrogen` grep summary (bans only), and backup path.
