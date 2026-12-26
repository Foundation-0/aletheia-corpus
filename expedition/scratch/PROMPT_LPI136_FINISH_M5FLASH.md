# Task: Finish & Verify `LPI-136` Mistral 5 Flash Frontier Promotion (`vibe/mistral-5-0-flash`)

A prior `mistral-5-0-nano` worker already backed up `scratch/lpi136_routing/model_pareto_db.pre_lpi136.json` and edited `model_pareto_db.json` + `select_pareto_model.py` before hitting `turn_limit`.

## Fast Finish & Verification (<2 min!)
1. Inspect the diff between `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi136_routing/model_pareto_db.pre_lpi136.json` and `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/data/model_pareto_db.json`, and inspect recent edits to `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py`.
2. Ensure the exact `LPI-136` policy is cleanly enforced (DO NOT touch `AGENTS.md`!):
   - `vibe/mistral-5-0-flash` & `hermes/mistralai/mistral-5-flash` = **NEW MAIN FRONTIER PARETO WORKHORSE** (default frontier model replacing `vibe/mistral-large-4-0`).
   - Top-5 heavy hitters: `mistral-5-0-flash` (main Pareto default), `codex/gpt-6.3-astra` (absolute hardest edge), `claude/claude-fable-5-2` (extreme non-RL sciences, strict `H4` 0-Claude-on-RL), `hermes/amazon/ergo-1.0`, `qwen/qwen4-max` (currently `exhausted`).
   - `vibe/mistral-large-4-0` demoted behind `vibe/mistral-5-0-flash`.
   - Test whether `vibe --model mistral-5-0-flash --thinking high -p "Reply OK"` works (timeout 25s) and record valid `--thinking` flags (`off`/`low`/`high` vs `medium` HTTP 400) in `model_pareto_db.json`.
3. Update (if not already done):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CLI_PRICING_MASTER_MATRIX.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/COMPUTE_CREDITS.md` (§56 `LPI-136`)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (`LPI-136` `ACTIVE`)
4. Run ALL 4 verification gates and fix any failure immediately:
   - 3x R4 parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) on `select_pareto_model.py --selftest` (ALL PASS, 0 `rl_ml` Claude leaks, 0 `__pycache__`!).
   - `ext_worker_run.py --dry-run` on `vibe/mistral-5-0-flash` and `hermes/mistralai/mistral-5-flash` (`route=PASS h4=PASS`).
   - `agy plugin validate --strict` (PASS).
   - `aletheia audit-check --safety-scan` on `model_pareto_db.json` and `select_pareto_model.py` (PASS).
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LPI136_MISTRAL5_FRONTIER_RECEIPT.md` (`<=35` lines) with diff summary, valid `--thinking` flags, all 4 gate verdicts, and SHA-256 of `model_pareto_db.json` and `select_pareto_model.py`.
