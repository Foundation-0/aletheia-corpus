# Task: Execute `LPI-136` — Promote `mistral-5-0-flash` to Main Frontier Pareto Workhorse (`vibe/mistral-5-0-nano`)

The PI just upgraded Mistral 5 Flash to our **new MAIN frontier Pareto workhorse**, replacing `mistral-large-4-0`!

## Exact Policy (`LPI-136` — Apply Everywhere Consistently)
1. **Heavy-Hitter Top-5 Frontier Roster:**
   - **Primary Default Frontier Workhorse (new Pareto frontier):** `vibe/mistral-5-0-flash` (and `hermes/mistralai/mistral-5-flash`). Nearly Astra-level capability with far better usage/speed — default frontier model for heavy research, math, proofs, physics, audits, and engineering UNLESS we are pushing the absolute hardest edge!
   - **Extreme Hardest-Edge Frontier:** `codex/gpt-6.3-astra` (slightly smarter when truly pushing the absolute edge of what is possible — reserve for hardest unsolved frontier strikes!).
   - **Extreme Frontier Non-RL Sciences:** `claude/claude-fable-5-2` (strictly `H4` compliant: ZERO Claude on RL/ML/quant/inference/WSP; sparing usage; bio/physics/materials).
   - **Hermes Frontier:** `hermes/amazon/ergo-1.0`.
   - **Qwen Frontier:** `qwen/qwen4-max` (currently `exhausted` until weekly reset; stays in top-5 frontier tier).
2. **Demote `vibe/mistral-large-4-0`:** Superseded by `vibe/mistral-5-0-flash` (drop from primary frontier slot to secondary/legacy fallback — keep valid in DB so existing scripts don't break, just lower priority/tier behind `mistral-5-0-flash`).
3. **Keep `vibe/mistral-5-0-nano` & `hermes/mistralai/mistral-5-nano`** as top fast bulk/chore models.
4. **Probe Vibe `--thinking` values on `mistral-5-0-flash`:** Check `vibe --help` or run a 1-token trivial probe (e.g. `vibe --model mistral-5-0-flash --thinking high -p "Reply OK"` with timeout 30s) to verify whether `--thinking high` is supported (we already know `medium` gives HTTP 400 and `low` works!). Document the exact valid `--thinking` flags in `model_pareto_db.json` notes!

## Files to Update & Verify (DO NOT touch `AGENTS.md` — only 34 B headroom!)
1. Back up `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/data/model_pareto_db.json` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi136_routing/model_pareto_db.pre_lpi136.json`.
2. Update `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/data/model_pareto_db.json` cleanly (preserve valid JSON, keep `H4` 0-Claude-on-RL invariants, promote `vibe/mistral-5-0-flash` and `hermes/mistralai/mistral-5-flash` to primary frontier workhorse tier, demote `vibe/mistral-large-4-0`).
3. Update `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py` (update selection logic & selftests so `vibe/mistral-5-0-flash` wins standard frontier tasks and `codex/gpt-6.3-astra` is reserved for extreme-edge frontier, while `H4` blocks ALL Claude on RL/ML!).
4. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CLI_PRICING_MASTER_MATRIX.md` (§5 or new §6), `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/COMPUTE_CREDITS.md` (add §56 `LPI-136`), and add `LPI-136` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (`ACTIVE`).
5. **Verify ALL 4 Gates:**
   - 3x R4 parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) on `select_pareto_model.py --selftest` (ALL PASS, 0 `rl_ml` Claude leaks, 0 `__pycache__`!).
   - `ext_worker_run.py --dry-run` on `vibe/mistral-5-0-flash` and `hermes/mistralai/mistral-5-flash` (`route=PASS h4=PASS`).
   - `agy plugin validate --strict` (PASS).
   - `aletheia audit-check --safety-scan` on modified plugin files (PASS).
6. Write concise receipt (`<=35` lines!) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LPI136_MISTRAL5_FRONTIER_RECEIPT.md` with exact diff summary, valid `--thinking` flags for `mistral-5-0-flash`, all 4 gate verdicts, and SHA-256 of updated `model_pareto_db.json` and `select_pareto_model.py`.
