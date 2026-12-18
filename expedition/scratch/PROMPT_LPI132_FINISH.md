# Finish LPI-132 Routing Update (C26 Selftest Fix + Pricing Matrix & Credits Sync)

The prior run already fetched `nous_models_live.json` and updated `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/data/model_pareto_db.json` (45 active, 2 exhausted).
25/26 selftests in `select_pareto_model.py` already PASS; ONLY `C26_codex_three_tier_routing` failed (`sol_in_fe=True terra_last_rote=codex/gpt-6.1-terra terra_in_triage=True fable_ok=True`) because `C26` still checks the pre-LPI-132 assertions!

## Tasks (Fast, ~2-3 min)
1. Inspect `C26_codex_three_tier_routing` in `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py` (use `rg -n C26` + targeted slice). Also verify whether `hermes` has `mistralai/mistral-5-mini` vs `mistralai/mistral-5-flash` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi132_routing/nous_models_live.json` (and whether `opencode` has a `deepseek-v4.1-flash-1214` slug or if `opencode-go/deepseek-v4.1-flash` already aliases 1214).
2. Fix `C26` (and add a crisp check confirming `vibe/mistral-large-4-0` is P2 heavy, `hermes/amazon-ergo-1.0` is P2 heavy, `commandcode/deepseek-v4-pro` is NOT in default P2 heavy panel, and `claude/fable-5-2` has 0 leaks under `--domain rl_ml`).
3. Run 3x R4 parity selftest (`-I -B`, `-I -O -B`, `-I -B -W error`) on `select_pareto_model.py --selftest` -> MUST be 100% PASS!
4. Run `ext_worker_run.py --dry-run` on `--cli hermes --model amazon/ergo-1.0` and `--cli vibe --model mistral-5-0-flash` -> confirm `route=PASS h4=PASS`.
5. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CLI_PRICING_MASTER_MATRIX.md` and append a brief §55 to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/COMPUTE_CREDITS.md` summarizing `LPI-132`. Do NOT touch `AGENTS.md`.
6. Run `agy plugin validate --strict [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research` and `aletheia audit-check [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --safety-scan`.
7. Write concise receipt (`<=28 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LPI132_ROUTING_RECEIPT.md`.
