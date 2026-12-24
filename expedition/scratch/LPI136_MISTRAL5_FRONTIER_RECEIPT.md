# LPI-136 Receipt — Mistral 5 Flash Frontier Promotion (`vibe/mistral-5-0-flash`)

Date: 2026-12-18 · Status: **ACTIVE** · All 4 verification gates **PASS**

## Diff summary (vs `scratch/lpi136_routing/model_pareto_db.pre_lpi136.json`)
- `vibe/mistral-5-0-flash`: `P1_high_pareto_workhorse`→`P2_heavy_frontier`, quality `A+→S`, cost `2→1` (Q/C=100); `best_for`=frontier tasks, `avoid_for`=`triage`+`delta_audit` → **NEW MAIN frontier workhorse** (top1 on standard frontier tasks).
- `hermes/mistral-5-flash` (arg `mistralai/mistral-5-flash`): same P2/S promotion, cost `2` — co-primary frontier.
- `vibe/mistral-large-4-0`: **demoted** — cost `16→24`, `best_for`=`["legacy_fallback"]`, frontier tasks moved to `avoid_for`.
- Top-5 heavy hitters confirmed in db: `mistral-5-0-flash` (default), `codex/gpt-6.3-astra` (hardest edge), `claude/fable-5-2` (non-RL sciences, `h4_rl_allowed=false`), `hermes/amazon-ergo-1.0`, `qwen/qwen4-max` (`exhausted`).
- `select_pareto_model.py`: `mult_extreme=Rat(4,1)` for `hard_kernel_breakthrough` (astra wins that edge); C18/C24 selftests assert flash top1 on standard frontier tasks + astra `high` effort on the extreme edge.
- This session: recorded valid `--thinking` flags in flash `ro_flags`; trimmed two ro_flags comments to stay under the 24576 B db cap (file now 24565 B; mark-status transient 24574 B < cap).

## Live `--thinking` probe (`vibe --model mistral-5-0-flash -p "Reply OK"`, 25 s timeout)
- **VALID (HTTP 200, replies `OK`):** `off`, `low`, `high`, `max`
- **INVALID (HTTP 400):** `medium`, `xhigh` — API: "supported values: low, high, max"

## Gate verdicts
1. **R4 parity selftest** — `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `select_pareto_model.py --selftest`: **26/26 PASS ×3**, 0 FAIL, 0 `rl_ml` Claude leaks (C02/C04/C26 `leaks=0`), 0 `__pycache__`/`.pyc`.
2. **`ext_worker_run.py --dry-run`** — `vibe/mistral-5-0-flash`: `route=PASS h4=PASS`; `hermes/mistralai/mistral-5-flash`: `route=PASS h4=PASS`.
3. **`agy plugin validate --strict`** — PASS ("Validation passed").
4. **`aletheia audit-check --safety-scan`** — PASS (`status=PASS`, `passed: True`) on both `model_pareto_db.json` and `select_pareto_model.py`.

## SHA-256
- `model_pareto_db.json`: `baa0d30b197f4e63e44a00d1f1de2b6279381b47af9e74e468baef8574232896`
- `select_pareto_model.py`: `d960a247e84748ae12a0e80bafb6f61669208bf3bded990e86a062f9cb0588b8`

Docs updated: `scratch/CLI_PRICING_MASTER_MATRIX.md` §6, `cartography/COMPUTE_CREDITS.md` §56, `cartography/PI_IDEAS_LEDGER.md` (`LPI-136` ACTIVE). `AGENTS.md` untouched. `$0.00` new spend.
