# LPI-132 Routing Update Receipt — 2026-12-18 (~16:00 UTC)

## Scope
Finish LPI-132: fix stale pre-LPI-132 selftest assertions in `select_pareto_model.py`, verify routing, sync pricing matrix + credits log. DB (`model_pareto_db.json`, 45 active / 2 exhausted) was already updated by prior run; NOT modified in this run (mtime/size unchanged, verified).

## Findings (task 1)
- **Hermes Mistral:** live slug is `mistralai/mistral-5-flash` (+ `mistral-5-nano`); **no `mistral-5-mini` exists** in `nous_models_live.json`. DB `hermes/mistral-5-flash` arg matches live exactly.
- **OpenCode DeepSeek:** live `~deepseek/deepseek-flash-latest` aliases to `deepseek/deepseek-v4.1-flash-1214` (also `:tee` variant). Dated 1214 slug registered under `hermes/deepseek-v4.1-flash-1214`; `opencode-go/deepseek-v4.1-flash` keeps its undated Go slug (no separate 1214 Go slug live).

## Fixes (task 2) — 3 stale checks updated, not just C26
- **C26** rewritten to post-LPI-132 assertions: sol IN fast_engineering panel, terra LAST in rote_packaging + IN triage (three-tier routing), astra still absent from all three; NEW crisp checks: `vibe/mistral-large-4-0` P2 heavy (cost 16, frontier_reserve_only), `hermes/amazon-ergo-1.0` P2 heavy (cost 18), `commandcode/deepseek-v4-pro` NOT in default P2 heavy panel (frontier_open_problem/general/8), `claude/fable-5-2` **0 leaks** across all 20 tasks x frontier on/off under `--domain rl_ml`. Dropped obsolete pre-LPI-132 cost-ordering assertion (mistral-large-4-0 cost 3→16 invalidated it).
- **C06** (also stale, was failing): delta_audit no longer expects mistral-large-4-0 (now P2 + avoid_for delta_audit); expects hermes DS-flash-1017 + commandcode/inkling-2-mini off-peak, opencode-go/glm-5.3 peak; mistral-large-4-0 + ergo-1.0 added to frontier-exclusion list.
- **C12** (also stale, was failing): hardcoded `updated_ids == 2` for opencode-go → now derives expected count from DB id-prefix match (`opencode-go/` = 3 models after glm-5.3-flash added). Note: `cli` field is `opencode` for all; mark_status matches via id prefix.
- Note: prior run's "25/26, only C26 failing" was inaccurate — C06 and C12 were also failing on the updated DB (23/26 actual).

## Verification
- **Selftest 3x R4 parity:** `python3 -I -B`, `-I -O -B`, `-I -B -W error` → all **verdict=PASS (26/26 R5 controls), rc=0**.
- **Dry-runs:** `ext_worker_run.py --dry-run --cli hermes --model amazon/ergo-1.0` → `route=PASS h4=PASS`; `--cli vibe --model mistral-5-0-flash` → `route=PASS h4=PASS`.
- **Docs:** `scratch/CLI_PRICING_MASTER_MATRIX.md` += §5 LPI-132 sync table; `cartography/COMPUTE_CREDITS.md` += §55. `AGENTS.md` NOT touched.
- **`agy plugin validate --strict`:** Validation passed (1 skill, 4 rules, 6 hooks, 1 mcpServer).
- **`aletheia audit-check ... --safety-scan`:** status=PASS, 0 findings (leak/syntax/bare-assert/symlink/path all 0).

## Files changed
- `~/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py` (C06, C12, C26 blocks only)
- `~/Projects/expedition/scratch/CLI_PRICING_MASTER_MATRIX.md` (§5 appended)
- `~/Projects/expedition/cartography/COMPUTE_CREDITS.md` (§55 appended)
- This receipt. `$0.00` spend; no live model calls (dry-run only).
