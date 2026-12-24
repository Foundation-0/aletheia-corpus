# Brief: Switch `hermes` CLI Routing to Nous Portal (NOT OpenRouter) — `LPI-316`

**Engine:** `commandcode / tencent/hy4.1-flash`
**Directive (PI):** "`hermes` should use `nous` portal not `openrouter`."
**Security:** NEVER print, log, or leak any API key, token, or secret from `~/.hermes/` or environment variables.

## 1. Audit & Inspect First
1. Check `hermes --help`, `hermes model` / `hermes config` / `~/.hermes/config.yaml` (inspect provider keys/names ONLY — mask/omit any secret values!).
2. Grep for `hermes` and `openrouter` across:
   - `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`
   - `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py`
   - `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/data/model_pareto_db.json`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CLI_PRICING_MASTER_MATRIX.md`
   - `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/QUICK_REFERENCE.md` (if it references hermes openrouter)
   - NOTE: Do NOT edit `rules/AGENTS.md` (strictly `< 24,000 B` headroom = 6 B; leave `AGENTS.md` untouched!).

## 2. Clean Switch to Nous Portal (`--provider nous`)
1. Verify what provider name `hermes` expects for Nous Portal (e.g., `--provider nous` or default `nous` in `~/.hermes/config.yaml`) and what models are live on Nous Portal (e.g., check `hermes model` list or live 1-token smoke test!).
2. Update `ext_worker_run.py` (backup first to `~/.cache/aletheia-kaizen/backups/lpi316-hermes-nous/`), `select_pareto_model.py`, `data/model_pareto_db.json`, and `CLI_PRICING_MASTER_MATRIX.md` so that:
   - `hermes` defaults to **Nous Portal** (`--provider nous`) and **NEVER** passes `--provider openrouter` by default or routes `openrouter` models through `hermes`!
   - Remove/deprecate any `openrouter` `:free` defaults under `hermes` in `model_pareto_db.json` / `select_pareto_model.py` and list the verified live Nous Portal models cleanly (preserving `commandcode` `tencent/hy4.1-flash` as P1 fast/low-cost!).
   - Keep `ext_worker_run.py` self-tests / syntax checks (`python3 -I -B -m py_compile` + `agy plugin validate --strict "$HOME/.gemini/config/plugins/aletheia-research"`) 100% PASS!
3. Run a **real live smoke test** invoking `ext_worker_run.py --cli hermes ...` (1 short non-sensitive prompt, e.g. `"Reply with OK and the sum 17+25."`) proving `hermes` runs via **Nous Portal** (`rc=0`, verified provider = Nous, NOT OpenRouter!).
   - If Nous Portal requires auth/login or returns a specific error or model list, report the exact sanitized error/status honestly — NEVER bypass any auth check!

## 3. Deliverable Receipt
Write a `<=25L` receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/HERMES_NOUS_MIGRATION_RECEIPT.md`
with exact edited files + SHA-256 hashes, live Nous Portal smoke test verdict + available Nous models, `agy plugin validate --strict` RC, and zero leaked secrets.
