# LPI-132 Refined CLI Catalog Discovery & Pareto DB Update

Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi132_routing/`. Create the directory if needed.

## PI Directive (`LPI-132`, 2026-12-18)
Update `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/data/model_pareto_db.json`, `scripts/select_pareto_model.py`, `scripts/ext_worker_run.py` (only if routing guard needs updating for new models — check carefully!), `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CLI_PRICING_MASTER_MATRIX.md`, and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/COMPUTE_CREDITS.md` to implement:

1. **Discover exact live model slugs (READ-ONLY metadata/list commands only — ZERO paid LLM completions!):**
   - Check `hermes` catalog (e.g., `hermes model --list` / Nous API `/v1/models` if public/config key available / `hermes config`) for exact slugs of:
     * **Mistral Mini 5** & **Mistral Nano 5** (discounted fast/bulk models on Hermes)
     * **DeepSeek 4.1 Flash `1214`** (newest/best DeepSeek flash)
     * **Tencent Hy4** (mid-level research model — distinct from `hy4-flash:free`)
     * **Amazon Ergo** (strong frontier model on Hermes)
     * Also fix our earlier catch: confirm exact Nous provider-prefixed slug for `hermes/deepseek-v4.1-flash-1017` (we hit HTTP 404 without prefix!) so every Hermes entry in `model_pareto_db.json` uses a working exact slug!
   - Check `opencode models` / local opencode config for exact slugs of **`deepseek-v4.1-flash` (`1214` if distinct)**, **`glm-5.3-flash`**, and **`glm-5.3`** (both `opencode-go/*` and `opencode/*`).
   - Check `vibe` config/models (`vibe --help`, `~/.config/vibe/` or `~/.vibe/`) for exact slugs of **`mistral-large-4-0`**, **Mistral 5 Mini**, and **Mistral 5 Nano**.

2. **Apply `LPI-132` Routing Hierarchy in `data/model_pareto_db.json`:**
   - **CommandCode (`commandcode`):** Restrict to **lightweight models ONLY** (lowest limits; de-prioritize / mark `commandcode/deepseek-v4-pro` as `avoid_for` / high-cost overflow or remove from default P2 heavy panel so it does NOT burn CommandCode limits!).
   - **Mistral Vibe (`vibe`):** Promote **`vibe/mistral-large-4-0`** to **Tier P2 #4 Heavy Frontier** (right after #1 `codex/gpt-6.3-astra`, #2 `claude/fable-5-2` [non-RL sciences], #3 `qwen/qwen4-max` — replacing `commandcode/deepseek-v4-pro` as #4 heavy because it is larger, smarter, and on our 2x Pro plan!). Also add **Mistral 5 Mini** and **Mistral 5 Nano** as P1 fast/bulk on `vibe` (and `hermes`) using their exact discovered slugs!
   - **OpenCode (`opencode`):** Primary workhorse for `opencode-go/glm-5.3`, `opencode-go/glm-5.3-flash`, and `opencode-go/deepseek-v4.1-flash` (plus `1214` if distinct) and free `opencode/subq-savant-1.4-free`.
   - **Hermes (`hermes`):** Push a bit more! Add exact discovered slugs for **`amazon/ergo`** (P2 frontier — diverse catalog!), **`tencent/hy4`** (P1 mid-level research), **`deepseek-v4.1-flash-1214`** (P1), and **`mistral-mini-5` / `mistral-nano-5`** (P1 fast discounted bulk). Keep `H4` (`h4_rl_allowed=false`) intact on all Claude models!
   - Keep `qwen/qwen4-max` status as `exhausted` (weekly credits hit 2026-12-18).

3. **Verify Everything Cleanly (`3x` R4 Parity + Plugin Strict Validation):**
   - Backup `model_pareto_db.json` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi132_routing/model_pareto_db.pre_lpi132.json` before editing.
   - Update `select_pareto_model.py` selftest cases if needed and run `3x` R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `select_pareto_model.py --selftest`.
   - Verify `--table`, `--task frontier_open_problem --frontier --count 5 --utc-hour 15 --utc-weekday fri`, `--task frontier_open_problem --domain rl_ml --frontier --count 4` (`0` Claude leaks!), and `--task fast_engineering --count 5 --utc-hour 15 --utc-weekday fri`.
   - Run `ext_worker_run.py --dry-run` on at least one newly registered Hermes slug and one Vibe Mistral 5 Mini/Nano slug to verify `route=PASS h4=PASS`!
   - Run `agy plugin validate --strict [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research` and `aletheia audit-check` on any modified `.py` script. Do NOT touch `AGENTS.md` (only 34 B headroom!).

## Required Output
Write a crisp receipt (`<=30 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LPI132_ROUTING_RECEIPT.md` listing all exact confirmed slugs (Hermes, OpenCode, Vibe), exact Pareto DB ranking changes, dry-run checks, and all RC=0 verification results.
