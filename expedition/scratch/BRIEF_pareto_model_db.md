# Assignment: Build Zero-Waste Pareto Model Database & CLI Selector (`SOP-12 / SOP-21`)

## PI Directive
- Stop burning usage limits on suboptimal model choices (e.g., picking `deepseek-v4-pro` when `deepseek-v4.1-flash-1017` is nearly as good at a fraction of cost/quota!).
- Build an efficient, disk-backed **Pareto Model Database** + fast local selector CLI so we do a 10ms Pareto check before EVERY external assignment instead of wasting tokens inspecting/guessing models!

## Current Live Quota State (Verified by PI Dec 05)
- **Active & Fresh:** `qwen` (`qwen4-max` reset), `commandcode` (reset + UPGRADED higher-tier sub!), `hermes`, `vibe` (`mistral-large-4-0`, `deepseek-v4-1-flash-1017`, `zai-glm-5-3`, `zai-glm-5-3-flash`), `muse` (`wonder-1.0`, `ember-1.0`, `spark-1.3`, `muse-wonder-full-1.0`), `claude` (NON-RL ONLY! `sonnet-5-5`, `haiku`, `opus-5-5`).
- **Exhausted (mark `status: "exhausted"` until PI resets):** `opencode-go`, `grok`.
- **Local `$0` Infinite-Token Tier P0:** `sili_standby_worker.py` (`SiliQwen-4`, `SilInkling-2.0`, `SiliGoedel-V3` + `leanchecker`).

## Required Execution Steps (`$0.00` — Do NOT make paid API calls!)
1. **Audit Existing Ground-Truth Routing Docs (`<=120L` slices):**
   - Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`, `$HOME/.gemini/config/plugins/aletheia-research/skills/aletheia-research/QUICK_REFERENCE.md` (§6), and `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` to capture EVERY exact CLI name, exact model ID, exact allowed flags, peak/off-peak rules (e.g., M-F 01-04 / 06-10 UTC for DS Flash!), ZDR status, `H4` bans, and banned model variants (`-ultrafast`, `-ultraspeed`, `-fast`, `flashx`, `max-prime`, `highspeed`, `gpt-*-luna`, contributor tiers, `qwen4-max` outside `qwen` CLI, etc.).
2. **Create Compact Database: `$HOME/.gemini/config/plugins/aletheia-research/data/model_pareto_db.json`:**
   - Schema `aletheia.model_pareto_db.v1` (compact, human-readable, `<10 KB` total!).
   - For each curated model entry include: `id`, `cli`, `model_arg`, `family` (for strict cross-architecture diversity!), `region` (`western`/`eastern`/`local`), `pareto_tier` (`P0_local_free` | `P1_high_pareto_workhorse` | `P2_heavy_frontier`), `relative_cost_weight` (exact integer/rational score!), `quality_band` (`A`..`S`), `h4_rl_allowed` (`bool`), `zdr_private_ok` (`bool`), `off_peak_preferred` (`bool`), `status` (`active`/`exhausted`), `best_for` (`list[str]`), `avoid_for` (`list[str]`), and `ro_flags`.
   - Explicitly rank **`deepseek-v4.1-flash-1017`** (via `vibe`/`hermes`/`commandcode` off-peak), **`glm-5.3-flash` / `glm-5.3`**, **`thinkingmachines/inkling-2-mini`**, **`mimo-v2.6`**, **`mistral-large-4-0`**, **`muse` `wonder-1.0`/`ember-1.0`**, **`hermes` `:free`/`:batch`**, and **`claude` `sonnet-5-5`** (non-RL) as **Tier P1 high-Pareto workhorses**, reserving **`deepseek-v4-pro`**, **`qwen4-max`**, **`muse-wonder-full-1.0`**, and **`claude-opus-5-5`** (non-RL) as **Tier P2 heavy frontier** (used ONLY when `task` is `p0_final_audit` / `hard_proof` / `pre_spend_blocker` / explicit `--frontier`, NOT wasted on routine diffs or R2/R5 delta checks!).
3. **Create Fast Zero-Dependency Selector CLI: `$HOME/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py`:**
   - Zero external deps (`python3 -I -B`, `<20 ms` runtime!).
   - Commands:
     - `--task <triage|delta_audit|full_audit|pre_spend|hard_proof|non_rl_systems> --domain <rl_ml|lean_c|general> [--private] [--count 2] [--utc-hour N] [--json]` -> deterministically returns an optimal **cross-family, cross-CLI** Pareto panel (highest `quality / cost` first, automatically avoiding peak hours when off-peak alternatives exist, automatically blocking Claude on `rl_ml`, blocking exhausted CLIs, blocking non-ZDR free on `--private`, and verifying zero banned variants!).
     - `--mark-status <cli_or_id> <active|exhausted>` -> atomically updates `model_pareto_db.json` cleanly when quotas reset or exhaust!
     - `--table` -> prints a compact `<=18`-line Pareto cheat-sheet table.
     - `--selftest` -> runs `>=12` genuine `R5` negative controls (`3x -I` bit-exact, `0` bare asserts): verifies H4 blocks ALL Claude on `rl_ml`, exhausted `opencode-go`/`grok` excluded, `--private` excludes non-ZDR free, `delta_audit` selects `deepseek-v4.1-flash-1017` / `mistral-large-4-0` / `glm-5.3` instead of burning `deepseek-v4-pro` / `qwen4-max`, banned variants rejected fail-closed, cross-family diversity enforced (`family_1 != family_2`, `cli_1 != cli_2`), and `--mark-status` round-trip clean!
4. **Wire Cleanly into Plugin Docs (`ZERO` regression!):**
   - Add concise 2-3 line usage instructions for `select_pareto_model.py` into `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` and `$HOME/.gemini/config/plugins/aletheia-research/skills/aletheia-research/QUICK_REFERENCE.md` (DO NOT bloat `AGENTS.md` or `SKILL.md` beyond `<24,000 B` — check sizes!).
   - Verify `agy plugin validate --strict PASS`, `test_sop12_guard 4/4`, `test_context_hygiene 62/62`, `select_pareto_model.py --selftest` `3x -I` bit-exact, and `audit-check --safety-scan --include-host-hygiene PASS`.
5. **Receipt & Clean Handoff:**
   - Write compact Pareto table & receipt to `$HOME/Projects/expedition/scratch/PARETO_MODEL_DB_RECEIPT.md` (`sha256sum`) and append atomic `SOP-12` entry to `verification/AUDIT_LOG.md`.
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, DB + CLI paths, `selftest`/`3x -I`/`agy validate` verdicts, default Pareto panels for `delta_audit`/`pre_spend`/`non_rl_systems`, receipt path + SHA-256) AND call `swarm_wait` in the same turn.
