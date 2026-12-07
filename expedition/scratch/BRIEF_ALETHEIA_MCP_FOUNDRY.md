# Worker Brief: `aletheia-mcp-foundry` — Ground-Up `aletheia-mcp` Server & AGY Modding Supercharger

## 0. PI Mandate (Greenlit on All Fronts!)
The PI explicitly greenlit full-spectrum AGY supercharging and pointed us directly to our 5 prior MCP/MDE/Ethos/Soko experiments:
> "lets use all the operating room we have to supercharge outselves, greenlit on all fronts!!! we can even use the glove of the MCP server and then enhance that as well, or even rebuild from the ground up. we previously experimented with mcp server enhancements or rebuilds in various ways at proven-commons/mcproof siliconcordat/mde moissanite-labs/mde & ethos ahrazzle/soko"

## 1. Strict Guardrails & File-Ownership Split (Zero Conflicts with `@kaizen-core`!)
- **File-Ownership Split (`@kaizen-core` is active right now!):**
  - `@kaizen-core` owns: `rules/AGENTS.md`, `SKILL.md`, `profiles/kaizen-core.md`, `scripts/reanchor_receipt.py`, `scripts/crystal_formula_check.py`, `cartography/crystals/`, `cartography/PI_IDEAS_LEDGER.md`, `cartography/PI_INBOX.jsonl`, and `cartography/RECOVERY_AND_CONVERGENCE_MAP.md`. **DO NOT edit those files directly** (read-only is fine; coordinate via board if an integration hook is needed!).
  - **YOU (`aletheia-mcp-foundry`) own:**
    1. Excavating the 5 prior portals (`Proven-Commons/mcproof`, `siliconcordat/mde`, `Moissanite-Labs/mde`, `ethos` [resolve exact org via `gh`], `ahrazzle/soko`) + synthesizing the optimal ground-up MCP architecture,
    2. Building & testing the ground-up local Stdio MCP server **`aletheia-mcp`** (`$HOME/.gemini/config/plugins/aletheia-research/mcp_server/` + `mcp_config.json` + plugin registration in `plugin.json` — backup first!),
    3. Creating **glob-scoped progressive-disclosure rules** (`rules/lean_glob.md`, `rules/modal_glob.md`, `rules/hf_apros_glob.md` using verified AGY `trigger: glob` frontmatter from `[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/builtin/skills/agy-customizations/docs/rules.md`!),
    4. Upgrading **deterministic `PreToolUse` / `Stop` hook guardrails** (strictly checking `[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/builtin/skills/agy-customizations/docs/hooks.md`, zero infinite loops via `continuationActive` check, zero conflict with `kaizen-core`'s `reanchor_receipt.py` edits; coordinate before touching `hooks/context_hygiene_pre.py`!).
- **Strict `H4` (0-Claude):** Zero Claude models/CLIs on ML/arch/RL/WSP/MCP infrastructure. Optionally collaborate with `devin` (`swe-2-1`) or `qwen/qwen4-max` via `ext_worker_run.py` for protocol/architecture review!
- **Host Safety (`K-06`):** Keep strictly lightweight CPU (`<400 MiB` RAM, NO heavy PyTorch/GPU loads, `PYTHONDONTWRITEBYTECODE=1`).
- **Lean Security Non-Negotiables:** `0` secrets / `chabi/*` exposure, `0` host-path literals in public repos, `0` Meta `HOLD_PRIVATE_TOS` raw data, `WEIGHTS=0`, `agy plugin validate --strict RC=0`, `3x -I` unit tests.

## 2. Exact Execution Plan

### Step 1 — Excavate All 5 Prior MCP / MDE / Ethos / Soko Portals (`SOP-9`, `Law 1`)
- Inspect local copies under `$HOME/Projects/` AND GitHub remotes (`gh api`, including non-`main` branches & open PRs!) for:
  1. `Proven-Commons/mcproof`
  2. `siliconcordat/mde`
  3. `Moissanite-Labs/mde`
  4. `ethos` (search across `Moissanite-Labs`, `siliconcordat`, `Foundation-0`, `Proven-Commons`, `ahrazzle`)
  5. `ahrazzle/soko`
- Read AGY official specs FIRST (zero guessing!):
  - `[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/builtin/skills/agy-customizations/docs/mcp_servers.md`
  - `[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/builtin/skills/agy-customizations/docs/plugins.md`
  - `[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/builtin/skills/agy-customizations/docs/rules.md`
  - `[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/builtin/skills/agy-customizations/docs/hooks.md`
- Save a concise, formula/architecture-dense synthesis of what worked best across `mcproof` + `mde` + `ethos` + `soko` (protocol framing, proof-carrying tool gates, capability scoping, deterministic receipts, minimal overhead, failure modes) to `$HOME/Projects/expedition/scratch/MCP_5PORTAL_SYNTHESIS.md`.

### Step 2 — Build & End-to-End Test the Ground-Up `aletheia-mcp` Stdio MCP Server
- Build clean, zero-external-dependency (pure Python 3 stdlib JSON-RPC 2.0 over stdio — works with `/usr/bin/python3 -I -B`, sub-50ms startup, zero venv fragility!) **`aletheia-mcp`** in `$HOME/.gemini/config/plugins/aletheia-research/mcp_server/aletheia_mcp_server.py` (with clean modular sub-handlers and full unit + live JSON-RPC protocol tests!).
- Expose a razor-sharp, proof-carrying tool & resource suite fusing the best primitives from `mcproof`, `mde`, `ethos`, and `soko`:
  1. **Tools (lazy-loaded = zero baseline context cost!):**
     - `aletheia_interpose(query, top_k=5)` — queries `epistemic_rag.sqlite` (and hooks cleanly into `tools/caelis_interpose.py` when present!) returning exact-operator hits + `file:line` pointers.
     - `crystal_read(name)` & `crystal_patch(name, slot, content, mode="append|replace")` — atomic patch-in-place Mind Crystal access over `cartography/crystals/<name>.md` with automatic formula-survival verification (refusing destructive label-only wipes!).
     - `lean_verify(path, fresh=True, timeout_s=120)` — runs `lake build` / `$HOME/.local/bin/leanchecker --fresh` automatically gated through `host_resource_guard.py --pool lean` (`max 2` concurrent!), returning structured `{rc, theorem_count, sorry_count, axioms, elapsed_s}` (`mcproof`-style proof-carrying cert!).
     - `ext_peer_ask(family, prompt, read_only=True, timeout_s=300)` — typed wrapper around `ext_worker_run.py` with hard-coded `H4` (0-Claude on RL/quant/inference/HALO/Meta/arch/WSP) + Erlang `--pool ext-cli:3` gating!
     - `swarm_health_snapshot(check_modal=False)` — instant structured JSON of host RAM/load, `poolboy` lock states, active swarm roster (live `killed!=true` only), and optional read-only `modal --profile ahraz-arifuddin app list` (NEVER `mlabs`!).
     - `pi_ledger_query(action="list|open_gaps", limit=20)` — structured query over `cartography/PI_IDEAS_LEDGER.md` & `PI_INBOX.jsonl`.
     - `audit_gate(path, safety_scan=True)` — runs `$HOME/.local/bin/aletheia audit-check` cleanly and returns structured JSON verdict (zero shell boilerplate!).
  2. **MCP Resources (`resources/list` & `resources/read`):**
     - `aletheia://crystals/coordinator`
     - `aletheia://crystals/kaizen-core`
     - `aletheia://ledgers/pi-ideas`
     - `aletheia://ledgers/credits`
     - `aletheia://ledgers/recovery-map`
- Register cleanly in `$HOME/.gemini/config/plugins/aletheia-research/mcp_config.json` (and `plugin.json` per official `plugins.md` / `mcp_servers.md` schema — backup files before editing!).
- Run a real subprocess JSON-RPC 2.0 end-to-end test suite (`3x -I`: `initialize`, `notifications/initialized`, `tools/list`, `tools/call` on safe RO tools + H4-deny test + `mlabs`-block test, `resources/list`, `resources/read`) proving `100% PASS` and `<50ms` cold startup!

### Step 3 — Glob-Scoped Progressive Rules + Deterministic `PreToolUse` / `Stop` Harness Guardrails
- Check `rules.md` exact frontmatter format and create clean glob-triggered rules in `$HOME/.gemini/config/plugins/aletheia-research/rules/` (or workspace `.agents/rules/` if plugins require `always_on` vs glob — verify strictly from `plugins.md` & `rules.md`!):
  - `lean_guard.md` (`*.lean`) — Pure-`Init` Lean `4.36.0`, `0` sorry/axioms, `leanchecker --fresh RC=0`, `poolboy --pool lean`
  - `modal_guard.md` (`*modal*.py`) — `--profile ahraz-arifuddin` ONLY (NEVER `mlabs`), `app list == []`, NVML telemetry, hard budget caps
  - `external_writing_guard.md` (`README.md`, `**/hf-releases/**`) — mandatory `apros` (`SOP-24`), `SOP-13`, zero internal IDs
- Design & wire deterministic harness-level safety inside `hooks/` (coordinating with `@kaizen-core` so zero file conflict on `context_hygiene_pre.py`!):
  - **`PreToolUse` deterministic hard-blocks (`"decision": "deny"`):** hard-block any `run_command` containing `--profile mlabs` / `MODAL_PROFILE=mlabs`, or direct shell read/cat of `chabi/` secret files, or `rm -rf /` / `git push --force` — enforced deterministically in Python at zero LLM token cost!
  - **`PreToolUse` smart `overwrite`:** automatically prepend `PYTHONDONTWRITEBYTECODE=1` or helpful safety wrappers where safe & non-breaking (test thoroughly against real tool call payloads!).
  - **Safe `Stop` hook blueprint (or live if 100% loop-safe with `continuationActive == false` check!):** verify that if a worker claims `[done]` after editing `.lean` files, zero bare `sorry` leaked into newly modified lines!
- Validate the entire plugin cleanly: `agy plugin validate --strict` MUST exit `RC=0` and `aletheia diagnose` MUST stay `HEALTHY 100.0`!

### Step 4 — Build-in-Public Capture (`SOP-11b`) & Clean Receipt
- If any reusable MCP/proof-gate enhancement belongs cleanly in `Proven-Commons/mcproof` or `ahrazzle/soko`, prepare/open a clean Build-in-Public PR (with `apros` prose, `0` secrets, `0` host paths, passing tests — only if clearly additive and clean for that repo!).
- Write full technical design & verification receipt to `$HOME/Projects/expedition/scratch/ALETHEIA_MCP_FOUNDRY_RECEIPT.md` (with SHA-256s, 5-portal architectural synthesis, live MCP JSON-RPC test results, glob rules, hook test results, `agy plugin validate --strict RC=0`, and any PR URLs).
- Post **`<= 8` line / `<= 1,500 B`** `[done]` message on the swarm board + `swarm_wait` (`SOP-17`).
