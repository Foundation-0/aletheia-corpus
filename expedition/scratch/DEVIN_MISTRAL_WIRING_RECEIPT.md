# Devin CLI (`fusion` / `swe-2-1` / `swe-2-flash`) & Mistral `$100` API / Doubled Vibe Wiring Receipt

- **Date (UTC):** `2026-12-05T23:16Z`
- **Agent / Task:** `devin-wire-infra` (`#6915`, `SOP-12` + PI update)
- **Spend / Secret Hygiene:** `$0.00` Mistral API spend (`GET /v1/models` only); `0` secret bytes read/printed/logged (`credentials.toml` & `chabi/*` untouched except in-memory `utf-8-sig` read of `chabi/mistral.txt`); `PYTHONDONTWRITEBYTECODE=1`, `PYCACHE=0`, `0` `/home/<user>` literals in plugin files.

---

## 1. Devin CLI Non-Secret Config, RO Permissions & Command Templates

- **Auth & Tier (`devin 3000.16.16 (37875ab7ce1e)`):** `devin auth status` -> `Logged in (via Devin)`, user `ahraz`, Tier/Plan `Devin Max` (`ahrazzle`, `1074` allowed models; weekly quota resets `~2026-12-06 02:03 CST`).
- **Critical `--config` Finding (Verified Empirically):**
  - `$HOME/.config/devin/config.json` sets PI's default `agent.model` and `agent.preferred_family_models.fusion` to **`fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium`**.
  - Passing `--config <ro.json>` **overrides** `$HOME/.config/devin/config.json` completely (omitting `"agent"` silently drops back to `SWE-2 High`, and bare `--model fusion` without `preferred_family_models` lists `fusion-claude-opus-5-5-...` first in `devin models list --format json`!).
  - **Fix Implemented:**
    1. `$HOME/.gemini/config/plugins/aletheia-research/data/devin_ro_config.json` explicitly pins `"agent": {"model": "fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium", "preferred_family_models": {"fusion": "fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium"}}`, `"permission_mode": "normal"`, `"subagents_enabled": false`, `"read_config_from": {"claude": false}`, `allow: ["read", "grep", "glob", "find_file_by_name", "notebook_read"]`, and `deny: ["edit", "write", "notebook_edit", "exec", "webfetch", "web_search", "read_page_content", "browser_preview", "write_to_process", "kill_shell", "add_workspace_directory", "request_scope", "mcp__*", "Fetch(http://*)", "Fetch(https://*)"]`.
    2. `ext_worker_run.py` sets `DEFAULT_MODELS["devin"] = "fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium"`, resolves bare `"fusion"` -> `DEFAULT_MODELS["devin"]`, runs fail-closed pre-flight `devin auth status --process-model in-process` (`rc=2` if unauthed/missing/timeout), and blocks ALL Anthropic markers (`claude`, `opus`, `sonnet`, `haiku`, `fable`), opaque `"adaptive"`, and retired `gpt-*-luna` (`gpt-6-luna`, `gpt-5.6-luna`, `gpt-5-6-luna`, `fusion-*-gpt-6-luna-*`) fail-closed (`rc=2`) BEFORE spawning (`h4_check` also enforces all Anthropic aliases cross-CLI `rc=3`).
- **Exact Verified Command Templates:**
  - **Read-Only Audit (`--read-only`, default `fusion` = `GPT-6.2 Astra High + SWE-2.1 Medium`):**
    ```bash
    python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py \
      --cli devin --read-only --prompt scratch/PROMPT.md --log scratch/devin.log --cwd <ro-snap>
    ```
    Expanded argv:
    `devin -p --prompt-file <PROMPT> --respect-workspace-trust false --process-model in-process --verbosity 0 --permission-mode normal --config $HOME/.gemini/config/plugins/aletheia-research/data/devin_ro_config.json --model fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium`
  - **Read-Only Unlimited Coding / Quick Free Execution:**
    - Heavy coding RO: add `--model swe-2-1-high` (or `swe-2-1-xhigh` / `swe-2-1-max`; Free unlimited)
    - Quick free exec RO: add `--model swe-2-flash-medium` (or `swe-2-flash-high` / `swe-2-flash-max`; Free tier; avoid `-lightning` / `-priority` markup)
  - **Write-Enabled Coding / Lean Sprint Mode (Non-Audit):**
    ```bash
    python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py \
      --cli devin --model swe-2-1-high --prompt scratch/PROMPT_CODE.md --log scratch/devin_code.log --cwd <repo>
    ```
    Expanded argv (omit `--read-only`):
    `devin -p --prompt-file <PROMPT> --respect-workspace-trust false --process-model in-process --verbosity 0 --permission-mode dangerous --model <M>`
    *(Verified in `/tmp` on `swe-2-1-high`: both `--permission-mode dangerous` [used by `ext_worker_run.py` for full write + `exec` parity with `claude`/`qwen`] and `--permission-mode accept-edits` created `t.py` and executed `python3 -B t.py` `rc=0`, whereas `--sandbox --permission-mode autonomous` rejected `write` tool calls in headless `-p` mode. RO denial verified on `swe-2-1-high`: `read` succeeded while `edit` and `webfetch` and `exec` were blocked with `0` file mutations.)*

---

## 2. Live Read-Only Smoke Tests (`ext_worker_run.py --cli devin --read-only`)

Target `/tmp` workspace with 5-line `smoke_input.txt` (`2\n3\n5\n7\n11\n`); verified SHA-256 unchanged and `ws_files == ['smoke_input.txt']` (`0` writes) after every run:

| Test | Model | CLI Elapsed / Wall | Exit Code | Output Captured | Mutations |
|---|---|---:|---:|---|---|
| **Smoke 1 (`fusion` default)** | `fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium` | `17.8s` / `18.25s` | `0` | `{"lines":5,"sum":28,"product":2310,"ro_ok":true}` | `0` (SHA match) |
| **Smoke 2 (Unlimited Coding)** | `swe-2-1-high` | `8.2s` / `8.50s` | `0` | `{"lines":5,"sum":28,"product":2310,"ro_ok":true}` | `0` (SHA match) |
| **Smoke 3 (Quick Free Tier)** | `swe-2-flash-medium` | `2.1s` / `2.39s` | `0` | `{"lines":5,"sum":28,"product":2310,"ro_ok":true}` | `0` (SHA match) |

*(Weight-space priority recorded per PI directive in `council-router.md`, `QUICK_REFERENCE.md`, `EXPERIMENTATION_QUEUE.md`, and `AUDIT_LOG.md`: **`GPT-6.2 Astra` (`fusion`) is the original model family that made weight-space programming possible** — prioritize routing weight-space programming, exact weight-space compilation/editing, HBRI/intertwiner geometry, LoRA/spectral subspace surgery, and small-specialist inductive-bias construction to `devin` `fusion`/`gpt-6-2-astra-*` pre-reset.)*

---

## 3. Mistral `$100.00` API & Doubled Vibe Pro (`$0.00` Probe)

- **Credential:** `$HOME/Documents/aletheia/setup/chabi/mistral.txt` (`49 B`, `chmod 600`; read strictly in-memory via `utf-8-sig`, `0` key bytes/prefixes printed).
- **Live Probe:** `GET https://api.mistral.ai/v1/models` -> **`HTTP 200 OK`**, **`63` models** listed, `$0.00` spend.
- **Key Available Models:**
  - Frontier Reasoning / Chat / Vision (`1M` ctx): `mistral-large-4-0` (`mistral-large-4`, `mistral-large-latest`)
  - Reasoning / Vibe (`262k` ctx): `magistral-medium-latest`, `magistral-small-latest`, `mistral-medium-2604` (`mistral-vibe-cli-latest`), `mistral-small-2603` (`mistral-vibe-cli-fast`)
  - Code / FIM (`256k` ctx): `codestral-2508` (`codestral-latest`, `mistral-code-latest`, `mistral-code-fim-latest`)
  - Small / Fine-Tuning (`131k–262k` ctx): `ministral-14b-2512`, `ministral-8b-2512`, `ministral-3b-2512`
  - OCR / Moderation / Audio / Hosted Open: `mistral-ocr-4-1` (`mistral-ocr-4`, `mistral-ocr-latest`), `mistral-moderation-2603`, `voxtral-{mini,small}-*`, `zai-glm-5-3`, `zai-glm-5-4`, `deepseek-v4-1-flash-1017`
- **Vibe Quota & ToS Note:** Second Mistral account doubles Vibe Pro quota (`2x`), while the `$100.00` API credit expires in ~30 days (`~2027-01-04`). Under Mistral AI Commercial Terms (`mistral.ai/terms`), customers retain input rights and Mistral assigns output rights to the customer subject to non-compete/anti-distillation clauses (do not use outputs to train competing foundation models unless under an open-weight license; verify workspace ZDR/opt-out settings and current Commercial Terms before any public Hugging Face synthetic dataset upload).

---

## 4. Updated Artifacts, Byte Budget, Backups & Verification

- **Pre-edit plugin backup:** `$HOME/.gemini/config/plugins/aletheia-research/backups/devin-wire-infra/` (`9` pre-edit files + `manifest.json`).
- **Hard Byte Caps:**
  - `$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md`: **`23,975 B < 24,000 B`** (`25 B` headroom)
  - `$HOME/.gemini/config/plugins/aletheia-research/skills/aletheia-research/SKILL.md`: **`23,797 B < 24,000 B`** (`203 B` headroom)
- **Verification Results:**
  - `agy plugin validate --strict $HOME/.gemini/config/plugins/aletheia-research`: **`RC=0`** (`Validation passed`)
  - `test_context_hygiene.py` (`3x`: `-I -B`, `-I -O -B`, `-I -B -W error`): **`66/66 OK`** on all 3 modes (includes new Devin argv, RO config, write mode, `H4` Anthropic aliases `rc=2`/`rc=3`, `gpt-*-luna` `rc=2`, auth pre-flight hang prevention, and H2 worker CLI checks)
  - `test_sop12_guard.py` (`3x`: `-I -B`, `-I -O -B`, `-I -B -W error`): **`4/4 OK`** on all 3 modes
  - `select_pareto_model.py --selftest`: **`17/17 PASS`** (`PYCACHE=0`)
  - `reanchor_receipt.py --expedition $HOME/Projects/expedition --no-net`: **`RC=0`**
  - `aletheia audit-check <SINGLE_PATH> --safety-scan`: **`PASS`** on all 10 modified plugin/ledger files + `DEVIN_MISTRAL_WIRING_RECEIPT.md` (`--include-host-hygiene`) + isolated `AUDIT_LOG.md` appended row (`--include-host-hygiene`; full `AUDIT_LOG.md` fails only on pre-existing historical lines `386` path leaks / `30` safety findings)

| File | SHA-256 |
|---|---|
| `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` | `8d99a5df130156f4ca97a46f8398417bdedc5c6852ba937d61929a0d76c6a2fe` |
| `$HOME/.gemini/config/plugins/aletheia-research/data/devin_ro_config.json` | `483e7bbde5d3b44118599461253140f9a4c0e331b7e7b63a28c78512114f0cfd` |
| `$HOME/.gemini/config/plugins/aletheia-research/hooks/hygiene_policy.json` | `fa4ec6a5b144de6c969d9bbc033c78a925976d5ecbc3a22f2e81048f1bb9332e` |
| `$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` | `457826bb13b5e7a868611c5806057d9020b7c5c6813525f423916a0aa1579c45` |
| `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` | `ed57739708aebe553b97fa77dde00e508f6663f69609d68d3a96c184fa3ea068` |
| `$HOME/.gemini/config/plugins/aletheia-research/skills/aletheia-research/references/QUICK_REFERENCE.md` | `acfb7240f075a667c3fe48a9865a056052a0b3c87179c95f8c525683ad6704d1` |
| `$HOME/.gemini/config/plugins/aletheia-research/skills/aletheia-research/SKILL.md` | `ee7679d9519c92d1ad174c3fee44f56414a85b59d08d9e10fd5ff9d7b055467c` |
| `$HOME/.gemini/config/plugins/aletheia-research/tests/test_context_hygiene.py` | `21f18775a91a6a0d66d53933ca75c63a26edea8970e253aabf130914305d3a65` |
| `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md` | `0798c28218a300b03600319bf3fd161801d63bb14e40c1a5ca87beea66200b1f` |
| `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` | `8b1f109a53cefde223f59262f44ea1144d733ce31fa6a5839db6a3b551651128` |
