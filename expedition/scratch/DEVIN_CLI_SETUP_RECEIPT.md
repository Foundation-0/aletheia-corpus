# Devin CLI Setup & PI Auth Receipt

- **Date (UTC):** 2026-12-05T22:33:00Z
- **Host / Arch:** `ahraz` (`Linux 7.2.15-1-omarchy x86_64`)
- **Tool:** Official Cognition **Devin CLI** (`devin 3000.16.16 (37875ab7ce1e)`)

---

## 1. Installation & Cryptographic Verification

### Discovery & Existing State
- **Official Cognition install methods verified:**
  - Standalone Linux/macOS/WSL script: `curl -fsSL https://cli.devin.ai/install.sh | bash` (resolves `https://static.devin.ai/cli/current/manifest.json`)
  - Omarchy system `mise` backend (`/etc/mise/conf.d/omarchy-tools.toml`): `http:devin` (`version = "latest"`, `auto_update = "4h"`, `version_list_url = "https://static.devin.ai/cli/current/manifest.json"`, `platforms_linux_x64_url = "https://static.devin.ai/cli/{{ version }}/devin-{{ version }}-x86_64-unknown-linux.tar.gz"`).
  - Other official distributions: `npm install -g devin`, `brew install --cask devin-cli` (macOS), `.deb`/`.rpm` via Devin Desktop repos, `irm https://static.devin.ai/cli/setup.ps1 | iex` (Windows).
- **`chabi/` filename inventory (0 secret reads):** `$HOME/Documents/aletheia/setup/chabi/` contains `b10.{odt,txt}`, `brev.{odt,txt}`, `firecrawl.{odt,txt}`, `halo.{odt,txt}`, `meta.{odt,txt}`, `nebius.{odt,txt}`, `openrouter.{odt,txt}`, `scaledown`, `tavily.{odt,txt}` — **no Devin/Cognition credential file present**.

### Clean User-Space Installation (Zero `sudo`)
- Hydrated the lazy `mise` official `http:devin@3000.16.16` install cleanly in user-space (matching `claude`, `grok`, `muse`, `opencode`, `qwen` on this host so `mise`'s 4h auto-update and PATH shims stay unified with zero duplicate binaries):
  - **Shim on `PATH`:** `$HOME/.local/share/mise/shims/devin` (verified via `which devin`, Python `shutil.which("devin")`, and `env -i HOME="$HOME" bash -lc 'which devin && devin --version'`).
  - **Resolved binary:** `$HOME/.local/share/mise/installs/http-devin/latest/bin/devin` -> `$HOME/.local/share/mise/installs/http-devin/3000.16.16/bin/devin` (`269,188,072` B).
  - **Bundled assets:** `libexec/devin-telemetry`, `share/devin/docs/` (official `.mdx` docs), `share/man/man1/` (`devin*.1`).
  - **Config & data directories initialized:** `$HOME/.config/devin/config.json` (`{"version": 1}`, `0600`), `$HOME/.local/share/devin/cli/`.
- **SHA-256 Verification (official manifest match):**
  - Manifest `https://static.devin.ai/cli/current/manifest.json` -> `version: "3000.16.16"`
  - Official tarball `devin-3000.16.16-x86_64-unknown-linux.tar.gz` SHA-256: `1cb9f1395caa1b430154fd8c9420d1f174d5b6a4fa211f472a4bfe957bc84c45` (exact match)
  - Extracted `bin/devin` SHA-256 == installed binary SHA-256: `39fcb6dfac65aba5185e4635bc13480ab9ab4ab172465063ec3206d0f87c90de` (exact byte-for-byte match)

### CLI & Subcommand Verification
- `devin --version` / `devin version` -> `devin 3000.16.16 (37875ab7ce1e)` (`rc=0`)
- `devin --help` -> verified global flags (`--prompt-file`, `--config`, `--permission-mode`, `--sandbox`, `--cloud`, `--process-model`, `--model`, `--verbosity`, `-p/--print`, `--export`, `-c/--continue`, `-r/--resume`, `--respect-workspace-trust`) and subcommands (`auth`, `mcp`, `models`, `doctor`, `rules`, `skills`, `plugins`, `cloud`, `desktop`, `list`/`ls`, `rm`, `ssh`, `forward`, `update`, `version`, `completion`, `migrate`, `sandbox`, `setup`, `uninstall`, `acp`, `daemon`).
- `devin auth --help`, `devin auth login --help`, `devin auth status` -> `Not logged in. Credentials path: $HOME/.local/share/devin/credentials.toml`
- `devin doctor --json` -> `{"ok": true, ...}` (warns only on `otel team settings` while unauthenticated).
- `devin models list` -> fails cleanly (`rc=1`, `Error: Not logged in. Run devin auth login to authenticate.`).
- `devin sandbox setup` -> Linux `--sandbox` requires `bwrap` and `socat`; verified both present at `/usr/bin/bwrap` and `/usr/bin/socat`.

---

## 2. Exact Auth & API Access Steps Required from the PI

### Important Empirical Findings (Tested Live on `v3000.16.16`)
1. **Standalone `devin` / `devin -p` requires `devin auth login` (`credentials.toml`), NOT `DEVIN_API_KEY` or `WINDSURF_API_KEY`:**
   - `DEVIN_API_KEY` (`cog_...`) is for the **Devin Cloud REST API** (`https://api.devin.ai/v3/organizations/$DEVIN_ORG_ID/sessions`) and partner installer downloads — it is **not** read by the local `devin` CLI binary.
   - `WINDSURF_API_KEY` is read ONLY by the IDE ACP server (`devin acp`), **not** by `devin auth status` or `devin -p` (live test with `WINDSURF_API_KEY=...` and `DEVIN_API_KEY=...` confirmed `devin -p ... </dev/null` ignores both and enters the interactive login prompt, timing out with `RC=124`).
   - Once authenticated, `devin auth login` writes a persistent token (does not expire by default) to **`$HOME/.local/share/devin/credentials.toml`** (`$XDG_DATA_HOME/devin/credentials.toml`).

### Step-by-Step PI Auth Checklist
1. **Confirm Devin Account & Plan:**
   - Sign in / verify plan at `https://app.devin.ai` (or `https://app.devin.ai/plans`):
     - **Individual:** Free ($0, light quota/limited models), **Pro** ($20/mo, daily+weekly quota across Cloud/CLI/Desktop + frontier models), **Max** ($200/mo, larger weekly quota, no daily cap).
     - **Team / Org:** **Teams** ($80/mo base, shared credits, SSO), **Enterprise** (custom ACUs, RBAC + SSO/SCIM), or **Legacy Windsurf Enterprise**.
   - **If using Devin Enterprise:** an enterprise/org admin must assign a custom role with **`Use Devin CLI`** enabled (`Enterprise Settings > Membership > Roles` on `https://app.devin.ai`; team settings at `https://app.devin.ai/org/{orgName}/settings/desktop`).
   - **If using Legacy Windsurf Enterprise:** admin must enable CLI access (`cliActive` / user setting in `https://windsurf.com/team/members` and `https://windsurf.com/team/cli-settings`).
2. **Authenticate on this host (run interactively in a terminal):**
   - **Local desktop / browser available:**
     ```bash
     devin auth login
     ```
     Select **`1 Log in with browser`** (Devin Free/Pro/Max/Teams/Enterprise via `https://app.devin.ai`) or **`3 Log in with Windsurf for Enterprise`** (legacy Windsurf Enterprise).
   - **Remote / SSH without local localhost callback:**
     ```bash
     devin auth login --force-manual-token-flow
     ```
     (Or select **`2 Paste a token manually`**): open the printed URL in any browser, sign in, and paste the returned token/callback URL back into the terminal prompt.
3. **Verify Live Auth, Models & Non-Interactive Smoke Test:**
   ```bash
   devin auth status
   devin models list --format json
   devin -p "Reply with OK only." --respect-workspace-trust false --process-model in-process --permission-mode normal --verbosity 0 </dev/null
   ```
4. **Optional — Cloud REST API Key (`chabi/devin.txt`, only if needed for Devin Cloud HTTP sessions):**
   - Generate a **Service User API Key** or **Personal Access Token** (`cog_...` prefix) in `https://app.devin.ai` (**Enterprise/Org Settings > Devin API**) and note the Organization ID (`org_...`).
   - Store in `$HOME/Documents/aletheia/setup/chabi/devin.txt` (`chmod 600`) as:
     ```text
     DEVIN_API_KEY=cog_...
     DEVIN_ORG_ID=org_...
     ```
   - Used for `Authorization: Bearer $DEVIN_API_KEY` against `https://api.devin.ai/v3/organizations/$DEVIN_ORG_ID/sessions` (not required for local `devin -p`).

---

## 3. Headless / Model / Read-Only Flags & `ext_worker_run.py` Integration Plan

Inspected `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (`446` L) and `hooks/hygiene_policy.json` (`108` L) without modifying either file (deferred until PI finishes auth & live smoke test).

| Capability | Devin CLI Mechanism (`v3000.16.16`) | `ext_worker_run.py` Adapter Notes |
| --- | --- | --- |
| **Non-interactive execution** | `-p` / `--print` + `--prompt-file <FILE>` | Avoids `MAX_PROMPT_ARGV`; reads file directly. **MUST** pass `--respect-workspace-trust false` (otherwise `-p` fails in untrusted dirs) and `--process-model in-process` (prevents daemon state/lock contention across parallel council workers). |
| **Pre-flight auth guard** | `devin auth status` / `credentials.toml` | **Fail-closed pre-flight mandatory:** unauthenticated `devin -p </dev/null` hangs at the login menu until timeout (`RC=124`) instead of failing fast. |
| **Output & trajectory capture** | `--verbosity 0` (plain text stdout) + optional `--export <path.json>` | No `--json` flag on `devin -p` (`--export` writes ATIF JSON per turn). `_result_from_log` naturally falls back to last 8 plain lines of stdout, or can parse ATIF JSON if `--export` is used. |
| **Model selection & H4 guard** | `--model <MODEL>` (or `DEVIN_MODEL`) | Bundled `models.mdx` documents family aliases (`swe`, `swe-1-6-fast`, `opus`, `sonnet`, `codex`, `gemini`, `fusion`); confirm exact UIDs via `devin models list --format json` after login. **Critical H4 note:** `h4_check` / `routing_guard` must also block Anthropic aliases (`opus`, `sonnet`, `haiku`) on ML/RL/Quant/Inference scopes, not only literal `"claude"` substrings. |
| **Thinking / Turns / Timeout** | None on CLI | `devin` has no `--thinking`, `--max-turns`, or `--timeout` flag; `ext_worker_run.py` already enforces wall-clock timeout via `proc.wait(timeout=...)` + `os.killpg`. |
| **Strict Read-Only (`--read-only`)** | `--permission-mode normal` + `--config <ro_config.json>` | `devin` has no `--read-only` or `--tools` CLI flag. Pass a temp/pinned `--config` JSON with `"permission_mode": "normal"`, `"subagents_enabled": false`, `"permissions": {"allow": ["read", "grep", "glob"], "deny": ["edit", "exec", "Fetch(http://*)", "Fetch(https://*)"]}`. |
| **Non-RO execution** | `--permission-mode accept-edits` or `--sandbox --permission-mode autonomous` | Linux `--sandbox` (`bwrap` + `socat`) is pre-satisfied on this host. |
| **Hygiene allowlist** | `hooks/hygiene_policy.json` | Add `"devin"` to `CLIS` / `DEFAULT_MODELS` / `build_argv` in `ext_worker_run.py` and `h2_commands.worker_clis` in `hygiene_policy.json` **only after** live post-auth smoke test passes. |
