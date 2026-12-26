# LPI-172 — Cloud / Remote Agent Capabilities Matrix (READ-ONLY AUDIT)

Audit date: 2026-12-19 (host: Omarchy/Linux, user `shahid`). Method: `which`, `<cli> --help`,
read-only status probes only (`commandcode cloud list`, `devin cloud drs whoami`, `hermes status`,
`muse usage`, `agy usage`, `claude agents --json`, `opencode machine list`, `devin models`).
**No cloud/remote job was created, started, or submitted. No secrets, tokens, or `.env` values were
printed.** Org identifiers seen (e.g. Devin `org_id`) are non-secret account identifiers and are
omitted here deliberately.

Legend: **Headless** = runs non-interactively from CLI. **Off-host exec** = can build Lean 4 /
run Python/ shell on a remote machine. **H4** = project policy `0` Claude models on
RL/ML/Inference/WSP tasks.

## 1. Inventory

| CLI | Path | Status |
|---|---|---|
| `codex` | `~/.local/share/mise/command-wrappers/bin/codex` (codex-cli 0.177.1 per ledger) | installed |
| `claude` | `~/.local/share/mise/command-wrappers/bin/claude` (Claude Code) | installed |
| `vibe` | `~/.local/bin/vibe` (Mistral Vibe) | installed |
| `hermes` | `~/.local/bin/hermes` | installed |
| `devin` | `~/.local/share/mise/installs/http-devin/latest/bin/devin` | installed |
| `qwen` | `~/.local/share/mise/installs/qwen/latest/node_modules/.bin/qwen` (Qwen Code) | installed |
| `opencode` | `~/.local/share/mise/installs/opencode/latest/node_modules/.bin/opencode` | installed |
| `commandcode` | `~/.local/share/mise/installs/node/latest/bin/commandcode` (v1.100.0) | installed |
| `muse` | `~/.local/share/mise/installs/muse/latest/muse` | installed |
| `agy` | `~/.local/share/mise/installs/antigravity-cli/latest/agy` (Antigravity CLI) | installed |
| `gemini` | — | **NOT installed** |
| `jules` | — | **NOT installed** (`which jules` empty; no cloud-agent binary in `~/.local/bin`) |

Other cloud-compute CLIs in `~/.local/bin` (not agents, relevant for off-host Lean/Python):
`hf` (v2.4.0, HF Jobs/Spaces/Buckets), `modal` (v1.7.0, FROZEN per ledger), `brev` (v0.6.337,
~$14.18 left), `gcloud`/`gsutil`, `daytona` CLI **absent** (per ledger).

## 2. Per-CLI cloud/remote capability matrix

### codex (0.177.1)
- **Cloud/remote surface:** NO `cloud` subcommand. Remote surface = `remote-control` (experimental
  app-server daemon: `start`/`stop`/`pair`) and top-level `--remote <ADDR>` / `--remote-auth-token-env`
  flags to attach the TUI to a remote app-server endpoint (`ws://`, `wss://`, `unix://`).
- **Verified syntax:**
  - `codex exec "<prompt>"` — headless LOCAL run (aliases: `codex e`)
  - `codex remote-control start` / `codex remote-control pair` — daemon + pairing code
  - `codex --remote ws://host:port --remote-auth-token-env MY_VAR "<prompt>"`
- **Headless:** yes, but only LOCAL (`exec`). Remote control is a daemon you must start + pair.
- **Off-host exec:** no — remote app-server still executes on this machine; no cloud VM compute.
- **GitHub branch required:** no.
- **H4:** yes — ChatGPT Max 20x plan, `gpt-6.3-astra`/`gpt-6.1-terra`/`gpt-6.2-sol`, zero Claude.
- **Cost:** covered by existing Max 20x subscription ($0 marginal, per COMPUTE_CREDITS §27).

### claude (Claude Code)
- **Cloud/remote surface (all verified in `--help`):**
  - `--cloud [description|session_id|url]` — create/attach a **claude.ai/code cloud session**
  - `--environment <environment_id>` — create a cloud session on a new cloud environment
  - `--remote-control [name]` — control LOCAL sessions from claude.ai/code or mobile app
  - `--teleport [session]` — resume a teleport session
  - `--bg/--background` + `agents`/`attach`/`logs`/`stop`/`rm`/`respawn` — LOCAL background agents
    (live check: 1 local background session `expedition-86`, status `busy`)
  - `ultrareview [target]` — **cloud-hosted multi-agent code review** of current branch or PR
    (`--post` posts findings to the PR; `--timeout <min>`, default 45)
- **Verified syntax:**
  - `claude --cloud "<description>"` — create cloud session (INTERACTIVE cloud session; not a
    fire-and-forget headless job)
  - `claude ultrareview <PR#|base-branch> --timeout 45` — headless cloud review, prints findings
  - `claude -p "<prompt>"` — headless LOCAL
- **Headless:** `-p` local yes; `--cloud` creates an interactive cloud session; `ultrareview` is
  the only true headless cloud operation.
- **Off-host exec:** yes for `--cloud`/`--environment` sessions (claude.ai/code cloud VMs can run
  builds/tests); `ultrareview` runs cloud-hosted agents on the repo.
- **GitHub branch required:** `ultrareview` needs a committed branch or PR number; `--cloud`
  sessions attach to a claude.ai/code project.
- **H4:** **VIOLATION RISK** — every cloud mode (`--cloud`, `--environment`, `ultrareview`,
  `--teleport`) runs **Anthropic Claude models off-host**. H4 (`0` Claude on RL/ML/Inference/WSP)
  forbids these modes for those domains. Also note `claude/fable-5-2` is H4-quarantined per
  CLI_PRICING_MASTER_MATRIX §5.
- **Cost:** Anthropic subscription/API — NOT covered by the zero-Claude credit pipeline; extra
  paid billing applies.

### vibe (Mistral Vibe)
- **Cloud/remote surface:** none. Subcommands: `mcp`, `config`, `help` only. No cloud/remote/
  teleport/web subcommands. Remote only in the local sense (ACP stdio servers, `--worktree`).
- **Verified syntax (headless local):** `vibe -p "<prompt>" --output json --max-price 5.00`
- **Headless:** yes (local). **Off-host exec:** no. **GitHub branch:** no. **H4:** yes (Mistral
  models; `mistral-5-0-flash` = P2 primary frontier workhorse per LPI-136).
- **Cost:** covered by Mistral `$100` API + doubled Vibe Pro (per ledger).

### hermes
- **Cloud/remote surface:** no off-host compute cloud. Remote-ish surfaces: `gateway` (messaging),
  `cron` (scheduled jobs), `webhook`, `peer` (bot-to-bot DMs **across machines** — peer Hermes
  gateways), `portal` (Nous Portal login/Tool Gateway), `send` (send message via scripts/cron/CI),
  `whatsapp-cloud` (WhatsApp **Business Cloud API** — messaging, not compute), `codex-runtime`
  (manages optional codex app-server runtime).
- **Verified syntax:** `hermes status` (live: model `tencent/hy4-flash:free`, gateway running,
  0 jobs); `hermes peer ...`; `hermes send ...`
- **Headless:** yes, local (`hermes -z "<prompt>"` / `chat`). **Off-host exec:** no (peer machines
  are other Hermes hosts, not cloud VMs). **GitHub branch:** no. **H4:** conditional — provider
  list includes Anthropic; current model is non-Claude, but pinning non-Claude providers keeps H4.
- **Cost:** Nous Portal tiers (Plus $20 etc.); `:free`/`:batch` rails per pricing matrix §2.

### devin
- **Cloud/remote surface (richest true cloud agent):**
  - `devin cloud` — start/manage Devin Cloud sessions (REPL on cloud instead of local agent)
  - `devin cloud drs` — Declarative Repo Setup: `whoami`, `sandbox-create`, `run` (shell command
    inside a cloud sandbox session), `blueprint-list/create/write`, `build`, `build-start`,
    `build-wait`, `build-logs`, `secret-create`
  - `devin ssh` / `devin forward` — SSH into / forward ports from a cloud Devin session's box
  - `--cloud` flag — drive cloud sessions instead of local agent; `-p/--print` headless
- **Verified syntax:**
  - `devin cloud drs whoami` — read-only config check (live: api_key_set=true, api.devin.ai)
  - `devin cloud drs sandbox-create` / `devin cloud drs run <cmd>` / `devin cloud drs build`
  - `devin --cloud -p "<prompt>"` — headless cloud session
  - `devin models` — read-only model/price list (61 families; swe-2-1-* unlimited tier)
- **Headless:** yes (`-p`, `--cloud`). **Off-host exec:** **yes** — cloud sandbox boxes run shell,
  so Lean 4 `lake build` / Python off-host is possible via `drs run` / `ssh`.
- **GitHub branch required:** DRS blueprints are repo-declarative (connected GitHub repo needed for
  repo setup); ad-hoc cloud sessions via `--cloud` do not inherently require a pushed branch.
- **H4:** **conditional** — Devin Max plan offers `fusion` (GPT-6.2 Astra) + unlimited
  `swe-2-1-*`/`swe-2-flash-*` (H4-clean), but the catalog also contains `adaptive` and other
  families; `scripts/ext_worker_run.py` already hard-blocks `claude`/`opus`/`sonnet`/`haiku`/
  `fable`/`adaptive`. Must pin H4-clean model UIDs.
- **Cost:** Devin Max subscription covers `swe-2-1-*` unlimited + `fusion`; cloud sandbox/DRS
  build time may bill against the plan — verify before heavy builds.

### qwen (Qwen Code)
- **Cloud/remote surface:** no agent-cloud, but:
  - `qwen batch` — run many requests through the **DashScope Batch API** (off-host inference)
  - `qwen serve` / `qwen daemon` — local HTTP daemon (`--http-bridge` experimental stage 1)
  - `qwen agents` / `qwen attach --session <id>` — join/attach daemon coordinator sessions
  - `qwen sandbox` — inspect/run commands in sandbox backend (local container)
  - `qwen review`, `qwen autofix-pr` — PR workflows (guarded push, CI logs)
- **Verified syntax:** `qwen "<query>"` (one-shot), `qwen batch <command>`.
- **Headless:** yes. **Off-host exec:** batch API = inference only, no arbitrary code exec;
  `serve`/`daemon` are local. **GitHub branch:** only for `autofix-pr`/`review` PR flows.
- **H4:** yes — Qwen models are non-Claude (`qwen4-max` in frontier roster; note ledger marks it
  exhausted until weekly reset).
- **Cost:** DashScope/Qwen plan; batch ~50% off async per provider norms.

### opencode
- **Cloud/remote surface:**
  - `opencode machine` — manage **remote machines/workers** (`add` prints one-time join string,
    `list`, `remove`, `update`). **Live check: "Machines are experimental and disabled on this
    server"** — needs `OPENCODE_FLAGS=machines` or `experimental.machines: true`.
  - `opencode serve` — v2 API + web server; `opencode pair` — one-time links for browser/app;
    `opencode service` — background server; `--server <url>` — connect to a remote server.
- **Verified syntax:** `opencode run -p "<msg>" --format json` (headless local);
  `opencode machine list`.
- **Headless:** yes (local). **Off-host exec:** only via experimental remote machines (currently
  disabled). **GitHub branch:** no. **H4:** yes for `opencode-go/*` and free tiers (GLM/DeepSeek/
  Hy4); avoid contributor/free-stealth models on private code per pricing matrix §1.
- **Cost:** OpenCode Go $10/mo (GLM-5.3 20x cap) per pricing matrix §1.

### commandcode (v1.100.0)
- **Cloud/remote surface:** `commandcode cloud` — manage cloud sessions: `list`, `status <id>`,
  `stop <id>`. **Live check: `commandcode cloud list` → "No cloud sessions yet."**
- **Verified syntax:** `commandcode cloud list`; `commandcode cloud status <sessionId>`;
  `commandcode "<prompt>"` (local); `commandcode status` (auth status).
- **Headless:** local prompt arg yes; cloud session **creation** command not exposed in help
  (only list/status/stop) — creation likely via TUI/web; treat cloud creation as not CLI-verified.
- **Off-host exec:** cloud sessions exist as a concept (status/stop verified) but no verified
  CLI path to run Lean/Python off-host. **GitHub branch:** unknown/not verified.
- **H4:** conditional — GOAT $10 tier unlocks boosted DeepSeek/GLM-Flash/Ling (H4-clean) but Pro+
  tiers include Claude Son/Haiku, Gemini, GPT — **model pinning required**.
- **Cost:** CommandCode GOAT $10→$100 (10x) = best value per pricing matrix §3.

### muse
- **Cloud/remote surface:** none. Subcommands are all local: `exec` (headless), `serve` (MSP
  stdio host), `attach`, `sessions`, `session-message`, `acp`, `usage`, `auth`.
- **Verified syntax:** `muse exec "<prompt>" --json`; `muse usage` → "No subscription allowance
  (no_allowance)" (live).
- **Headless:** yes, local. **Off-host exec:** no. **GitHub branch:** no. **H4:** yes for
  `muse-ember-1.1` (free Tier-0) and `muse-wonder-full-1.0`; contributor variants banned on
  private code (train on data).
- **Cost:** Ember 1.1 FREE until 2026-12-15; `muse-wonder-full-1.0` weekly allowance (0% used
  at last ledger check).

### agy (Antigravity CLI)
- **Cloud/remote surface:**
  - `--remote-agent` flag — run session conversations on **remote (Google-hosted) agents**;
    `--project` names a remote project by ID/name
  - `--remote-control` flag + `agy remote-control` subcommand (`start`/`status`/`stop`) — connect
    this machine to web/mobile Remote Control
  - `--hub` / `--hub-port` — serve Web UI on a local port; `mic-serve` — serve microphone to a
    CLI on another host
- **Verified syntax:** `agy -p "<prompt>"` (local headless); `agy remote-control status`;
  `agy --remote-agent --project <name> -p "<prompt>"`.
- **Headless:** yes (`-p`); remote-agent mode combines with `-p`.
- **Off-host exec:** remote agents run on Google-hosted infrastructure (code execution available
  in-agent, exact VM capabilities not verified — do not assume Lean toolchain presence).
- **GitHub branch:** not required for remote-agent flag per help.
- **H4:** **VIOLATION RISK** — `agy usage` (live) shows the account has **Claude and GPT models**
  alongside Gemini; remote-agent sessions can draw Claude → H4-forbidden on RL/ML/Inference/WSP
  unless model is pinned to Gemini (`gemini-4-neon-xhigh` per Tier-1 ledger).
- **Cost:** account quota (live: Gemini weekly 10% left / 5h 98% left; Claude+GPT 100%).

## 3. Credit coverage vs extra paid billing (from COMPUTE_CREDITS.md + CLI_PRICING_MASTER_MATRIX.md)

| Cloud mode | Covered by existing plan/credits? | Extra billing risk |
|---|---|---|
| `codex exec` / remote-control | Yes — Max 20x sub, $0 marginal | none (local) |
| `claude --cloud` / `--environment` / `ultrareview` / `--teleport` | **No** — Anthropic-hosted; outside zero-Claude pipeline | **Yes — paid Anthropic usage; H4-forbidden on RL/ML/Inference/WSP** |
| `vibe -p` | Yes — Mistral $100 API + 2x Vibe Pro | none |
| `hermes` gateway/cron/peer | Yes — Nous Portal tiers | none if `:free`/`:batch`/Plus models pinned |
| `devin --cloud` / `drs run` / `drs build` | Partial — Devin Max covers `swe-2-1-*` unlimited + `fusion`; cloud sandbox/build time needs verification | possible cloud compute billing |
| `qwen batch` (DashScope) | Plan-dependent | possible DashScope billing |
| `opencode machine` (remote workers) | Experimental/disabled; Go $10 plan | none while disabled |
| `commandcode cloud` | GOAT $10 tier; no sessions exist yet | creation path unverified |
| `muse` | Local only; Ember free ≤ 2026-12-15 | none |
| `agy --remote-agent` / `remote-control` | Account quota; Gemini included | Claude/GPT draws possible → H4 risk |
| Off-host Lean/Python compute (non-agent) | HF Jobs ~$121.16 (H200 $5/hr) = #1 pool; Daytona ~$299.60 CPU-only (CLI absent); Baseten ~$99.99 sandboxes; Brev ~$14.18; Modal FROZEN (~$0); Nebius $25 B300 locked behind SA key | Modal launch prohibited without PI top-up |

## 4. H4 applicability summary

- **H4-safe cloud modes:** `codex` (all), `vibe`, `qwen`, `opencode` (Go/free tiers),
  `muse` (ember/wonder), `hermes` (non-Claude providers), `devin` (only with H4-clean model pin:
  `swe-2-1-*`, `swe-2-flash-*`, `fusion`).
- **H4-violating cloud modes:** all `claude` cloud modes (`--cloud`, `--environment`,
  `ultrareview`, `--teleport`, remote-control sessions using Claude); `agy --remote-agent` unless
  pinned to Gemini; `commandcode cloud` unless pinned to DeepSeek/GLM/Ling; `devin`/`hermes`/
  `opencode` if an Anthropic-family model is selected.
- **Rule:** any cloud mode whose backing model is Anthropic breaks H4 for RL/ML/Inference/WSP
  domains — pin models or avoid those modes for such tasks.
