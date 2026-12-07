# Hermes (`v0.23.4`) Discounted Tencent `hy4` CLI & Verification Recipe

- **Verified Date:** `2026-12-03`
- **Hermes Binary / Version:** `Hermes Agent v0.23.4 (2026.9.24) · stable` (`$HOME/.hermes/hermes-agent`)
- **Provider & Auth:** Nous Portal (`provider: "nous"`, `base_url: "https://inference-api.nousresearch.com/v1"`, OAuth token stored separately in `$HOME/.hermes/auth.json` — never in `config.yaml`).
- **Subscription Entitlement Verified (`/api/oauth/account`):** `Hermes Plus` (`$20/mo`, renewal `2026-12-10T18:10:13Z`), `keep_going_on_credits: false` (usage-window gated; stops at window boundary rather than burning purchased top-up credits). Remaining window at probe time: `day 0.00% used (0 bp)`, `week 0.25% used (25 bp)`, `month 2.18% used (218 bp)`.

---

## 1. Live Tencent `hy4` Model Catalog & Pricing (`https://inference-api.nousresearch.com/v1/models`)

Inspected live `413`-model Nous Portal catalog (`2026-12-03`, credentials stripped):

| Model ID (Verified Live) | Canonical Slug / HF | Ctx / Max Out | Pricing (`$/1M` in / out / cache_read) | Original Price & Discount | Usage Mult / Tier | Reasoning Config (`default`) | Recommendation |
|---|---|---:|---|---|---|---|---|
| **`tencent/hy4`** | `tencent/hy4-20261104` (`tencent/Hy4`) | `1,048,576` / `65,536` | **`$0.1668` / `$0.5002` / `$0.0084`** | `$0.8340` / `$2.5010` (**`80%` off, `1/5x`**) | `2` (non-`top_tier`) | `["high","low","none"]` (`high`, `default_enabled: true`) | **PRIMARY PICK** (`1M` ctx, full Hy4, 80% discount, non-top-tier) |
| `tencent/hy4-flash` | `tencent/hy4-flash-20261116` (`tencent/Hy4-flash`) | `1,048,576` / `943,718` | `$0.0700` / `$0.2810` / `$0.0030` | `~1/4` params | `0.7` (non-`top_tier`) | `default_enabled: true` | High-volume / ultra-low-latency sweeps |
| `tencent/hy4-preview` | `tencent/hy4-preview-20260827` (`49B/770B MoE`) | `1,048,576` / `64,000` | `$0.7506–$0.8340` / `$2.2509–$2.5010` | UTC time-band override | **`7` (`top_tier: true`)** | `["high","low","none"]` (`high`) | **AVOID** (`4.5–5x` cost + burns `top_tier` quota vs `tencent/hy4`) |
| `tencent/hy3` | `tencent/hy3-20260706` (`295B/21B MoE`) | `262,144` / `128,000` | `$0.0825–$0.1320` / `$0.3300–$0.5280` | UTC time-band override | `1` | `["high","low","none"]` (`high`) | Prior generation fallback |

**Stale-Default Warning:** `$HOME/.hermes/config.yaml` currently sets `model.default: "tencent/hy4-flash:free"`, which is **absent** from live Nous Portal `/v1/models` as of `2026-12-03` (current live `:free` SKUs on Nous Portal are `upstage/solar-mini-4-5:free` and `stepfun/step-3.7-flash:free`). Always pass `-m tencent/hy4` explicitly.

---

## 2. Exact Verified Invocation Recipes & Guardrails

### A. Pure-Synthesis / Zero-Tool Isolated Mode (`hermes chat` + `--safe-mode`) — RECOMMENDED FOR RESEARCH
Disables `config.yaml`, `AGENTS.md`, `SOUL.md`, `memory`, preloaded skills, plugins, MCP servers, and all tool schemas (`-t ""`), cutting idle system prompt overhead by **`-93.4%`** (`9,302 -> 611` input tokens):

```bash
timeout 600 hermes chat \
  --query-file "$PROMPT_MD" \
  --oneshot -Q \
  --safe-mode \
  -t "" \
  --reasoning high \
  --in "$HOME/.cache/aletheia-snaps/<isolated_empty_dir>" \
  --provider nous \
  -m tencent/hy4 \
  --source tool \
  --format stream-json \
  > "$OUT_JSONL"
```

- **Verified Smoke Telemetry (`2026-12-03`):** `rc=0`, `duration_ms=9083` (`9.1s`), `tokens={input: 611, output: 38, cache_read: 512}`.
- **Measured Heavy-Reasoning Wall-Time Behavior (`2026-12-03`):**
  - `tencent/hy4` streams at `~111 tok/s` across reasoning + answer tokens.
  - With `--reasoning high` (`default_effort: "high"` on `tencent/hy4`), open-ended mathematical/architectural synthesis generated **`13,689` reasoning tokens (`19,889` out, `~205s` wall time, `$0.0102` est.)** on Prompt B and **`56,315` reasoning tokens (`61,184` out, `551.1s` wall time, `$0.0308` est.)** on Prompt A — right near the `65,536`-token completion ceiling!
  - **Timeout Rule:** Always pass `timeout 720`–`900` for `--reasoning high` single-shot synthesis (`240s`/`300s` triggers premature `RC=124` on the outer client while the underlying session still completes in `state.db`). Use `--reasoning low` or `--reasoning none` for `<60s` bounded single-turn jobs.
  - **Multi-Turn Audit Throughput (`gateway`):** Agentic read-only turns on `tencent/hy4` average **`3.5s–26.0s` per API call** with `90%–99%` prompt-cache hit rates after turn 1.
- **Zero-Hermes-4 Auxiliary Verification (`hermes -z --usage-file`):** Top-level `hermes -m tencent/hy4 --provider nous --reasoning high --safe-mode -t "" --in "$ISOLATED_DIR" --usage-file "$USAGE_JSON" -z "$(cat "$PROMPT_MD")"` recorded `auxiliary: {api_calls: 0, estimated_cost_usd: 0}` on verified single-shot runs (`0` Hermes-4 or background-review calls; `$0.00009`–`$0.0308` estimated cost covered under `Hermes Plus` usage window without touching purchased credits).
- **Important `v0.23.4` CLI Quirk:** Passing `--format stream-json`, `--safe-mode`, or `--ignore-user-config` routes `cmd_chat` through `launch_gateway_chat` (`hermes_cli/main.py:1496`), which **rejects `--run-budget`** (`exit_code=2: Unsupported gateway CLI options: --run-budget`). Furthermore, `--format stream-json` with `--safe-mode` buffers long reasoning phases and can trigger auto-continuation if a turn approaches completion limits; prefer `hermes -z --safe-mode -t "" --usage-file <USAGE_JSON>` with OS `timeout 720..900` for pure-synthesis prompts.

### B. `ext_worker_run.py` Wrapped Mode (For Read-Only Public Snapshot Audits)
`ext_worker_run.py --cli hermes` invokes classic text mode (`hermes chat --query-file <PROMPT> --oneshot -Q --max-turns 48 --run-budget <TIMEOUT> --in <CWD> -m <MODEL>`), where `--run-budget` **is** supported:

```bash
HERMES_IGNORE_RULES=1 python3 -I -B \
  "$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py" \
  --cli hermes \
  --model tencent/hy4 \
  --prompt "$PROMPT_MD" \
  --log "$LOG_PATH" \
  --cwd "$ISOLATED_SNAP_DIR" \
  --timeout 600
```

- **Verified Smoke Telemetry (`2026-12-03`):** `rc=0`, `elapsed=10.1s`, bounded `<=18L` summary + M1 `homing` readout.
- **Always export `HERMES_IGNORE_RULES=1`** when calling `ext_worker_run.py --cli hermes` (since `ext_worker_run.py` does not pass `--ignore-rules` or `-t` flags itself), and point `--cwd` strictly at an isolated snapshot directory (`$HOME/.cache/aletheia-snaps/<track>/`).
- **SOP-11 / H4 Compliance:** Never pass `--model` containing `claude` (`H4` `rc=3`), never pass `hermes-4*`, never switch `/model` mid-chat, and never point `hermes` at API-key billing when Nous subscription OAuth is active.

---

## 3. ZDR & Private-Repo Audit Suitability Verdict

- **Private-Repo / Confidential ZDR Audits: NOT SUITABLE via Hermes Nous Portal.**
  - Evidence (`$HOME/.hermes/hermes-agent/website/docs/integrations/nous-portal.md` & `user-guide/features/provider-routing.md`):
    1. Nous Portal decides backend routing centrally per model (routing across OpenRouter, proprietary, or secondary backends, changeable over time).
    2. Nous Portal **does not accept caller-supplied `provider` routing objects** (`provider_routing.data_collection: "deny"` is never sent to Portal and has no effect).
    3. `/api/v1/models/*/endpoints` is not exposed (`HTTP 404`), and `hermes` persists session transcripts locally in `$HOME/.hermes/state.db` (`--source tool` only tags the session source).
  - **Rule:** Route **private/unreleased repositories, sensitive diffs, credentials, or NDA artifacts** strictly through verified-ZDR providers (`opencode-go/glm-5.3`, off-peak `opencode-go/deepseek-v4.1-flash`, `qwen4-max` on `qwen` CLI, or OpenRouter with explicit `data_collection: "deny"`).
- **Public-Repo & Domain-Stripped Synthesis: HIGHLY SUITABLE.**
  - Ideal for: (1) domain-stripped mathematical/algorithmic/architectural synthesis & adversarial brainstorming, (2) cross-family verification/auditing of **public** repositories (`Foundation-0/*`, `Moissanite-Labs/*` public snapshots), and (3) burning unused `Hermes Plus` subscription capacity (`97.8%` monthly window remaining before `2026-12-10` reset) at `$0` marginal credit cost.
