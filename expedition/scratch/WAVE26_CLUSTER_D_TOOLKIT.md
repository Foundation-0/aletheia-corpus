# Wave-26 Cluster D Toolkit Excavation: `gemini-skills`, `mcp-toolbox`, & `modelcontextprotocol/servers` (`P288a..c`)

- **Timestamp:** `2026-11-29` (`SOP-9`, `SOP-16`, `SOP-18`, `SOP-19`, `Law 4`, `Law 5`)
- **Execution Mode & Strict Read-Only Boundary:** Strictly **CPU-only** and **read-only** against `$HOME/.config`, `$HOME/.gemini/config`, `$HOME/.agents/skills`, and `cartography/epistemic_rag.sqlite` (`0` global MCP servers installed, `0` config files modified, `0` tokens/secrets/credentials read or exposed, `0` `unix_home_path` leaks).
- **Deliverables:**
  - Synthesis & Integration Matrix (this report): `$HOME/Projects/expedition/scratch/WAVE26_CLUSTER_D_TOOLKIT.md`
  - Cycle-Free Link & Interposition DAG (`32` nodes, `50` directed edges, Kahn `topo_visited = 32`, `cycle_free_verified = true`): `$HOME/Projects/expedition/scratch/WAVE26_CLUSTER_D_DAG.json`

---

## 1. Live Repository Excavation (`SOP-9`, `SOP-10`, `SOP-18`)

All repositories and siblings below were verified public (`isPrivate == false`) via live GitHub REST API, `git` shallow/sparse inspections under `$HOME/.cache/wave26-toolkit/`, and `hf` CLI portfolio queries.

### 1.1 Primary Cluster D Manifest & `SOP-9` Non-Default Branches / Open PRs

| ID | Repository (`isPrivate=false`) | Stars / Forks / Open Issues | Default Branch & Head OID | License & Latest Release | Non-Default Branches (`SOP-9`) | Open PRs (`SOP-9`) & High-Signal Findings |
|---|---|---|---|---|---|---|
| **`P288a`** | [`google-gemini/gemini-skills`](https://github.com/google-gemini/gemini-skills) | `4,835★` / `523` / `15` | `main` @ `c4d0c62c1240` (`2026-11-19`) | `Apache-2.0`; `0` releases/tags (plugin manifests `v2.8.0`) | **`23`:** `feat/genie-4-live-world`, `feat/gemini-4-{argon,hydrogen}`, `add-embeddings`, `add-{carbon,neon}`, `add-agent-hooks-doc`, `managed-agent-update`, `iap-agents-update`, `cursor-marketplace-release`, `mdformat`, `fix/gemini-api-cli-v0.4.5`, etc. | **`10` open:** `#102` (`genie-4-live-world`, `v2.9.0`), **`#91`** (`fix(omni-flash): harden video utilities, timecode parsing, and URI normalization`), **`#90`** (structured output dev skill), `#87` (error handling guidance), `#82`, `#79` (`cursor` rules+icon), `#61`, **`#56`** (`mdformat` CI + `scripts/format.{py,sh}`), `#54`, `#43` (`gemini-nano-dev`). |
| **`P288b`** | [`googleapis/mcp-toolbox`](https://github.com/googleapis/mcp-toolbox) | `16,999★` / `1,819` / `459` | `main` @ `ff628a9eaa33` (`2026-11-27`) | `Apache-2.0`; `>=30` releases, latest **`v1.18.0`** (`2026-11-20`) | **`230`:** `feat/build-with-mcp-toolbox-plugin`, `feat/answer-questions-skill`, `feat/agent-memory-mvp`, `fix/toolset-boundary-enforcement`, `feat/secure-param-{infra,protocols}`, `anubhav-readonly-spanner`, `acp`, `evalbench/spanner`, etc. | **`276` open**, incl. **`#4624`**/`#4620`/`#4566`/`#4506` (`sqlite` `list_tables` FK/prefix/generated/composite-PK fixes), **`#4585`** (`fix(source/sqlite): return text that looks like a JSON scalar as a string`), **`#4325`** (`mark read-only custom SQL tools with readOnlyHint`), **`#3674`** (`ReadHeaderTimeout` Slowloris fix), **`#3598`** (`inputSchema` validation compositions), `#3319` (`auto schema discovery`). |
| **`P288c`** | [`modelcontextprotocol/servers`](https://github.com/modelcontextprotocol/servers) | `92,334★` / `12,004` / `31` | `main` @ `b502fd9fc711` (`2026-11-27`; `v2/main` @ `c007594` `0`-diff) | `NOASSERTION` at repo level (`MIT`/per-pkg `LICENSE`); latest **`v2.6.0`** (`2026-11-27`) | **`9`:** `v2/main`, `v2/release/1.0.0`, `v2/chore/{5270-git,5272-everything,5274-sequentialthinking,5441-memory}-rollup`, `v2/enhancement/5416-memory-array-param-descriptions`, `feat/everything-dual-era-2026-07-28`, `release-pipeline-phase-2`. | **`0` open** on `main` (`main-source.yml` gates PRs through `v2/main`, with `mcp-interface-diff.yml`, `perFile` 90% branch coverage, DCO signoff, dual-era `2025-11-25` + `2026-07-28` smoke). |

### 1.2 Symmetric GitHub + Hugging Face Portfolios & High-Signal `SOP-18` Siblings

| Org | Public GH Repos | Public HF (`M/D/S`) | Key Verified `SOP-18` Siblings (`isPrivate=false`) |
|---|---|---|---|
| **`google-gemini`** (HF parent `google`) | `52` | `google-gemini`: `0/0/0`; `google`: `>=20` each (`gemma-4-26B-A4B-it`, `gemma-4-E4B-it`, `embeddinggemma-2`, `physical-engineerings-last-exam`) | [`google-gemini/gemini-cli`](https://github.com/google-gemini/gemini-cli) (`109,333★`, `Apache-2.0`), [`google-gemini/gemini-api-cli`](https://github.com/google-gemini/gemini-api-cli) (`4,390★`, `Apache-2.0`), [`google-gemini/demolab`](https://github.com/google-gemini/demolab) (`2,094★`, `Apache-2.0`, covered in Wave-23c `P244a`), `google-gemini/cookbook` (`18,045★`), `google-gemini/genai-processors` (`2,126★`), `google-gemini/hermes-gemini-api-plugin` (`8★`). |
| **`googleapis`** | `1,149` | `0/0/0` | `googleapis/python-genai` (`4,095★`), `googleapis/js-genai` (`1,719★`), `googleapis/go-genai` (`1,211★`), `googleapis/java-genai` (`402★`). |
| **`modelcontextprotocol`** | `49` | `0/0/0` | **[`modelcontextprotocol/ext-skills`](https://github.com/modelcontextprotocol/ext-skills)** (`846★`, `Apache-2.0`, `main`, pushed `2026-11-29`, `SEP-2640` Final `io.modelcontextprotocol/skills` spec + `docs/archive/threat-model.md`!), `modelcontextprotocol/registry` (`7,510★`), `modelcontextprotocol/modelcontextprotocol` (`9,789★`), `modelcontextprotocol/access` (`53★`). |

---

## 2. Ground-Truth Code & Architecture Audit vs. Existing Antigravity + Aletheia Stack

### 2.1 Existing Local Antigravity + Aletheia Baseline (Read-Only Inventory)
- **Plugins (`agy plugin list`):** `aletheia-deck-bridge` (`1.0.0`, 2 hooks: `PreInvocation` + `PostToolUse`) and `aletheia-research` (`2.0.0`, 1 skill, 1 rule, 1 hook `pre-invocation` re-anchor).
- **MCP Servers (`agy mcp list`):** `No MCP servers configured.` Built-in/local MCP tooling consists of `$HOME/.gemini/antigravity-cli/mcp/{alphaxiv,chrome_devtools}` definitions and `$HOME/Projects/expedition/tools/alphaxiv_mcp.py` (stdlib Streamable HTTP client reading API key from file without logging it).
- **User Skills:** `$HOME/.gemini/config/skills/` (`aletheia-hf-publish` + symlinks `diagnose-crash`, `omarchy`, `omarchy-app`) and `$HOME/.agents/skills/` (`hf-cli`, `superwhisper` + symlinks).
- **Context Overlap Friction (`aletheia-research`):** `rules/AGENTS.md` is `23,469 B` (just below the `24,000 B` ceiling) and `skills/aletheia-research/SKILL.md` is `23,399 B` (`113` dense lines), duplicating SOP-6..22 summaries and `aletheia` CLI commands across both files.
- **Target Local SQLite Asset (`cartography/epistemic_rag.sqlite`):** `1,038` `nodes` (`portal` 249, `track` 242, `primary_treatise` 188, `repo` 149, `pr` 132, `exact_operator` 30, `hf_artifact` 25, `obstruction` 13, `historical_tradition` 7, `theorem_lean` 3), `14,802` `edges` (`PRIMARY KEY (src, dst, edge_type)` across `PROVES_OPERATOR`, `SHARES_EXACT_INVARIANT`, `OBSTRUCTS`, `INTERPOSES_WITH`, `CITES_PRIMARY`, `FORKS_OR_DEPENDS`), `fts_chunks` (`FTS5`, `1,038` rows), and `meta` (`6` rows).
- **Host Runtimes:** `node`/`npx`, `uv`/`uvx`, `python3`, `docker`, `gh`, and `hf` are installed; `go` compiler is not installed in `PATH` (so `mcp-toolbox` runs via pinned release binary + SHA-256 check, `uvx toolbox-server==1.18.0`, or pinned `@toolbox-sdk/server@1.18.0`).

### 2.2 Deep Source Findings in `P288a..c` + `ext-skills`

1. **`P288a` (`google-gemini/gemini-skills`):**
   - **6-Manifest Cross-Harness Packaging:** Ships `plugin.json` (native `agy plugin install`), `.agents/plugins/marketplace.json`, `.claude-plugin/{plugin,marketplace}.json`, `.codex-plugin/plugin.json`, and `.cursor-plugin/plugin.json` from a single `./skills` root.
   - **4 Main Skills + Open PRs:** `gemini-api-dev` covers `Interactions API` (`v1`), `Decisions API` (`gemini-decision-1` on `v1beta`: `client.decisions.create` evaluating `1..1,000` `noul` yes/no, `choice`, or `score` questions over shared multimodal context with **`0` output tokens** and calibrated probabilities), `gemini-embedding-2`, and `antigravity-preview-09-2026` / `deep-research-max-preview-04-2026`; `gemini-api-cli` documents `--agent-mode` TOON output, `--dry-run`, `--jq`, and avoiding raw `--schema` (`92 KB`) context dumps; `gemini-live-api-dev` (WebSockets); `gemini-omni-flash-api` (video) where **`upload_file.py:28-60` (`sanitize_error`)** explicitly strips query strings and redacts `AIza...`, `AQ....`, `ya29....`, Bearer tokens, and active env API keys before printing errors. PR `#91` fixes a real bug in `prep_video.py:17` (`--start last` hardcoding `target_dur = 10.0` instead of `--duration`).
2. **`P288b` (`googleapis/mcp-toolbox`):**
   - **SQLite Security & Quirks Audit (`internal/sources/sqlite/sqlite.go`, `internal/tools/sqlite/`, `internal/prebuiltconfigs/tools/sqlite.yaml`):**
     - `sqlite.go:87-89` returns `IsReadOnly() = false`, and `Config` has no dedicated `readOnly` YAML key, **but** `initSQLiteConnection` (`sqlite.go:170`) passes `dbPath` verbatim to `sql.Open("sqlite", dbPath)` using pure-Go `modernc.org/sqlite` — so URI `file:<abs_path>?mode=ro` enforces SQLite-driver read-only mode.
     - **CRITICAL WARNING against `--prebuilt sqlite`:** `internal/prebuiltconfigs/tools/sqlite.yaml` exposes `execute_sql` (`type: sqlite-execute-sql`, accepting arbitrary SQL including writes/`ATTACH`/`PRAGMA`), AND both `sqlitesql.go:84` and `sqliteexecutesql.go:79` default to `tools.NewDestructiveAnnotations` unless `annotations: { readOnlyHint: true, destructiveHint: false, idempotentHint: true }` is explicitly set (PR `#4325` is still open!). Custom `tools.yaml` using **strictly `type: sqlite-sql` with `?1`/`?2` positional parameters** (and zero `templateParameters`) eliminates arbitrary SQL execution.
     - **Data-Type & Schema Quirks Caught via `SOP-9`:** `sqlite.go:144-150` runs `json.Valid()` on every string column (emitting `json.RawMessage`), so `operator_tags_json` parses as structured JSON, while plain text scalars like `"123"`/`"true"` also parse as JSON unless PR `#4585` lands. PR `#4506` addresses composite PK column ordering (relevant to `edges` `PRIMARY KEY (src, dst, edge_type)`).
     - **Startup Update Check (`cmd/internal/options.go:116, 322-372`):** By default spawns a goroutine hitting `https://api.github.com/repos/googleapis/mcp-toolbox/releases/latest`; pass **`--disable-version-check --disable-reload`** (`cmd/internal/flags.go:41`, `cmd/root.go:121`) for strict offline/silent operation.
   - **Skills-Over-MCP (`SEP-2640`) & Skill Codegen:** `internal/resources/skills/{discover,validate}.go` serves `skill://<path>/SKILL.md` with per-request `sha256:` digests on MCP `2026-07-28`, while `cmd/internal/skills/command.go` (`skills-generate`) compiles any `tools.yaml` toolset/group into standalone `SKILL.md` + `assets/tools.yaml` + Node scripts (or `toolbox invoke` CLI) with **zero persistent MCP server token overhead**.
   - **Extensions & Evals:** `com.google.cloud/toolbox.v1` (`extensions/2026-07-28/`) separates `secureInputSchema`/`secureArguments` (`secure: true`) out-of-band from LLM context, and `evals/run_configs/toolbox.yaml` scores `trajectory_matcher`, `turn_count`, `agent_steps`, `tool_call_latency`, and `effective_billed_tokens`.
3. **`P288c` (`modelcontextprotocol/servers` + sibling `modelcontextprotocol/ext-skills`):**
   - **7 Reference Servers (explicitly marked educational/reference in `README.md:9`):**
     - `fetch` (`mcp-server-fetch==2026.11.27`): **SSRF-hardened** (`_NON_PUBLIC_NETWORKS` blocking RFC1918, loopback, CGNAT, `169.254.169.254` on every redirect hop + `pin_direct_connections` against DNS rebinding), **5 MiB decoded cap** (allows only `gzip`/`deflate`), `Accept: text/markdown, text/html;q=0.9`, `start_index`/`max_length` paging, `readOnlyHint: true`.
     - `filesystem` (`v2.4.1`): `--read-only`, `--read-only-dir`, `--confine-roots`, symlink `realpath` checks, Windows ADS/device guards — well-engineered, but redundant with Antigravity native sandbox file tools.
     - `git` (`2026.11.27`): exposes write tools (`git_commit`, `git_add`, `git_reset`, `git_checkout`, `git_merge`) with **no `--read-only` mode**, though `git_remote` implements crisp URL userinfo/query credential redaction.
     - `memory` (`v2.2.2`), `sequentialthinking` (`v2.2.0`), `time` (`2026.11.27`), `everything` (`v2.4.0`): either superseded by `epistemic_rag.sqlite` / native model thinking / stdlib `zoneinfo`, or (`everything`) a protocol test fixture exposing env vars (`get-env`) and arbitrary HTTP fetch (`gzip-file-as-resource`).
   - **Empirical Skill Authoring & Quality-Gate Science (`docs/skill-authoring.md`, `docs/quality-gate.md`):**
     - Measures **first-move reachability** (`--max-turns 1`) + handoff chains (`CHAIN_MAX_TURNS=14`) + cross-skill **negative cases** (showing adding unused skills drops trigger accuracy via attention crowding!).
     - Proves `AGENTS.md` overlap causes either `0%` misses or oscillating flakiness (`33..100%`).
     - Bans `$0`–`$9` and `$ARGUMENTS` in skill bodies (rewritten silently during slash-command argument expansion) and enforces `mcp-interface-diff.yml`, `perFile` 90% branch coverage, DCO, and dual-era (`2025-11-25` + `2026-07-28`) boot smoke.
   - **Threat Model (`ext-skills/docs/archive/threat-model.md`):** Establishes that unsigned server-supplied `sha256:` digests verify *consistency, not trust*, recommends immutable host-private skill installation, and flags Unicode tag prompt injection (`CYA-GAP-01`).

---

## 3. Turn-0 7-Pillar Interposition (`SOP-19` / `CS-28`) & `SOP-16` Heritage Check

Executed `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --top-k 10 --json` across `P288a`, `P288b`, `P288c`, and unified stripped Cluster D primitives:
- **Automated Pillar Hits:** Unified Cluster D hit **`2/7`** pillars (`verification_swarm` score `5`: `cache`, `verifier`, `autonomous agent`, `evaluation suite`, `token usage`; `architecture_silicon` score `1`: `cache`). Individual runs: `P288a` `1/7` (`verification_swarm`), `P288b` `0/7`, `P288c` `0/7`. Top RAG hits: `track:track-s44-formal-agent-quantum-hodge-tomography`, `track:track-s42-fisher-waterfilling-kintsugi-margins`, `repo:Foundation-0/bayt-al-hikma`, `track:track-s201-research-dag`, `track:track-s146-epistemic-rag-graph`, `track:track-s168-aletheia-velocity-engine`, `portal:P254` (`google-gemini/demolab` + `gemini-skills`), `track:track-s158-sop-gap-curator`.

| Pillar | Status (`Law 5`) | Exact-Operator / Structural Transfer (`⧅`) or Explicit Obstruction (`⧇`) |
|---|---|---|
| **`verification_swarm`** (`Foundation-0/aletheia`, `CS-01..CS-31`) | **HIT (Score `5`) -> `TIER 1/2`** | **Direct transfer:** `mcp-toolbox` `evals/` (`turn_count`, `effective_billed_tokens`) $\leftrightarrow$ `CS-08` compute-cap accounting; `servers/docs/skill-authoring.md` (`AGENTS.md` overlap + `--max-turns 1` evals) + `ext-skills/threat-model.md` (Unicode tag injection) $\leftrightarrow$ `aletheia safety-scan` (`CYA-GAP-01..06`) & `aletheia-research` slimming; `mcp-interface-diff` $\leftrightarrow$ `aletheia` JSON schema parity. |
| **`architecture_silicon`** (`Moissanite-Labs/*`) | **HIT (Score `1`) -> `N/A` Kernel Wall** | **`Law 5` obstruction:** `cache` hit reflects MCP/LLM prompt-cache hints (`cacheScope`/`ttlMs`, `AGENTS.md` token budget), NOT `sm_86` SRAM/KV quantization silicon. Indirect operational transfer: read-only SQLite `epistemic_rag` + `fetch` speed up `Moissanite-Labs` citation lookup without touching GPU VRAM (`0 MiB` VRAM). |
| **`optimization_quantization`** (`SiliQuant` / `Weft`) | **miss -> `N/A` Confirmed** | **`Law 5` obstruction:** Zero lattice/quantization operators in Cluster D (toolkit protocols only). |
| **`pure_math_formal`** (`math0`, `Proven-Commons/sqlite`) | **miss -> `SOP-16`/Tool Bridge** | **Confirmed bridge:** Local `epistemic_rag.sqlite` query toolset exposes `math0`/`theorem_lean` nodes cleanly; `Proven-Commons/sqlite` is a Lean SQLite binary-format reader (distinct domain from Go `modernc.org/sqlite` runtime server). |
| **`bio_connectome`** (`Track S102` MaleCNS) | **miss -> `N/A` Confirmed** | Zero connectome/biosignal structure (`Law 5`: do not conflate MCP "memory graph" JSONL with biological signed routing graphs). |
| **`physical_engineering`** (`OptiFab`) | **miss -> `N/A` Confirmed** | Zero physical mechanics, thermal, or kinematics primitives. |
| **`historical_heritage`** (`Foundation-0/bayt-al-hikma`, `SOP-16`) | **miss -> Read-Only Access Bridge** | **`epistemic_rag.sqlite` holds `188` `primary_treatise` + `7` `historical_tradition` nodes:** read-only `sqlite-sql` FTS5/edge tools accelerate cross-archive heritage lookup while preserving `OWN_TERMS_FIRST` invariants untouched on disk. |

---

## 4. Actionable Adopt / Adapt / Skip Matrix & Ready-to-Review Snippets

> [!IMPORTANT]
> **Read-Only Guarantee:** No global `$HOME/.gemini/config` or `mcp_config.json` files were modified. All snippets below use pinned versions, `$HOME` (no `unix_home_path` / tilde leaks), zero auto-yes runner flags, and strict read-only modes for PI/coordinator approval.

### Tier 1 — Immediate High-ROI Safe Wins (Adopt / Adapt Now)

| # | Target | Decision | Exact Scope & Why It Beats Current Tooling | Risk / Guardrail |
|---|---|---|---|---|
| **T1-1** | **`googleapis/mcp-toolbox` (`v1.18.0`)** custom read-only `sqlite-sql` toolset on `cartography/epistemic_rag.sqlite` | **ADOPT (Custom YAML, NOT `--prebuilt`)** | Replaces ad-hoc `python3 - << 'PY'` sqlite3 snippets with 4 typed, bounded, parameterized FTS5/graph/node-inspection tools (`search_epistemic_fts`, `get_epistemic_node_detail`, `get_epistemic_node_neighbors`, `count_epistemic_corpus`). Works over stdio MCP OR zero-MCP-context CLI via `toolbox-server invoke` / `skills-generate`. | **Must** pass URI `file:${EP_RAG_DB}?mode=ro`, explicit `annotations: { readOnlyHint: true, destructiveHint: false, idempotentHint: true }`, `--disable-version-check --disable-reload`; **forbid** `sqlite-execute-sql` and `templateParameters`. Account for `json.Valid()` parsing (`#4585`). |
| **T1-2** | **`modelcontextprotocol/servers` `mcp-server-fetch` (`v2026.11.27`)** | **ADOPT (Pinned `uvx`)** | Fills Antigravity's gap between summary-only `search_web` and sandbox-blocked `curl`: returns clean paginated Markdown (`Accept: text/markdown`) with built-in SSRF private/metadata-IP & redirect-hop blocking + 5 MiB decoded limit. | Pin exact version (`mcp-server-fetch==2026.11.27`); **never** pass `--allow-private-ips` or `--ignore-robots-txt`; pass `--no-readability-js` to stay pure-Python and prevent runtime `npm` installs for `readability_js`. |
| **T1-3** | **`servers/docs/skill-authoring.md` + `mcp-toolbox/skills/maintainer` patterns** -> **`aletheia-research` plugin slimming** | **ADAPT** | Fixes the `23,469 B` `AGENTS.md` vs `23,399 B` `SKILL.md` duplication causing turn-0 context tax and rule/skill oscillation; adds `PROPOSE-ONLY:` / Evidence Rule (`file:line` or `[UNVERIFIED]`), `--max-turns 1` skill reachability + negative-case tests, and `$0`–`$9`/`$ARGUMENTS` linting. | Enforce negative eval cases across every model-invoked skill so adding skills does not dilute existing triggers; keep `rules/AGENTS.md` strictly `< 12 KB` invariants + pointers. |
| **T1-4** | **`gemini-skills` (`sanitize_error`, multi-harness manifests, `gemini-decision-1`)** | **ADAPT** | (a) Add `sanitize_error()` regex + URL userinfo/query redaction (`servers/src/git`) to `tools/alphaxiv_mcp.py` & expedition clients; (b) ship `.agents/plugins/marketplace.json` alongside `plugin.json` in `Foundation-0/aletheia`; (c) evaluate `gemini-decision-1` (`v1beta` `noul`/rubric, 0 output tokens) for cheap non-RL pre-screening. | Strictly **never** use `gemini-decision-1` or any hosted classifier as sole verification (`SOP-11` non-Gemini council remains mandatory) or on restricted RL workflows. |

### Tier 2 — Adapt as Aletheia / Plugin Infrastructure Upgrades

1. **Out-of-Band `secureParams` & `groups/list` (`mcp-toolbox` `com.google.cloud/toolbox.v1`):** Adopt `secure: true` schema separation for any future authenticated MCP tools (`alphaxiv`, private telemetry) so tokens never enter LLM arguments or completion logs.
2. **`io.modelcontextprotocol/skills` (`SEP-2640` via `ext-skills` & `mcp-toolbox`) + `threat-model.md` Gates:** Verify per-file `sha256:` manifests on external skill ingestion, stage into immutable non-writable paths, and run `aletheia safety-scan` (`CYA-GAP-01..06`) to block hidden Unicode-tag prompt injections (`T1` in `threat-model.md`).
3. **`modelcontextprotocol/servers` Quality Gate (`interface-diff`, `perFile` 90% branch coverage, `gate-lease`) + `gemini-skills` PR `#56`/`#91`:** Port `interface-diff` into `aletheia` CLI `--json` schema regression checks (`PREREG`/verdict fields) and adopt `mdformat` CI + PR `#91`'s timecode/URI boundary checks.
4. **`mcp-toolbox` `evals/` (`trajectory_matcher` + `effective_billed_tokens`) + `aletheia` `CS-08`:** Reuse `evalsets/*.json` conversation-plan + trajectory + billed-token scoring templates to benchmark swarm tool efficiency without inflating `CS-08` budgets.

### Tier 3 — Skip (Redundant or Security/Context-Bloat Risk)

| Target | Decision | Exact Engineering Reason |
|---|---|---|
| `mcp-toolbox --prebuilt sqlite` | **SKIP** | Ships unrestricted `execute_sql` (`sqlite-execute-sql`) and currently omits `readOnlyHint: true` (open PR `#4325`). |
| `@modelcontextprotocol/server-filesystem` (`v2.4.1`) | **SKIP** | Redundant with Antigravity native sandbox `read_file`/`write_file`/`edit_file`; adds tool-list tokens without surpassing workspace confinement. |
| `mcp-server-git` (`2026.11.27`) | **SKIP (server)** / **ADAPT (URL redactor)** | Exposes write tools (`git_commit`, `git_reset`, `git_merge`, `git_checkout`) with **no `--read-only` flag**; redundant with sandboxed `run_command` `git`. |
| `@modelcontextprotocol/server-memory` (`v2.2.2`) | **SKIP** | Flat `memory.jsonl` toy graph is strictly dominated by `cartography/epistemic_rag.sqlite` (`1,038` nodes, `14,802` edges, FTS5, exact-$\mathbb{Q}$ RRF/PPR). |
| `@modelcontextprotocol/server-sequential-thinking` (`v2.2.0`) | **SKIP** | Pure in-memory JSON scratchpad echo; superseded by native thinking models + `update_steps`, adding tool round-trip latency and prompt bloat. |
| `mcp-server-time` (`2026.11.27`) & `@modelcontextprotocol/server-everything` (`v2.4.0`) | **SKIP** | `time` is trivial via Python `zoneinfo`/`date`; `everything` is an insecure test harness (`get-env`, arbitrary `gzip-file-as-resource`) unsuitable for research workspaces. |
| `gemini-live-api-dev`, `gemini-omni-flash-api`, PR `#102` `genie-4-live-world` | **SKIP (global install)** | Multimodal WebSocket audio/video/world generation unused in core math/quant/CUDA workflows; installing unused skills degrades trigger recall (`skill-authoring.md`). |

---

### Appendix A — Verified Safe Reference Configurations (Staged on Disk Only, Do Not Auto-Apply)

#### A.1 Read-Only Parameterized `epistemic_rag_tools.yaml` for `mcp-toolbox` (`v1.18.0`)

```yaml
# Save e.g. to $HOME/.config/aletheia/epistemic_rag_tools.yaml (NOT applied yet)
kind: source
name: epistemic-rag-ro
type: sqlite
database: "file:${EP_RAG_DB}?mode=ro"
---
kind: tool
name: search_epistemic_fts
type: sqlite-sql
source: epistemic-rag-ro
description: Full-text FTS5 search over epistemic_rag.sqlite nodes (returns top matches, read-only).
annotations:
  readOnlyHint: true
  destructiveHint: false
  idempotentHint: true
  openWorldHint: false
statement: |
  SELECT f.node_id, n.node_type, n.org, n.title,
         substr(n.summary, 1, 320) AS summary_excerpt,
         n.operator_tags_json, n.obstruction_tags_json, n.is_verified_cert
  FROM fts_chunks AS f
  JOIN nodes AS n ON n.id = f.node_id
  WHERE fts_chunks MATCH ?1
  LIMIT ?2;
parameters:
  - name: query
    type: string
    description: SQLite FTS5 match expression (e.g., "lattice quantization" OR "hadamard")
  - name: limit
    type: integer
    description: Maximum rows to return (1..25)
    default: 8
    minValue: 1
    maxValue: 25
---
kind: tool
name: get_epistemic_node_neighbors
type: sqlite-sql
source: epistemic-rag-ro
description: Retrieve exact graph edges and connected nodes for a known node_id (read-only).
annotations:
  readOnlyHint: true
  destructiveHint: false
  idempotentHint: true
  openWorldHint: false
statement: |
  SELECT e.src, e.dst, e.edge_type, e.weight_num, e.weight_den,
         n.node_type AS neighbor_type, n.title AS neighbor_title
  FROM edges AS e
  JOIN nodes AS n ON n.id = CASE WHEN e.src = ?1 THEN e.dst ELSE e.src END
  WHERE e.src = ?1 OR e.dst = ?1
  ORDER BY e.edge_type, e.weight_num DESC
  LIMIT ?2;
parameters:
  - name: node_id
    type: string
    description: Exact node ID (e.g., "track:track-s146-epistemic-rag-graph" or "portal:P254")
  - name: limit
    type: integer
    description: Maximum edges to return (1..50)
    default: 20
    minValue: 1
    maxValue: 50
---
kind: tool
name: get_epistemic_node_detail
type: sqlite-sql
source: epistemic-rag-ro
description: Fetch exact metadata, summary, URL, operator/obstruction tags, and verification flag for a node_id (read-only).
annotations:
  readOnlyHint: true
  destructiveHint: false
  idempotentHint: true
  openWorldHint: false
statement: |
  SELECT id, node_type, org, title, summary, url,
         operator_tags_json, obstruction_tags_json, is_verified_cert, web_hit_count
  FROM nodes
  WHERE id = ?1;
parameters:
  - name: node_id
    type: string
    description: Exact node ID (e.g., "track:track-s146-epistemic-rag-graph" or "portal:P254")
---
kind: tool
name: count_epistemic_corpus
type: sqlite-sql
source: epistemic-rag-ro
description: Return corpus node counts grouped by node_type (read-only health/inventory check).
annotations:
  readOnlyHint: true
  destructiveHint: false
  idempotentHint: true
  openWorldHint: false
statement: |
  SELECT node_type, COUNT(*) AS node_count
  FROM nodes
  GROUP BY node_type
  ORDER BY node_count DESC;
---
kind: toolset
name: epistemic_rag_readonly
tools:
  - search_epistemic_fts
  - get_epistemic_node_detail
  - get_epistemic_node_neighbors
  - count_epistemic_corpus
```

#### A.2 Exact Pinned Launch / Registration Snippets (CYA-GAP-02 Clean)

```bash
# Option 1 (Zero-MCP Context Tax — Recommended): CLI invoke or Skill generation via pinned uvx
EP_RAG_DB="$HOME/Projects/expedition/cartography/epistemic_rag.sqlite" \
  uvx --from "toolbox-server==1.18.0" toolbox-server \
  --config "$HOME/.config/aletheia/epistemic_rag_tools.yaml" \
  --disable-version-check invoke search_epistemic_fts '{"query": "lattice quantization", "limit": 5}'

# Option 2 (MCP Stdio via agy mcp add — Pinned versions, zero auto-yes flags, offline version-check disabled)
agy mcp add \
  --env "EP_RAG_DB=$HOME/Projects/expedition/cartography/epistemic_rag.sqlite" \
  epistemic-rag -- uvx --from "toolbox-server==1.18.0" toolbox-server \
  --config "$HOME/.config/aletheia/epistemic_rag_tools.yaml" \
  --stdio --disable-reload --disable-version-check

# Option 3 (SSRF-Hardened Paged Markdown Web Reader — Pinned uvx, pure-Python HTML extraction)
agy mcp add web-fetch -- uvx "mcp-server-fetch==2026.11.27" --no-readability-js
```
