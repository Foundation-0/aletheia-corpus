# `aletheia-mcp-foundry` Technical Design & Verification Receipt

- **Date (UTC):** `2026-12-06`
- **Spend:** `$0.00` (local CPU only; `0` Modal calls, `0` Claude calls, `H4` compliant)
- **File-Ownership Split vs `@kaizen-core` (`#7193`, `#7194`):** `0` conflicts — untouched `rules/AGENTS.md`, `SKILL.md`, `profiles/`, `scripts/{reanchor_receipt,post_compaction_reanchor,crystal_formula_check,epistemic_health_check}.py`, `hooks/context_hygiene_pre.py`, `hooks/hygiene_policy.json`, `cartography/crystals/`, `PI_IDEAS_LEDGER.md`, `PI_INBOX.jsonl`, `RECOVERY_AND_CONVERGENCE_MAP.md`.
- **Pre-edit Backups:** `$HOME/.gemini/config/plugins/aletheia-research/backups/mcp_foundry_20261206T174811Z/{plugin.json,hooks.json}`.

---

## 1. 5-Portal Excavation & Architectural Synthesis (`SOP-9`, `Law 1`)

Full synthesis written to `$HOME/Projects/expedition/scratch/MCP_5PORTAL_SYNTHESIS.md` (`sha256:cf6c1433a3a8f73d95482c852318a63a6476e2feee5b2d2c882d1f6fabb05fe8`):

| Portal | Key Branches / PRs Excavated | Core Primitives Fused into `aletheia-mcp` |
| --- | --- | --- |
| `Proven-Commons/mcproof` | `feat/hardening-mcp-gaps-and-issue12` (`8695c9e9`, PR #16), `fix/pr3-r12-lean-harness-lineage-and-env-scrub` (`3a43cf0a`, PR #19), `feat/kkt-repair-budget-issue12` (`d4b8f24b`, PR #21), `feat/formal-verification-loop-v0.2` (`c2ed9ca5`, PR #6) | Proof-carrying SHA-256 `OracleReceipt`, comment/string/raw-string/guillemet/Char Lean 4 lexer (`def c : Char := '"'`), `O_NOFOLLOW` + `fstat(S_ISREG)` confinement, `LEAN_PATH` scrubbing, zero bare `assert` (`3x -I`). |
| `siliconcordat/mde` | `main` (`PROTOCOL.md`, `src/mcp.rs`, `src/broker.rs`), PR #9 (`fix/failclosed-seam-broker-depth-and-determinism`) | Read-before-write SHA-256 lock (`expected_sha256` on `crystal_patch`), dual `content` + `structuredContent` + `isError`, vendor `_meta` namespace, JSON depth & duplicate-key rejection, `--no-ext-diff --no-textconv --no-color` git safety. |
| `Moissanite-Labs/MDE` | `main` (`START-HERE.md`, `MEP.md`, `docs/research/2026-11-14-mcp-session-notes.md`, `2026-11-14-w-mcp-sketch.md`, `vendor/splices/dawe_gpatch/`), PR #2, PR #3 | SEP-2133 vendor `_meta` extension pattern preserving standard MCP wire invariants; context-economy razor-sharp 8-tool catalog. |
| `Moissanite-Labs/ethos` | `main` (`MEP.md`, `v0.1/SPEC.md`, `mep/server.py`), PR #7, PR #8 | Pure stdlib Python MCP server, dual NDJSON / `Content-Length` framing, protocol version negotiation, `annotations`, read-only `aletheia://` resources ("context, not authority"). |
| `ahrazzle/soko` | `main`, `feat/soko-verified-mcp-v0.4.0`, `feat/mcp-evidence-hardening`, `feat/formal-systems-mcp-v0.2.0` (`soko_mcp/server.py`, `.mcp.json`, `soko_mcp/integrity.py`) | Dual-framed binary stdio transport loop, batch JSON-RPC array handling, `SUPPORTED_PROTOCOLS` through `2026-07-28`, TCB `SHA256SUMS` verification. |

---

## 2. Ground-Up Local Stdio MCP Server (`aletheia-mcp`)

- **Location:** `$HOME/.gemini/config/plugins/aletheia-research/mcp_server/{__init__.py,security.py,handlers.py,aletheia_mcp_server.py}`
- **Plugin Registration:** `$HOME/.gemini/config/plugins/aletheia-research/mcp_config.json` (server key `"aletheia"` -> `mcp_aletheia-research_aletheia_<tool>` <= 52 chars < 64-char strict limit; `${PLUGIN_ROOT}` expansion; zero home-path literals; `/usr/bin/python3 -I -B`; `PYTHONDONTWRITEBYTECODE=1`) + `plugin.json` (`version: "2.1.0"`).
- **8 Proof-Carrying Tools:**
  1. `aletheia_interpose(query, top_k=5, use_caelis_cli=False)` — read-only SQLite FTS5 + exact operator/obstruction tag hits + pure-Python $SO(16)$-invariant 3-body Cayley-Menger triangle Gram similarity ($G = \hat{X}\hat{X}^\top$, $\det G_{123} \ge 0$, zero `torch`/`numpy`) + 1-hop graph neighbors + local `file:line` pointers (`36.00 ms` live over `1,131` nodes).
  2. `crystal_read(name)` — `O_NOFOLLOW` read of `cartography/crystals/<name>.md` (`coordinator` -> `coordinator_crystal.md`) with SHA-256 read lock, 5-slot breakdown, and formula count.
  3. `crystal_patch(name, slot, content, mode="append|replace", expected_sha256=None)` — atomic `tempfile` + `fsync` + `os.replace` with stale-token rejection (`ERR_STALE_READ_TOKEN`) and pre-commit formula-survival gate refusing destructive label-only wipes (`ERR_FORMULA_WIPE_BLOCKED`).
  4. `lean_verify(path, fresh=True, timeout_s=120)` — comment/string/Char-stripped static scan + `host_resource_guard.py --pool lean --wait-seconds 15 --exec --` (`max 2` concurrent) `lake build`/`lean` + optional `$HOME/.local/bin/leanchecker --fresh` returning `{ok, rc, theorem_count, sorry_count, axioms, forbidden_constructs, fresh_checked, pool_gated, elapsed_s, receipt_sha256}`.
  5. `ext_peer_ask(family, prompt, read_only=True, timeout_s=300, model=None, scope=None, dry_run=False)` — typed wrapper around `scripts/ext_worker_run.py` (`--pool ext-cli:3`) with **hard-coded `H4` (0-Claude)** enforcement (`ERR_H4_CLAUDE_FORBIDDEN` even with `--scope` or `model` smuggling).
  6. `swarm_health_snapshot(check_modal=False, modal_profile="ahraz-arifuddin")` — live `/proc/meminfo`, `/proc/loadavg`, `host_resource_guard.py --status --json`, active swarm roster (`killed!=true` ONLY), and optional read-only `modal --profile ahraz-arifuddin app list` (**hard-blocks `mlabs`** unconditionally with `ERR_MLABS_FORBIDDEN`).
  7. `pi_ledger_query(action="list|open_gaps|inbox", limit=20, query=None)` — structured query over `PI_IDEAS_LEDGER.md` (`LPI-*`/`HWI-*`) & `PI_INBOX.jsonl`.
  8. `audit_gate(path, safety_scan=True, lean_audit=False, timeout_s=60)` — confined `$HOME/.local/bin/aletheia audit-check --json` wrapper (hard-blocks `chabi/`).
- **5 Read-Only MCP Resources:** `aletheia://crystals/coordinator`, `aletheia://crystals/kaizen-core`, `aletheia://ledgers/pi-ideas`, `aletheia://ledgers/credits`, `aletheia://ledgers/recovery-map`.
- **Live Telemetry (Measured):**
  - Cold startup (`initialize` round-trip over fresh `/usr/bin/python3 -I -B` subprocess, 9 trials post-warmup): **median `18.35 ms`** (`min 17.95 ms`, `max 29.60 ms` — `2.7x` under `50 ms` target!).
  - Peak RSS: **`12.76 MiB`** after `initialize`, **`24.87 MiB`** after live `aletheia_interpose` (`36.00 ms`, `5` hits over `1,131` nodes — `16x` under `400 MiB` cap!).

---

## 3. Glob-Scoped Progressive Rules & Deterministic `PreToolUse` / `Stop` Guardrails

- **Glob-Scoped Rules (`rules/` — verified `trigger: glob` frontmatter, LF-only, `<24 KB`, zero home literals):**
  - `rules/lean_guard.md` (`globs: "**/*.lean"`)
  - `rules/modal_guard.md` (`globs: "**/*modal*.py"`)
  - `rules/external_writing_guard.md` (`globs: "**/README.md, **/hf-releases/**"`)
- **Deterministic Hooks (`hooks.json` group `"aletheia-deterministic-guards"` — zero conflict with `aletheia-context-hygiene`):**
  - `hooks/deterministic_safety_pre.py` (`PreToolUse`, matcher `run_command|read_file`):
    - Deterministic `"decision": "deny"` on `--profile mlabs` / `MODAL_PROFILE=mlabs`, direct `chabi/` secret reads/redirections/subshells, catastrophic `rm -rf /|~|$HOME`, and `git push --force|-f|--force-with-lease|+main`.
    - Safe non-breaking `"overwrite"` prepending `PYTHONDONTWRITEBYTECODE=1 ` on simple leading `python`/`python3`/`pytest` commands (verified live via `sh -c`).
    - Always emits explicit `"decision": "allow"` on passthrough & empty/non-JSON stdin without polluting `hook_errors.log` (fixed `#7199` live catch + isolated `ALETHEIA_HYGIENE_STATE_DIR` in tests; verified `HOOK_LOG_LINES before=10 after=10`).
  - `hooks/lean_stop_guard.py` (`Stop`):
    - 100% loop-safe: checks `continuationActive == True` FIRST (returns `{}`) and ignores non-`NO_TOOL_CALL` termination reasons.
    - Uses config-invariant `git diff --no-ext-diff --no-textconv --no-color --src-prefix=a/ --dst-prefix=b/ --unified=0 -- '*.lean'` (handling `diff.mnemonicprefix=true`!) + untracked `.lean` check + `mcproof` PR #19 comment/string/Char stripping to catch newly added bare `sorry`/`admit`.

---

## 4. Verification Matrix & Build-in-Public PR (`SOP-11b`)

- **`agy plugin validate $HOME/.gemini/config/plugins/aletheia-research --strict`:** `RC=0` (`skills 1 · agents 0 · rules 4 · hooks 4 · mcpServers 1 · sidecars 0`, `0` warnings/errors).
- **`aletheia diagnose $HOME/Projects/expedition`:** `status=HEALTHY`, `health_score=100.0`, `0` alerts, `0` warnings, `CS-01..CS-12 CLEAR`.
- **Unit & Live Subprocess Tests (`3x -I`):**
  - `tests/test_aletheia_mcp.py`: `6/6 OK` ×3 (`-I -B`, `-I -O -B`, `-I -B -W error`).
  - `tests/test_deterministic_guards.py`: `8/8 OK` ×3 (`-I -B`, `-I -O -B`, `-I -B -W error`).
  - Full plugin suite discovery (`test_context_hygiene.py` + `test_sop12_guard.py` + `test_aletheia_mcp.py` + `test_deterministic_guards.py`): **`86/86 OK`** (`0` regressions).
- **Hygiene & Safety Scans:**
  - `aletheia audit-check --safety-scan` on `mcp_server/`, `hooks/{deterministic_safety_pre,lean_stop_guard}.py`, `mcp_config.json`, `hooks.json`, `rules/{lean,modal,external_writing}_guard.md`: **`100% PASS`**, `0` leaks, `0` bare asserts, `0` CRLF, `0` safety findings, `PYCACHE=0`, `WEIGHTS=0`.
- **Build-in-Public PR (`SOP-11b`, `apros` prose):**
  - **`https://github.com/ahrazzle/soko/pull/83`** (branch `fix/mcp-stdio-framing-and-strict-json`, commit `3a298cf`): hardens `soko_mcp/server.py` stdio transport with 2 MiB frame bounds, truncated `Content-Length` checks, duplicate-key / non-finite / depth-32 JSON rejection, `-32600` empty-batch handling, updated `SHA256SUMS` (`21/21` `soko_mcp.integrity` PASS), and `tests/test_mcp_transport_hardening.py` (`6/6 OK` ×3 `-I`, `8/8` post-edit with `test_mcp_server.py`).

---

## 5. Artifact SHA-256 Manifest

```text
cf6c1433a3a8f73d95482c852318a63a6476e2feee5b2d2c882d1f6fabb05fe8  $HOME/Projects/expedition/scratch/MCP_5PORTAL_SYNTHESIS.md
bfb7628037cd85aaa84882c1adf3e431aab1e75cf50b35cfc06ece21d730a919  $HOME/.gemini/config/plugins/aletheia-research/mcp_config.json
15abe39935becd18fa0c38dcfb2b3ee7cf136fe42f3b5c185a7503921c27592a  $HOME/.gemini/config/plugins/aletheia-research/plugin.json
827fb0d9effbd380bbe5680b49371accbe0f23524931356d60181998626bfb30  $HOME/.gemini/config/plugins/aletheia-research/hooks.json
3879501a23fddd982809094b5f1dd7fe7699d07f934a1191677ebe495a635d3d  $HOME/.gemini/config/plugins/aletheia-research/mcp_server/__init__.py
7904ab4a346de05c2d917bcaf306138d5374bcc07d6976af16f24b10f156b88e  $HOME/.gemini/config/plugins/aletheia-research/mcp_server/security.py
f372353f6680abff1760dc5f09d3bdabf30e7471545c1028f0b7ad43f43e304f  $HOME/.gemini/config/plugins/aletheia-research/mcp_server/handlers.py
ff965a2c68ae4e564ff1d65c7af987d7228ba2f8c6d51dbe704d05de38ca5108  $HOME/.gemini/config/plugins/aletheia-research/mcp_server/aletheia_mcp_server.py
83f718535bd512000cfe0dbfd10d4acd01778051b6a11770bb32486d778c0c8c  $HOME/.gemini/config/plugins/aletheia-research/rules/lean_guard.md
58666bc83eae2eb09b112bf79577fed1b96827c6fd6175954c5042b298eac4e7  $HOME/.gemini/config/plugins/aletheia-research/rules/modal_guard.md
328f2e6f6036a79f902f783b7dde0f03f2536f41765d43a35b3741c0868b6f17  $HOME/.gemini/config/plugins/aletheia-research/rules/external_writing_guard.md
f6ead259a45622c15ae62cd7290f21af651aa2a160287535cbbe5c1c10694155  $HOME/.gemini/config/plugins/aletheia-research/hooks/deterministic_safety_pre.py
e2954af7c5f1f11acee5c48f873e4dcac767fc9b5e8f453d698f0a99b8fa2136  $HOME/.gemini/config/plugins/aletheia-research/hooks/lean_stop_guard.py
57b4075845ac48e13d72648abcecb3f0d09f1964be8fbfb8f61e4ab3bf6d1dec  $HOME/.gemini/config/plugins/aletheia-research/tests/test_aletheia_mcp.py
8b8b47792bd6ced2da39a83d47a89fad33f948a8b27f4c89764e568f8464e559  $HOME/.gemini/config/plugins/aletheia-research/tests/test_deterministic_guards.py
```
