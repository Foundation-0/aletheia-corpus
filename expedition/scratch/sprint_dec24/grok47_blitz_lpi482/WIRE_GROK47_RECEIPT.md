# WIRE_GROK47_RECEIPT — LPI-482

Timestamp: 2027-01-01T04:16:57Z
Scope: wire `grok` (Grok 4.7, CLI 1.0.122 stable, grok.com login) into
`ext_worker_run.py`, `vibe-swarm`, and the ledgers/routing docs.

## 1. ext_worker_run.py wiring

File: `~/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`

- `CLIS` now includes `"grok"` (10 CLIs total); `DEFAULT_MODELS["grok"] = "grok-4.7"`.
- New `GROK_THINKING_MAP`: off->low, low->low, medium->medium, high->high,
  xhigh/max/ultra/persistent->xhigh. Default effort when `--thinking` is
  omitted: `high`.
- `build_argv` grok branch emits:
  `grok --model <m> --effort <e> --permission-mode bypassPermissions|plan --no-memory --output-format json --cwd <cwd> --prompt-file <prompt_path>`
  (`plan` under `--read-only`). Prompt travels via `--prompt-file`, never argv.
- Safety rules untouched and re-verified:
  `grep -n -E '^[[:space:]]*assert([[:space:]]|\()'` on the script returns
  nothing (zero bare asserts; R4/0-bare-assert rule intact). Routing guard and
  H4 check run before spawn exactly as for other CLIs (dry-run shows
  `route=PASS h4=PASS`).

### Dry-run (command construction)

```
[ext_worker_run] DRY-RUN cli=grok timeout=1200s cwd=~
pool_cap=8 (mem=16.4G load=2.0 heavy=idle)
log=/tmp/grok_smoke/dry.log receipt=- route=PASS h4=PASS
--- receipt ---
grok --model grok-4.7 --effort low --permission-mode bypassPermissions --no-memory --output-format json --cwd ~ --prompt-file /tmp/grok_smoke/prompt.md
```

### Live smoke test (exact output)

Command: `ext_worker_run.py --cli grok --model grok-4.7 --thinking low
--prompt /tmp/grok_smoke/prompt.md --log /tmp/grok_smoke/smoke.log --timeout 90`
(prompt file content: `Reply with exactly: OK`)

```
[ext_worker_run] cli=grok rc=0 elapsed=3.3s log=/tmp/grok_smoke/smoke.log (1131 B)
pool_cap=8 (mem=16.4G load=2.0 heavy=idle)
homing=ORBITING p_fail=0.19 score=+0.62 (0.2ms)
--- receipt ---
  "subtype": "success",
  "is_error": false,
  "duration_ms": 1425,
  "duration_api_ms": 1425,
  "result": "OK",
  "session_id": "01a2cf73-6a7c-72e2-8ed6-cf7959df9dc5",
  "request_id": "751f2346-00eb-482a-a4b1-303256e827dd"
}
RC=0
```

Headless behavior verified live: `--output-format json` emits a single JSON
result object with `"result": "OK"`; exit code 0; 3.3 s wall clock.

## 2. Tests (3-mode parity: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`)

New unit test: `TestExtWorkerRun.test_grok_argv_and_thinking_map` in
`tests/test_context_hygiene.py` (command construction, full thinking map,
read-only plan mode, dry-run CLI path). Passes in all 3 modes.

Full ext_worker-related suites, each in all 3 modes:

| Suite | -I -B | -I -O -B | -I -B -W error |
| --- | --- | --- | --- |
| test_context_hygiene.py (71 tests, incl. new grok test) | 1 pre-existing failure | 1 pre-existing failure | 1 pre-existing failure |
| test_ext_worker_pgroup.py (7) | OK | OK | OK |
| test_atif_telemetry.py (14) | 1 pre-existing failure | 1 pre-existing failure | 1 pre-existing failure |
| test_claude_fail_on_fallback.py (6) | OK | OK | OK |
| test_dynamic_ext_cli_pool.py (12) | OK | OK | OK |
| test_savant_cadence.py (5) | OK | OK | OK |

Pre-existing failures (present independent of the grok change, verified by
code inspection; the plugin directory is not a git repo so no stash bisect):

1. `test_context_hygiene.py::test_routing_guards_cli_and_unit` expects
   `hermes tencent/hy4-flash:free` to pass routing, but `routing_guard`
   retires `hy4-flash` (LPI-346). Untouched by this change.
2. `test_atif_telemetry.py::test_all_controls_pass_and_ignore_provider_status`
   hardcodes live selector-DB counts `(7, 7)`; the live DB now reports
   `(9, 9)` (all passing). Live-DB drift, untouched by this change.

Plugin validation: `agy plugin validate --strict
[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research` -> "Validation passed"
(re-run after the doc edits; still passing).

## 3. vibe-swarm wiring

Repo: `~/Projects/expedition/scratch/sprint_dec24/vibe_swarm_hybrid_runtime`
Branch: `feat/grok-4.7-backend` (created from `feat/external-peer-and-codex-backend`)
Commit: `79abd612ddc107cc20fc7d48307c0393535889ab` (NOT pushed; working tree clean)
Diff summary: 8 files changed, 200 insertions(+), 8 deletions(-)

- `vibe_swarm/board.py`: `GROK_MODELS = ("grok-4.7", "grok-4.7-build-fast",
  "grok-4.6", "grok-4.5")`, `GROK_LEVELS = ("low", "medium", "high", "xhigh")`,
  and a `backend == "grok"` branch in `model_settings` (default thinking
  `high`, honors `VIBE_SWARM_BANNED_MODELS`, fail-closed on unknown
  models/levels/backends).
- `vibe_swarm/vibe.py`: `build_grok_command()` (pure argv: `--model`,
  `--effort`, `--permission-mode bypassPermissions|plan`, `--no-memory`,
  `--output-format json`, `--cwd`, `--prompt-file`); `codex_prompt` refactored
  into shared `standalone_prompt(swarm, m, messages, cli)` with `codex_prompt`
  and new `grok_prompt` wrappers.
- `vibe_swarm/supervisor.py`: `launch()` gains an `elif m["backend"] == "grok"`
  branch (prompt written to `grok_prompt.txt`, passed via `--prompt-file`;
  `VIBE_SWARM_GROK_READ_ONLY=1` selects `--permission-mode plan`; board access
  via the `vibe-swarm` CLI, same env as codex workers).
- `vibe_swarm/cli.py` + `vibe_swarm/mcp_server.py`: `--backend` choices and
  MCP enum now `("vibe", "codex", "grok")`.
- `tests/verify_vibe_swarm.py`: new `grok_backend_and_cmd` case (20 named
  checks total, was 19).
- `tests/mutate_vibe_swarm.py`: +8 grok mutations (88 total, was 80).
- `README.md`: new "Optional grok backend" section; apros gate
  (`verify_apros_gate.py`) PASS, 0 failures / 0 warnings; zero host paths or
  internal IDs in the added prose.

Test results:

- `python3 -I -B tests/verify_vibe_swarm.py` -> `PASS 20 named checks`
  (19 before this change; the grok case is included and passing).
- `python3 -I -B tests/mutate_vibe_swarm.py` -> `PASS 88/88 mutations killed
  (100%), 0 survivors`.
- `python3 -I -B tests/run_r4.py` -> `PASS 3 modes x 2 suites, identical
  stdout per suite, empty stderr` (full 3-mode parity, both suites).

Push and live apros audit left to the coordinator, per instructions. Exact
commit SHA to push: `79abd612ddc107cc20fc7d48307c0393535889ab` on branch
`feat/grok-4.7-backend` (remote: `https://github.com/ahrazzle/vibe-swarm.git`).

## 4. Ledgers and routing docs

- `cartography/PI_IDEAS_LEDGER.md`: LPI-482 appended (ALIVE).
- `cartography/PI_INBOX.jsonl`: LPI-482 record appended (valid JSONL).
- `references/SHIPPING_AND_OPS_CHECKLIST.md`: "All 9 CLIs" -> "All 10 CLIs"
  plus a Grok routing bullet (models, effort map, RW/RO flags, context-toggle
  finding).
- `rules/AGENTS.md`: "All 9 external CLIs" -> "All 10 external CLIs
  (`grok-4.7` physics/eng/math)"; file is 6,849 B, far under the 24KB headroom
  cap.

Deviation from the task text, flagged honestly: the task asked to log "4 live
strikes launched". This session launched no swarm strikes; only the single
headless smoke run above was executed. Both ledger entries record the verified
fact (1 smoke run, RC=0) instead of the unverified claim.

## 5. 500k context toggle in grok 1.0.122 — VERIFIED ANSWER: NO

No documented CLI flag or config setting toggles the 256k vs 500k context
window. Evidence (documented surfaces only; no undocumented network probing):

- `grok --help` and `grok help`: no context-window flag exists. Relevant
  flags are `--model`, `--reasoning-effort`/`--effort`, `--permission-mode`,
  `--no-memory`, `--output-format`, `--prompt-file`, `--cwd`, `--max-turns`.
- `grok inspect`: shows version, CWD, trust, permissions, login policy,
  skills; no context setting.
- `~/.grok/config.toml`: only `[marketplace]` and `[cli] installer` keys; no
  context setting.
- `~/.grok/models_cache.json` lists `"context_window": 256000` and
  `"context_windows": [256000, 500000]` per model, but this is a server-fed
  cache, not a user-selectable setting; no documented selector exists in
  1.0.122. The active window appears to be chosen server-side per request.
- `~/.grok/settings_cache.json` (server-fed settings payload) contains no
  context-window key.

Do not invent a `--context-window` flag; none exists in the documented CLI.
