You are building **`grok-swarm`** (`LPI-487`): a native multi-agent swarm mode & shared SQLite message board for SpaceXAI's open-source **`xai-org/grok-build`** CLI, matching and interoperating with our Mistral **`ahrazzle/vibe-swarm`** repo!

Local workspaces:
- Upstream OSS `xai-org/grok-build` clone: `[REDACTED_SECRET:unix_home_path]/Projects/grok-swarm` (Rust workspace with `crates/codegen/*`, `crates/build/*`, `Cargo.toml`)
- Reference `ahrazzle/vibe-swarm` implementation: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_swarm_lpi487/vibe-swarm-ref` (`vibe_swarm/`, `bin/`, `upstream_patch/`, `tests/`)
- Working scratch/design directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_swarm_lpi487`
- Installed local `grok` binary: `grok 1.0.122` at `[REDACTED_SECRET:unix_home_path]/.local/share/mise/command-wrappers/bin/grok` (run `grok --help` to inspect exact CLI flags, headless/exec mode, `--thinking`, `--model`, `--mcp-config`, `--continue`/`--resume`, JSON output, etc.!)

Your goal — design, build, test, and verify a production-grade **`grok-swarm`** repository ready for `ahrazzle/grok-swarm` (and upstream contribution to `xai-org/grok-build`!):

1. **Inspect `xai-org/grok-build` & `grok` CLI FIRST:**
   - Examine `[REDACTED_SECRET:unix_home_path]/Projects/grok-swarm/Cargo.toml` and `crates/codegen/` (especially CLI arg parsing, `xai-agent-lifecycle`, `xai-acp-lib`, MCP tool registration, subagent runner, session persistence).
   - Check `grok --help` (and any subcommands like `grok exec` / `grok -p` / `--output-format json` / `--mcp` / `--agent` / `--agents`) AND examine `vibe-swarm-ref/vibe_swarm/` (especially `board.py`, `cli.py`, `mcp_server.py`, `supervisor.py`, `vibe.py`, `watch.py`, and how `vibe-swarm#4` added `--backend grok`!).
   - Also check whether `[REDACTED_SECRET:unix_home_path]/Projects/grok-swarm` compiles cleanly with local `cargo` (quick `cargo metadata --no-deps` check first; do NOT burn 15 minutes compiling all of `grok-build` from scratch unless it's fast and clean — check workspace size first!).

2. **Deliver a Clean, Dual-Layer Architecture inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_swarm_lpi487/grok_swarm_repo/`:**
   - **Layer A — Working Zero-Dep `grok-swarm` Swarm Engine & CLI (`grok_swarm/`, `bin/grok-swarm`, `bin/grok-build-swarm`):**
     - Mirrors `ahrazzle/vibe-swarm` 1:1 in ergonomics & SQLite board schema (WAL mode, sequence numbers, `@mention` routing, `waiting`/`working`/`stopped`/`killed` roster states, coordinator interface + Antigravity bridge!) so a coordinator (Antigravity OR a `grok-4.7` coordinator) can drive a multi-agent Grok swarm seamlessly AND interoperate with `vibe-swarm` boards!
     - **Grok-native superpowers:**
       - First-class `--model` (`grok-4.7`, `grok-4.7-build-fast`), `--thinking` (`off`/`low`/`medium`/`high`/`xhigh`, **defaulting to `medium` for live multi-turn swarms** based on our empirical sweet-spot discovery, and `low` on `grok-4.7-build-fast` for fast synthesis!), `--context` (`250k`/`500k` if supported by CLI flag, gracefully degraded if not),
       - Native **MCP swarm board server** (`grok_swarm/mcp_server.py`) wired directly into `grok` (or clean tool-free JSON turn loop + `--continue` session resume if `grok` headless MCP has caveats — verify empirically with a real 5-second `grok` smoke call!),
       - Optional heterogeneous cross-family bridge (`--backend grok` default, plus optional `codex` / `vibe` peer seats on the SAME `grok-swarm` board!),
       - Per-worker workspace isolation (`inherit`, `share` via `git worktree`, `branch` via isolated clone) + clean teardown on `kill` + `K-06` RAM/slot guard!
   - **Layer B — Exact Native Rust `upstream_patch/` against `xai-org/grok-build`:**
     - Inspect the exact CLI entry point & MCP/tool registry in `[REDACTED_SECRET:unix_home_path]/Projects/grok-swarm/crates/` and write a clean, well-documented **`upstream_patch/`** (Rust module `swarm.rs` + exact patch diff + integration guide against `xai-org/grok-build` `SOURCE_REV`) showing how `grok swarm <init|add|post|read|watch|run|status|kill>` integrates natively into the `xai-org/grok-build` Rust binary! If a targeted unit-tested crate (`crates/codegen/xai-swarm` or standalone `rust/` test harness) compiles cleanly with `cargo test` in `<30s`, compile & verify it with `cargo test`!

3. **Full Verification Suite (R4 Deterministic + Mutation + Live Smoke):**
   - `tests/fake_grok.py` + `tests/verify_grok_swarm.py` (R4 3-mode `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s, byte-identical stdout SHA-256!)
   - `tests/mutate_grok_swarm.py` (fault-injection tests verifying board locking, `@mention` wakeups, kill safety, crash recovery, and fallback handling)
   - `tests/live_smoke.py` — **ACTUALLY RUN A REAL 2-AGENT LIVE `grok-4.7-build-fast --thinking low` SWARM SMOKE TEST** proving two real Grok workers exchange live `@mention` messages on the SQLite board and converge cleanly (`rc=0`)!

4. **Write a crisp engineering report & build receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_swarm_lpi487/GROK_SWARM_BUILD_REPORT.md`** summarizing:
   - Exact `xai-org/grok-build` crate findings (`SOURCE_REV`, CLI & MCP hooks),
   - Architecture of `grok_swarm_repo/` + `upstream_patch/` (and `cargo test` result if built),
   - R4 3-mode SHA-256, mutation test result, and **live 2-agent Grok swarm smoke transcript**!

Keep all code strictly clean (no secrets, no `/home/<user>` hardcoded paths inside `grok_swarm_repo/`, zero internal IDs). Go build something extraordinary!
