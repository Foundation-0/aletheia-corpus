# ASTRA-73: Build & Live-Verify `vibe-swarm` — Native Multi-Agent Swarm Mode for OSS `mistralai/mistral-vibe` with Direct Antigravity `@coordinator` Bridge

**Track:** `LPI-435` / `EXP-LPI435-VIBE-SWARM`
**Target Repo Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/mistral-vibe-swarm`
**Installed CLI Entrypoint:** `[REDACTED_SECRET:unix_home_path]/.local/bin/vibe-swarm` (executable wrapper invoking `mistral-vibe-swarm`)
**Runtime Environment:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), Python stdlib (`python3 -I -B`, zero external pip dependencies required for core engine), targeting locally installed `vibe 3.2.7` (`[REDACTED_SECRET:unix_home_path]/.local/bin/vibe`).

---

## 1. Mission & Product Vision

Build a production-grade, Antigravity-native-equivalent **Swarm Mode** for OSS `mistralai/mistral-vibe` so we can spawn and coordinate persistent, collaboratively communicating swarms of **`mistral-5-0-flash`** and **`mistral-5-0-nano`** agents (choosing model + thinking level `low|high|max` per role) on large self-contained research and engineering workstreams — with:
1. **Direct Antigravity `@coordinator` Participation:** The external coordinator (Antigravity) can directly post on the Vibe Swarm board (`vibe-swarm post --as coordinator ...`), read messages/roster (`vibe-swarm read`), spawn/switch/kill workers (`vibe-swarm add|model|kill`), AND receive **zero-CPU reactive wakeups** (`vibe-swarm watch --for coordinator --since <seq>`) whenever any Vibe worker `@coordinator`-mentions or finishes a milestone.
2. **Optional Autonomous `mistral-5-0-flash` Sub-Coordinator (`--can-manage`):** A designated `mistral-5-0-flash` lead worker can autonomously spawn, coordinate, ping-pong, and terminate helper `mistral-5-0-flash` / `mistral-5-0-nano` workers on a large self-contained workstream, waking `@coordinator` only at milestones or blockers.
3. **True Zero-Token-Cost `swarm_wait` + Full Conversation Continuity (`--session-id` / `--resume`):** When a Vibe worker calls `swarm_wait(since, mentions_only=True)`, its turn ends cleanly (consuming `0` tokens and `0` processes while sleeping). The lightweight Python supervisor watches the atomic SQLite WAL board and wakes ONLY matching workers via `vibe --resume <session_uuid>` with ONLY the unread messages `seq > parked_since_seq`.
4. **Zero Interference with Stock `vibe`:** Inspect the locally installed `vibe 3.2.7` package at `[REDACTED_SECRET:unix_home_path]/.local/share/uv/tools/mistral-vibe/lib/python3.14/site-packages/vibe/` FIRST to determine the exact cleanest way to pass our `vibe-swarm` stdio MCP server strictly to swarm workers (e.g., per-workdir `.vibe/config.toml` or `VIBE_HOME` or clean `vibe mcp` registration that is a fast no-op when `VIBE_SWARM_DB` is unset). **NEVER break stock single-agent `vibe` invocations (`ext_worker_run.py` RO or RW runs)!**

---

## 2. Exact Architecture & Components Required

Create a clean, modular Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/mistral-vibe-swarm`:

### A. `vibe_swarm/board.py` — Atomic SQLite WAL Swarm Board
- Database at `<swarm_dir>/board.sqlite` (default root `~/.cache/vibe-swarms/<swarm_id>/`, configurable via `VIBE_SWARM_HOME` or `--state-dir`).
- WAL mode (`PRAGMA journal_mode=WAL; PRAGMA busy_timeout=15000; PRAGMA foreign_keys=ON;`).
- Tables:
  - `swarm_meta(id TEXT PRIMARY KEY, title TEXT, root_workdir TEXT, max_concurrent INTEGER, created_utc TEXT, updated_utc TEXT)`
  - `members(name TEXT PRIMARY KEY, parent_name TEXT, model TEXT, thinking TEXT, role TEXT, state TEXT, workspace_mode TEXT, workspace_path TEXT, worktree_branch TEXT, session_id TEXT, has_started INTEGER, can_manage INTEGER, parked_since_seq INTEGER, mentions_only INTEGER, pid INTEGER, turns_run INTEGER, restart_count INTEGER, max_turns INTEGER, time_limit INTEGER, last_error TEXT, created_utc TEXT, updated_utc TEXT)`
    - States: `pending` (newly added, not yet run), `working` (turn active), `waiting` (parked at `parked_since_seq`), `stopped` (supervisor stopped / restartable on mention), `killed` (permanently dead).
    - Strict roster name validation: lowercase `^[a-z0-9][a-z0-9_-]{0,23}$`, forbidding `all`, `coordinator`, and `coordinator-*`.
    - Valid models include `mistral-5-0-flash`, `mistral-5-0-nano`, `mistral-large-4-0`, `zai-glm-5-3-flash`, `deepseek-v4-1-flash-1017` (and aliases; strictly reject any banned/unknown unsafe model if configured, defaulting to `mistral-5-0-flash`).
    - Valid thinking levels for Mistral 5 models: `low`, `high`, `max` (normalize `medium` -> `low` or raise clear validation error matching `vibe`'s `model_catalog_cache.json`!).
  - `messages(seq INTEGER PRIMARY KEY AUTOINCREMENT, ts_utc TEXT, sender TEXT, text TEXT, mentions_json TEXT)`
    - Auto-extract `@([a-z0-9][a-z0-9_-]{0,23}|coordinator|all)` mentions (case-insensitive normalized to lowercase, ignoring email addresses like `foo@bar.com`).
    - Every `add_member` atomically inserts the member row(s) AND posts the public assignment brief on the board mentioning `@<name>` (exactly like Antigravity's `swarm add`), supporting single worker, homogeneous `n` copies (`<name>-1..n`), and sharded `tasks` list (`<name>-1..k`).
- Clean `workspace` isolation:
  - `inherit`: uses `root_workdir` (or parent's workspace).
  - `share`: if `root_workdir` is a git repo, creates a dedicated `git worktree` at `<swarm_dir>/workspaces/<name>` on branch `vibe-swarm/<swarm_id>/<name>` (falling back to clean copy if non-git).
  - `branch`: creates an isolated `git clone --local` (or full copy) at `<swarm_dir>/workspaces/<name>`.
  - `kill`: terminates live process group (`SIGTERM` -> `SIGKILL` after grace period), marks `state='killed'`, and deletes `share`/`branch` worktree/clone cleanly (NEVER deleting `inherit` `root_workdir`!).

### B. `vibe_swarm/mcp_server.py` — Pure Stdlib MCP JSON-RPC 2.0 `stdio` Server
- Implements MCP `initialize`, `notifications/initialized`, `tools/list`, `tools/call` cleanly over stdin/stdout (check `vibe 3.2.7`'s MCP client framing — newline-delimited JSON-RPC vs `Content-Length` headers! Verify directly against `vibe 3.2.7` source and a live `vibe` test!).
- Reads `VIBE_SWARM_DB`, `VIBE_SWARM_AGENT`, `VIBE_SWARM_CAN_MANAGE` from env.
- Exposes 4 tools matching Antigravity's swarm primitives:
  1. `swarm_post_message(text: str)` -> posts tagged as `VIBE_SWARM_AGENT`, returns `{seq, sender, mentions, head_seq}`.
  2. `swarm_read_board(since: int | None = None, limit: int = 20, seqs: list[int] | None = None, status: bool = False)` -> returns messages oldest-first after `since`, or exact `seqs`, or full roster status.
  3. `swarm_wait(since: int, mentions_only: bool = True)` -> atomically sets `state='waiting'`, `parked_since_seq=since`, `mentions_only=mentions_only`, writes turn-park sentinel file `<turn_dir>/PARKED.json`, and returns a crisp directive instructing the model to end its turn immediately with zero further tool calls.
  4. `swarm_manage(action: str, name: str | None = None, model: str | None = None, thinking: str | None = None, brief: str | None = None, workspace: str = "inherit", n: int | None = None, tasks: list[str] | None = None)` -> allows `status` for all workers; allows `add`, `model`, `kill` (of own spawned helpers only for non-coordinator managers) ONLY when `VIBE_SWARM_CAN_MANAGE=1` (cleanly rejecting unauthorized `add`/`kill`).

### C. `vibe_swarm/supervisor.py` — Zero-Token Reactive Erlang/OTP Supervisor
- Single-instance daemon per swarm (`supervisor.lock` + `supervisor.pid`), clean `SIGTERM`/`SIGINT` teardown killing all active worker process groups (`os.killpg`).
- **K-06 Host Admission Control:** Before launching a worker turn, checks `MemAvailable >= min_mem_gib` (default `8.0 GiB`, overridable for tests), `load1 <= max_load1` (default `12.0`), and `active_workers < max_concurrent` (default `4`). If host is temporarily busy, holds the turn in queue without failing and retries cleanly.
- **Wake Selection:**
  - `pending` workers launch turn 1 with `vibe --session-id <uuid> --model <model> --thinking <thinking> --workdir <ws> --system-prompt-file <sys_prompt> --prompt-file <wake_prompt> --auto-approve --trust --output json --output-dir <turn_dir> --max-turns <N> --time-limit <T>` (plus `--add-dir` if needed).
  - `waiting` / `stopped` workers wake when there exists any message with `seq > parked_since_seq` from `sender != name` that matches (`mentions_only=False` OR `name` in mentions OR `"all"` in mentions). They launch via **`vibe --resume <uuid>`** (or fallback to fresh session with board replay if `--resume` is rejected by Vibe — verify `--resume <uuid> -p` / `--prompt-file` works LIVE with `vibe 3.2.7` first!!).
  - **System Prompt for Workers:** Concise, static prefix teaching the exact 4 MCP tools (`swarm_post_message`, `swarm_read_board`, `swarm_wait`, `swarm_manage`), roster identity (`You are "<name>"`), concise board etiquette (`<= 12 lines`, write artifacts to files + cite paths/SHA-256), and mandatory `swarm_post_message` + `swarm_wait(since=<last_seq>)` at end of every turn.
  - **Anti-Stall & Auto-Park Safety:** When a worker subprocess exits:
    - If it already called `swarm_wait`, keep its `parked_since_seq` and `mentions_only` (and `state='waiting'`).
    - If it exited `rc=0` without calling `swarm_wait`, auto-park at the board `head_seq` at turn start (or current `head_seq` if it posted during the turn) so it NEVER drops unread messages and NEVER loops infinitely!
    - If it exited non-zero (`rc != 0`, e.g., transient `429` or timeout `rc=3`), record `last_error`, increment `restart_count`, retry with bounded exponential backoff up to `max_restarts=3`, then mark `state='stopped'` and post a concise `@coordinator` alert on the board!
  - **Structured Event Stream:** Appends lightweight JSONL events (`turn_start`, `turn_end`, `msg_posted`, `worker_error`, `tokens`) to `<swarm_dir>/events.jsonl` for auditing and cost/token accounting.

### D. `vibe_swarm/cli.py` + `[REDACTED_SECRET:unix_home_path]/.local/bin/vibe-swarm` + OSS `mistral-vibe` Integration
- Subcommands:
  - `vibe-swarm init --swarm <id> --title <title> --workdir <dir> [--max-concurrent 4]`
  - `vibe-swarm start --swarm <id> [--foreground]` / `vibe-swarm stop --swarm <id>`
  - `vibe-swarm add --swarm <id> --name <name> --model mistral-5-0-flash|mistral-5-0-nano [--thinking low|high|max] [--workspace inherit|share|branch] [--can-manage] [--max-turns 40] [--time-limit 600] (--brief <text> | --brief-file <path>) [--n K] [--tasks t1 t2 ...]`
  - `vibe-swarm post --swarm <id> [--as coordinator] (--text <text> | --file <path>)`
  - `vibe-swarm read --swarm <id> [--since N] [--limit 20] [--seqs 1,2] [--status] [--json]`
  - `vibe-swarm model --swarm <id> --name <worker|all> --model <model> [--thinking <level>]`
  - `vibe-swarm kill --swarm <id> --name <worker|all>`
  - `vibe-swarm watch --swarm <id> --for <name> --since <N> [--mentions-only | --all] [--timeout 3600] [--json]` (blocks with minimal poll / SQLite `data_version` check at ~0% CPU until a matching message arrives or timeout, prints new messages cleanly, exits `0` on message / `124` on timeout!)
  - `vibe-swarm export --swarm <id> [--out <path>]` (prints/writes full board transcript + per-worker turn & token summary from `export.json`)
  - `vibe-swarm doctor` (verifies `vibe` binary, MCP wiring, model catalog, host guard, and zero interference with stock `vibe`).
- **Upstream OSS `mistralai/mistral-vibe` Hook (`upstream_patch/README.md` + `vibe_swarm_plugin.py`):** Document cleanly how `vibe_swarm` plugs into `mistralai/mistral-vibe` (both immediately via `vibe 3.2.7` MCP/CLI without recompiling Rust AND as a clean `vibe swarm` subcommand patch for an upstream/fork PR).

---

## 3. Mandatory Verification & Live Multi-Agent Smoke Test

1. **Deterministic Unit & Concurrency Suite (`tests/verify_vibe_swarm.py`):**
   - Pure stdlib, ZERO bare `assert`s (explicit fail-closed checks + named check registry), testing:
     - Concurrent SQLite WAL board writes & monotonic `seq` ordering across multiple processes.
     - `@mention` parsing (including `@all`, `@coordinator`, rejecting emails `a@b.com`, strict roster regex).
     - `swarm_wait` + wake matching (`mentions_only=True` vs `False`, self-message exclusion, `since` boundary).
     - MCP JSON-RPC `stdio` end-to-end handshake (`initialize`, `tools/list`, `tools/call` for all 4 tools, `VIBE_SWARM_CAN_MANAGE=0` fail-closed rejection).
     - `workspace="share"` (`git worktree`) & `workspace="branch"` creation and clean deletion on `kill`, verifying `inherit` `root_workdir` is NEVER deleted!
     - Supervisor mock-worker end-to-end test: coordinator posts -> lead wakes -> lead spawns worker -> worker posts -> lead resumes with ONLY unread messages -> `vibe-swarm watch --for coordinator` wakes immediately -> `stop` leaves `0` orphan processes!
     - K-06 Host Admission Guard test (holding when `mem < min_mem` or `load1 > max_load1`).
2. **Mutation Suite (`tests/mutate_vibe_swarm.py`):**
   - `>= 40` meaningful source mutations targeting board atomicity, mention parsing, permission checks, wake logic, worktree teardown safety, MCP protocol framing, and host guard -> **`100%` kill rate (`0` survivors)**.
3. **`3x R4` Parity (`tests/run_r4.py`):**
   - Run `verify_vibe_swarm.py` and `mutate_vibe_swarm.py` under `-I -B`, `-I -O -B`, `-I -B -W error` -> byte-identical stdout, `0` stderr, write `R4_PARITY.json`.
4. **REAL LIVE MISTRAL VIBE MULTI-AGENT SWARM SMOKE TEST (CRITICAL!):**
   - Run a real live swarm using actual `vibe 3.2.7` with **`mistral-5-0-flash`** (lead, `--can-manage`, `--thinking low`) and **`mistral-5-0-nano`** (2 specialists `worker-a` and `worker-b`, `--thinking low`) on a concrete verifiable collaborative micro-problem (e.g., computing & cross-verifying exact mathematical identities / small Python test in a temporary scratch workdir, where:
     1. `@coordinator` posts the task,
     2. `@lead` (`mistral-5-0-flash`) wakes, delegates two distinct halves to `@worker-a` and `@worker-b` (`mistral-5-0-nano`) — dynamically spawning at least one via `swarm_manage(action="add")` OR messaging both! — and calls `swarm_wait`,
     3. `@worker-a` and `@worker-b` wake, execute their halves, post exact results tagging `@lead`, and call `swarm_wait`,
     4. `@lead` **resumes its existing session (`--resume <uuid>`, turn 2!)**, verifies both results, posts `[done] @coordinator ...`, and parks on `swarm_wait`,
     5. `vibe-swarm watch --for coordinator` wakes reactively with `@lead`'s `[done]` post,
     6. `vibe-swarm stop` + `vibe-swarm kill --name all` cleanly tears down everything with `0` orphan `vibe` processes, AND stock `vibe -p "reply OK" --model mistral-5-0-nano --thinking low --enabled-tools read_file --max-turns 3 --time-limit 60` still works cleanly afterward!).
   - Record exact transcript, turn counts, session resume proof (`turns_run >= 2` on same `session_id`!), token usage from `export.json`, and `0` orphan processes in `LIVE_SMOKE_RECEIPT.json`!
5. **Sealing & Deliverable:**
   - Generate `SHA256SUMS.txt` covering all repo code, tests, receipts, and report (`sha256sum -c SHA256SUMS.txt` `RC=0`).
   - Initialize clean git commits in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/mistral-vibe-swarm` (do NOT push to GitHub yet — coordinator will review and ship cleanly with `apros`!).
   - Write crisp final report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/mistral-vibe-swarm/ASTRA73_VIBE_SWARM_REPORT.md` (your `--expect` deliverable) including exact CLI usage quickstart for `@coordinator`!
