# External Harness Delegation Reference Manual

Compact delegation reference extracted directly from each installed harness's live documentation (`--help`, config schema, and user guides).

## Shared Delegation Defaults
1. **Prompt content:** Never mention the target model, vendor, tier, or CLI harness inside prompts; state only role, target paths, invariants, read-only constraint, and expected verdict/output format. Record provenance externally.
2. **Environment & quoting:** Always set `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `OPENBLAS_NUM_THREADS=1`; pass multi-line/code prompts via single-quoted heredoc (`PROMPT=$(cat <<'EOF' ... EOF)`) or `--prompt-file` / `--query-file`; wrap every call in `timeout <secs>`.
3. **Read-only hygiene:** Enforce read-only with native tool/permission flags (not prompts alone), verify `git status --porcelain` stays empty, write raw stdout/stderr outside target repos (clean once persisted), and run upstream `git merge-tree --write-tree` checks against fresh `/dev/shm` clones.
4. **Data-retention policy (0 ZDR / pre-CLI scrubbing theater):** The PI intentionally enables data retention everywhere. Feed real research, code, studies, cartography, and audit files directly to external CLI peers (free, contributor, or paid) with **ZERO ZDR-only bans and ZERO pre-CLI text scrubbing/rewriting**. Exclude ONLY live credential files (`chabi/*`, `.env`, SSH keys) and Meta `HOLD_PRIVATE_TOS` `0600` raw outputs by directory/file path skip.

---

## Quick Matrix

| Harness (`--version`) | Workdir Flag | Headless Mode | Strict Read-Only / No-Edit Flags | Limits / Formats / Session Resume |
|---|---|---|---|---|
| **Claude Code** (`2.1.332`) | `cd <dir> &&` *(+ `--add-dir`)* | `-p` / `--print` + `--strict-mcp-config` | `--tools "Read,Grep,Glob"` *(pure read)* or `--tools "Read,Grep,Glob,Bash" --allowedTools "Read,Grep,Glob,Bash" --disallowedTools "Edit,Write,NotebookEdit" --permission-mode dontAsk --permission-prompts none` | `--effort`, `--max-budget-usd`, `--output-format text\|json\|stream-json`, `-- "$PROMPT" < /dev/null`; `-r <id>` / `-c` / `--no-session-persistence` |
| **Grok CLI** (`1.0.92`) | `--cwd <dir>` | `-p` / `--single` or `--prompt-file <path>` | `--no-subagents --no-memory --tools "read_file,grep,list_dir"` *(pure read)* or `--always-approve --disallowed-tools "search_replace,write"` *(+ `--sandbox read-only` or `--deny 'Bash(...)'`)* | `--max-turns`, `--reasoning-effort`, `--output-format plain\|json\|streaming-json\|streaming-messages-json`; exits `0/1/130/143`; `-r <id\|title>` / `-c` / `grok sessions list` |
| **Mistral Vibe** (`3.1.4`) | `--workdir <dir>` *(+ `--add-dir`)* | `-p` / `--prompt` or `--prompt-file <path>` | `--trust --disabled-tools bash --disabled-tools write_file --disabled-tools edit` *(pure read)* or `--trust --auto-approve --enabled-tools bash --enabled-tools read_file --enabled-tools grep` | `--model`, `--thinking` *(new runs only!)*, `--max-turns`, `--time-limit` *(exit 3)*, `--output text\|json\|streaming`, `--output-dir <dir>`; `--resume <sid>` *(no `--model`)* |
| **OpenCode** (`v2.4.2`) | `cd <dir> &&` | `opencode run --auto` | `--auto --archived --standalone` + read-only prompt *(no write-exclude CLI flag on `run`)* | `-m <provider/model[#var]>`, `-f <file>`, `--format default\|json`, `--title`, `--thinking`; `-s <id>` / `-c` / `opencode session list` |
| **CommandCode** (`1.93.4`) | `cd <dir> &&` *(+ `--add-dir`)* | `-p` / `--print` | `-t --permission-mode plan --no-session --skip-onboarding` *(by default `-p` withholds mutating tools)* | `-m <id>`, `--effort`, `--max-turns` *(default 100, exit `8`)*, `--tools-enable` / `--tools-all`, `--output-format text\|json`; `-r <id>` / `--session <path\|id>` |
| **Hermes Agent** (`v0.23.4`) | `--in <dir>` | `hermes -z "<prompt>"` or `hermes chat --oneshot -Q` | `-t file --ignore-rules` *(static; add `--yolo` if reading restricted/non-workspace dirs)* or `-t file,terminal --yolo --ignore-rules` | `-q` / `--query-file <path\|->`, `--format text\|stream-json`, `--max-turns` & `--run-budget` *(`chat --oneshot` only)*, `-m`, `--provider`, `--reasoning`, `--usage-file` *(`-z`)*; exits `0/1/2/3/130`; `-r <id\|title\|latest>` |
| **Qwen Code** (`0.28.6`) | `cd <dir> &&` *(+ `--add-dir`)* | Positional `"$PROMPT"` *(`-p` deprecated)* | `--approval-mode yolo --exclude-tools edit write_file enter_worktree exit_worktree agent save_memory manage_memory` *(note `--approval-mode plan` refuses non-interactive reads)* | `--max-session-turns` *(exit `53`)*, `--max-wall-time` *(exit `55`)*, `--max-tool-calls` *(exit `55`)*, `-o text\|json\|stream-json` *(`text` buffers until exit; use `stream-json --include-partial-messages` if tailing)*, `--advisor off`; `-r <id>` / `-c` |
| **Muse** (`muse exec`) | `--workspace <dir>` | `muse exec --prompt-file <path>` *(or positional prompt)* | `--yolo --disable-write --disable-shell --disable-web-tools --no-foreign-personal-context` *(pure read)*; drop `--disable-write --disable-shell` + add `--trust-workspace` for builds | `--reasoning-effort`, `--max-model-steps`, `--max-tool-output-bytes`, `--json`, `-w create\|existing`, `--output-schema <file>`, `-s` / `--session-id`, `--no-session-log`, `--provider echo\|meta`, `--model` |

---

## 1. Claude Code (`claude 2.1.332`) — `claude --help`, CLI Reference
- **Canonical static audit:**
  `cd <dir> && timeout 360 claude -p --strict-mcp-config --tools "Read,Grep,Glob" --permission-mode dontAsk --permission-prompts none --effort high --output-format text -- "$PROMPT" < /dev/null`
- **Canonical read + shell verification (no file edits):**
  `cd <dir> && timeout 420 claude -p --strict-mcp-config --add-dir /tmp --tools "Read,Grep,Glob,Bash" --allowedTools "Read,Grep,Glob,Bash" --disallowedTools "Edit,Write,NotebookEdit" --permission-mode dontAsk --permission-prompts none --effort high --output-format text -- "$PROMPT" < /dev/null`
- **From docs:**
  - `--strict-mcp-config` prevents auto-loading default/workspace MCP servers; `--restricted` strips command/WebFetch tools and ignores user/project settings.
  - `--permission-prompts none` auto-denies any action that would prompt interactively in `-p` mode; place `--` after variadic `--disallowedTools` / `--allowedTools` before `$PROMPT`.
  - `--bare` skips hooks/LSP/plugins/memory/`CLAUDE.md` discovery and restricts auth to `ANTHROPIC_API_KEY` or `--settings` `apiKeyHelper` (disables OAuth/keychain).
  - Sessions are cwd-scoped (`~/.claude/projects/<encoded-cwd>/<uuid>.jsonl`); `-r <id>` / `-c` resume, `--no-session-persistence` skips disk writes.

## 2. Grok CLI (`grok 1.0.92`) — `grok --help`, `~/.grok/docs/user-guide/`
- **Canonical headless audit:**
  `timeout 300 grok -m grok-4.7-build-fast --reasoning-effort low --no-subagents --no-memory --max-turns 14 --always-approve --disallowed-tools search_replace,write --cwd <dir> -p "$PROMPT" < /dev/null`
- **From docs (`14-headless-mode.md`, `17-sessions.md`, `18-sandbox.md`, `19-plan-mode.md`, `22-permissions-and-safety.md`):**
  - Models (`grok models`): `grok-4.7` (default), `grok-4.7-build-fast`, `grok-4.6`, `grok-4.5`; `--reasoning-effort` accepts `none|minimal|low|medium|high|xhigh|max` (model-dependent).
  - Tool filtering: internal tool IDs are `run_terminal_cmd` (`run_terminal_command`), `read_file`, `grep`, `list_dir`, `write`, `search_replace`, `task` (`Agent` in `--disallowed-tools` blocks all subagents), `web_search`, `web_fetch` (daemon aliases: `Shell`, `StrReplace`, `Delete`, `Read`, `Grep`, `Glob`). Static read-only: `--tools "read_file,grep,list_dir"`.
  - Permissions & sandbox: `--always-approve` (`--yolo`) runs non-denied tools without prompting; combine with `--disallowed-tools`, `--deny 'Bash(...)'` / `--allow 'Bash(...)'`, or `--sandbox read-only` (OS Landlock write restriction + Linux seccomp child-network block). Headless `--permission-mode plan` refuses non-plan-file edits. `--add-dir` is refused if the active mode is cwd-only or combined with `-r`/`-c`.
  - Retries, exits, sessions: model idle deadline is `300s` (`GROK_HEADLESS_RETRY_DEADLINE_SECS`); exits `0` ok, `1` error/retry/hook-stop, `130` SIGINT, `143` SIGTERM. `-s <uuid>` creates new only; resume with `-r <id|title>` or `-c` (`grok sessions list`, `grok export <id>`, `grok usage <id>`).

## 3. Mistral Vibe (`vibe 3.1.4`) — `vibe --help`, `vibe config schema`
- **Canonical static audit:**
  `timeout 240 ~/.local/bin/vibe --model deepseek-v4-1-flash-1017 --workdir <dir> --trust --disabled-tools bash --disabled-tools write_file --disabled-tools edit --max-turns 12 --time-limit 210 -p "$PROMPT"`
- **Canonical read + bash verification:**
  `timeout 360 ~/.local/bin/vibe --model mistral-large-4-0 --workdir <dir> --trust --auto-approve --enabled-tools bash --enabled-tools read_file --enabled-tools grep --max-turns 22 --time-limit 330 -p "$PROMPT"`
- **From docs & schema:**
  - Schema built-in tool keys: `read_file`, `grep`, `edit`, `write_file`, `bash`, `git_bash`, `powershell`, `task`, `todo`, `skill`, `web_fetch`, `web_search`, `ask_user_question` (`--enabled-tools` / `--disabled-tools` accept exact names, globs, or `re:` regexes; `--disabled-tools` runs after `--enabled-tools`).
  - `--trust` only trusts directory config/scripts; `--auto-approve` (`--yolo`, or `--approval-policy auto-approve`) is required for headless tool execution.
  - `--model <alias>` (`-m` is invalid) and `--thinking <level>` work **only on new sessions** — omit both when passing `--resume <sid>`.
  - `--time-limit <sec>` writes `--output-dir <dir>` (`export.json` + `session/`) and exits `3`; use `--resume <sid> --trust --disabled-tools bash --disabled-tools read_file --max-turns 1` to recover interrupted reports.

## 4. OpenCode (`opencode v2.4.2`) — `opencode --help`, `opencode run --help`, `opencode models`
- **Canonical headless run:**
  `cd <dir> && timeout 360 opencode run --auto --archived --standalone -m <provider/model> --title "<title>" "<prompt>"`
- **From docs:**
  - Always invoke via `opencode run` (optional `[directory]` positional belongs only to interactive top-level `opencode`); `--file / -f <path>` attaches files directly and stdin pipes cleanly.
  - `--auto` auto-approves non-denied permissions; `--archived` keeps scripted runs out of interactive lists; `--standalone` uses an isolated server; `--format default|json`, `--thinking`.
  - Sessions: `-s <ses_id>`, `-c`, `--fork` (`opencode session list|export|delete`). Inspect model IDs live with `opencode models` (includes free `4M`-context non-Claude `H4`-safe **`opencode/subq-savant-1.4-free`** for holistic corpus weaves & long-context audits alongside `opencode/{deepseek-v4.1-flash-free,hy4-flash-free}` and `opencode-go/{glm-5.3,glm-5.3-flash,deepseek-v4.1-flash}`).

## 5. CommandCode (`commandcode 1.93.4`) — `commandcode --help`, `commandcode.ai/docs`
- **Canonical headless audit:**
  `cd <dir> && timeout 300 commandcode -p "$PROMPT" -t --permission-mode plan --max-turns 25 --no-session --skip-onboarding --output-format text`
- **From docs:**
  - `-p` / `--print` withholds mutating tools by default; use `--permission-mode plan` for read-only (available: `default|plan|accept-edits|yolo|dont-ask`), or `--tools-enable <csv>` / `--tools-all` to opt specific withheld tools back in.
  - `--max-turns <N>` defaults to `100` and **exits `8` on cap hit**. `--no-session` disables transcript persistence; omit it when `-r <id|name>` / `-c` / `--session <path|id>` / `--fork-session` may be needed.
  - `-m <model>` & `--effort <level>` select non-default models (`commandcode --list-models`). `--skip-onboarding` suppresses interactive prompts in CI.

## 6. Hermes Agent (`hermes v0.23.4`) — `hermes --help`, `hermes chat --help`, `hermes tools list`, `gateway-classic-cli.md`
- **Canonical headless invocations:**
  - Pipe-clean: `timeout 300 hermes --in <dir> --yolo -t file --ignore-rules -z "$PROMPT"`
  - Structured turn-capped: `timeout 300 hermes chat --oneshot -Q --in <dir> --yolo -t file --ignore-rules --source tool --max-turns 20 --run-budget 270 --query-file prompt.txt`
- **From docs (`cli.md`, `gateway-classic-cli.md`):**
  - Top-level `hermes -z` prints only the final response and accepts `--usage-file`, `--in`, `-t`, `--yolo`, `--ignore-rules`, `-m`, `--provider`, `--reasoning` — it **does NOT accept `--max-turns` or `--run-budget`** (`RC=2`, those flags exist on `hermes chat --oneshot`). Even with `-t file`, reading outside-workspace / snapshot dirs can detach with `RC=3` unless `--yolo` is set (pair with read-only `chmod -R a-w` snapshots).
  - **Refused with exit `2` on classic/oneshot gateway CLI (`hermes chat` / `-z` vs TUI):** `-w`/`--worktree`, `--image`, `-v`/`--verbose`, `--no-restore-cwd` in gateway mode require `hermes --tui` (use `agent.run_budget_seconds` in `config.yaml` when running top-level `-z`).
  - Available toolsets (`hermes tools list`): `file`, `terminal`, `web`, `browser`, `code_execution`, `vision`, `skills`, `todo`, `memory`, `delegation`, etc.
  - Isolation: `--ignore-rules` skips `AGENTS.md`/`SOUL.md`/memory; `--safe-mode` & `--ignore-user-config` require an explicit `--model`. `--query-file <path|->` avoids shell escaping.
  - Exits: `0` ok, `1` error, `2` unsupported option, `3` pending approval/lost turn (`hermes sessions discard <id> --yes`), `130` detach.

## 7. Qwen Code (`qwen 0.28.6`) — `qwen --help`, `qwen review run --help`
- **Canonical static audit:**
  `cd <dir> && timeout 360 qwen -m qwen4-max --advisor off --approval-mode yolo --exclude-tools edit write_file enter_worktree exit_worktree agent save_memory manage_memory run_shell_command --max-session-turns 18 --max-wall-time 330 --output-format text "$PROMPT" < /dev/null`
- **Canonical read + shell test audit:**
  `cd <dir> && timeout 420 qwen -m qwen4-max --advisor off --add-dir /tmp --approval-mode yolo --exclude-tools edit write_file enter_worktree exit_worktree agent save_memory manage_memory --max-session-turns 22 --max-wall-time 390 --output-format text "$PROMPT" < /dev/null`
- **From docs:**
  - Positional prompt defaults to headless one-shot (`-p` is deprecated). Because `--exclude-tools` and `--add-dir` are variadic arrays, place a scalar flag (e.g. `--output-format text`) immediately before positional `"$PROMPT"`.
  - `--approval-mode`: `plan` (refuses non-interactive read tools unless interactive approval is available), `default`, `auto-edit`, `auto`, `yolo`. For unattended headless runs, use `--approval-mode yolo` paired with explicit `--exclude-tools`.
  - Resource exits: `--max-session-turns` exits **`53`**; `--max-wall-time <sec|30s|5m>` and `--max-tool-calls` exit **`55`** (`--output-format text` buffers output until final turn, so wall-time aborts produce empty output; use `-o stream-json --include-partial-messages` if incremental output is needed).
  - `--bare` skips config/auth discovery (pair with `--auth-type` if used); `--chat-recording=false` disables `-r`/`-c` (`qwen sessions list`). For PR/diff review automation, `qwen review run [target] --json --approval-mode yolo` is built in.

## 8. Muse (`muse exec`) — `muse exec --help`
- **Canonical read-only static audit:**
  `cd <dir> && timeout 300 muse exec --workspace <dir> --prompt-file prompt.txt --yolo --disable-write --disable-shell --disable-web-tools --no-foreign-personal-context --reasoning-effort medium --max-model-steps 20`
- **Canonical code/build execution:**
  `cd <dir> && timeout 360 muse exec --workspace <dir> --prompt-file prompt.txt --trust-workspace --yolo --disable-web-tools --no-foreign-personal-context --reasoning-effort high --max-model-steps 30`
- **From docs:**
  - Approval & sandboxing are ON by default; pass `--yolo` (or `--disable-approval` / `--disable-sandbox`) for non-interactive headless execution, and pair with `--disable-write --disable-shell` for strictly non-mutating audits.
  - `--disable-web-tools` and `--no-foreign-personal-context` isolate runs from web access and foreign rules/skills; `--max-model-steps <N>` caps model turns; `--max-tool-output-bytes <N>` caps tool outputs (`0` or `>= 9`); `--json` emits JSONL events; `--output-schema <file>` shapes final JSON (`meta` provider); `-w create|existing` (`--worktree-base <ref>`) isolates git worktrees cleanly.

---

## 9. Lean 4 External Kernel Verifier (`leanchecker`) — Critical Stdin Hang Guard
- **NEVER run `leanchecker --help` or `leanchecker --version` (hangs on stdin).** `leanchecker` ignores unrecognized CLI flags or attempts to read from standard input indefinitely when invoked without a module target, causing silent hangs until timeout.
- **Canonical safe invocation:** Always pass `--fresh <ModuleName>` with stdin closed (`</dev/null` or `stdin=subprocess.DEVNULL`) inside the built Lake project directory:
  `lake env leanchecker --fresh <ModuleName> </dev/null` (must exit `RC=0`).
