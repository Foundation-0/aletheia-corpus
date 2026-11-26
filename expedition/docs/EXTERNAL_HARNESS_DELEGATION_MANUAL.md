# External Harness Delegation Manual

Compact operational reference for delegating read-only research, design, engineering, and adversarial review tasks across the 7 installed external agent harnesses. Extracted directly from each harness's live installed CLI documentation (`--help`, `config schema`, `models`, `tools list`).

## Universal Rules (All Harnesses)

1. **Zero Model/Harness Identity in Prompts:** Never tell a delegated agent what model, vendor, tier, or CLI harness it runs on. Specify only the task role, exact file paths, invariants, read-only constraint, and pass/fail or deliverable format. Record provenance only externally in the saved report header and `verification/AUDIT_LOG.md`.
2. **Read-Only & Hygiene:** Always set `export PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""` (CPU-only unless GPU lease held), and `OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2`. Redirect raw stdout/stderr to `/home/shahid/.cache/aletheia-snaps/<wave>/` and delete scratch once persisted to `verification/reports/`.
3. **Always Cap Wall-Clock Time:** Wrap every invocation in `timeout <secs>` (and pass native `--time-limit` / `--run-budget` / `--max-turns` where supported).
4. **Never Leave Repo Dirty:** Prefer harness-level write-tool blocking over prompt-only instructions; verify `git status --porcelain` stays empty.
5. **Quote Prompts Safely:** Always build prompts with a single-quoted heredoc (`PROMPT=$(cat <<'EOF' ... EOF)`) or `--prompt-file` / `--query-file` — never double-quoted strings containing backticks or `$`.
6. **Isolated Python Invocations (`-I`):** `python3 -I` ignores `PYTHONPATH`, `PYTHONSTARTUP`, and cwd (and system `python3` lacks `sympy`). For `sympy`-based repos (e.g. `aska-physical/*`), specify `/home/shahid/.venvs/aletheia-gpu/bin/python -I -B`; for `src/`- or `scripts/`-layout repos, pass `PYTHONPATH=src python3 -B` or insert the path via `sys.path.insert(0, ...)` inside `-I` inline probes; to wrap `builtins.open`/`sys.addaudithook` spies around `-I` scripts, run via `runpy.run_path(...)` inside `-I -B -` rather than `PYTHONSTARTUP`.
7. **Anti-Context-Bloat Throughput Rule (1–2 Bash Calls):** Never let an agent spend 8–10 turns calling `read_file` on 100+ KB scripts before running checks — multi-MB context bloat triggers `deadline` timeouts even on zero-tool harvests. Instruct 1–2 concise batched `bash` scripts (`python3 -I -B - <<'PY' ... PY` with `sys.path.insert(0, '.')`) with compact stdout (`< 4 KB`) and targeted line reads only for citations/failures.
8. **Positional `<path>` Before `--scripts`, `--work-root`, & Environment Traps:** In `aletheia audit-check`, `--scripts` uses greedy `nargs="*"` — always pass a SINGLE positional `<path>` **before** `--scripts <f1> <f2>` (`audit-check <path> --strict-ancestors --safety-scan --scripts ...`; two paths like `audit-check scripts tests` fail `exit 2`). Do NOT run `--strict-ancestors` on `/tmp/*` worktrees (`/tmp` mode `0o1777` always fails `--strict-ancestors`) — verify `--strict-ancestors` on clean non-`/tmp` repo roots. In `aletheia mutate`, pass `--work-root <root>` whenever `--test-cmd` lives outside `script.parent` (otherwise only `script.parent` is copied to `slot_0`, failing `BASELINE_TEST_FAILED`). Also pass `python3 -B -m aletheia ...` (NOT `-I`, unless `aletheia` is installed in site-packages, since `-I` strips `cwd`), and use `safetensors.safe_open(..., framework="pt", device="cpu")` when loading offline `bfloat16` weights (`numpy` raises `TypeError` on `bfloat16`).

---

## Quick Comparison Matrix

| Harness | Installed Ver | Working Dir Flag | Headless Mode | Write-Block / Read-Only Enforcement | Session Resume / Recovery |
|---|---|---|---|---|---|
| **Claude Code** | `2.1.332` | `cd <dir> &&` *(no `--cwd`)* | `-p` / `--print` | `--strict-mcp-config` + `--tools "Read,Grep,Glob"` (pure read) or `--disallowedTools "Edit,Write,NotebookEdit"` + `--permission-mode dontAsk --permission-prompts none` | `--resume <uuid> -p --strict-mcp-config --tools ""` |
| **Grok CLI** | `1.0.92` | `--cwd <dir>` | `-p "<prompt>"` *(or `--prompt-file`)* | `--no-subagents --always-approve --no-memory --disallowed-tools search_replace` | `-r <uuid> --no-subagents --max-turns 4 --cwd <dir>` |
| **Mistral Vibe** | `3.1.4` | `--workdir <dir>` | `-p "<prompt>"` *(or `--prompt-file`)* | `--trust --auto-approve --disabled-tools edit --disabled-tools write_file` | `--resume <sid> --trust --disabled-tools bash --disabled-tools read_file --max-turns 1` *(NO `--model`!)* |
| **OpenCode** | `v2.4.1` | `cd <dir> &&` | `opencode run --auto` | `--auto` + read-only prompt; `--archived` hides CI runs from session list | `opencode run --auto -s <ses_id> -m <model>` *(list via `opencode session list`)* |
| **CommandCode** | `1.93.3` | `cd <dir> &&` | `-p "<prompt>"` | `-t --permission-mode plan --no-session --skip-onboarding` | `-r <id>` / `--session <id\|path>` *(if `--no-session` omitted)* |
| **Hermes Agent** | `v0.23.4` | `--in <dir>` | `hermes -z "<prompt>"` or `hermes chat --oneshot -Q` | `-t file,terminal` (or `-t file` pure read) + `--run-budget <sec>` + `--ignore-rules` | `hermes chat --resume <sid> --oneshot -Q` *(list via `hermes sessions list`)* |
| **Qwen Code** | `0.28.4` | `cd <dir> &&` *(plus `--add-dir`)* | positional `"$PROMPT"` *(defaults one-shot)* | `--approval-mode plan` (pure read) or `--approval-mode yolo --exclude-tools edit write_file enter_worktree agent save_memory manage_memory` | `-r <id>` / `-c` (`qwen sessions list`; omit `--chat-recording=false`) |

---

## 1. Claude Code (`claude 2.1.332`)

**Best for:** System design, clean minimal architecture, subtle security/framing bypass review, formal elegance.

### Canonical Commands
```bash
# Pure read-only design / static audit (no shell execution needed):
cd <dir> && PYTHONDONTWRITEBYTECODE=1 timeout 420 claude -p \
  --strict-mcp-config \
  --tools "Read,Grep,Glob" \
  --permission-mode dontAsk \
  --permission-prompts none \
  --effort high \
  --output-format text \
  "$PROMPT" > "$OUT/out.md" 2> "$OUT/out.stderr"

# Read-only code/PR review needing git/test commands (note `--add-dir /tmp` & `--`!):
cd <dir> && PYTHONDONTWRITEBYTECODE=1 timeout 480 claude -p \
  --strict-mcp-config \
  --add-dir /tmp \
  --tools "Read,Grep,Glob,Bash" \
  --allowedTools "Read,Grep,Glob,Bash" \
  --disallowedTools "Edit,Write,NotebookEdit" \
  --permission-mode dontAsk \
  --permission-prompts none \
  --effort high \
  --output-format text \
  -- "$PROMPT" > "$OUT/out.md" 2> "$OUT/out.stderr"
```

### Key Flags (from `claude --help`)
- `-p, --print`: Non-interactive print and exit (skips workspace trust prompt).
- `--tools <list>`: Restrict available built-in tools (`""` = none, `"default"`, or e.g. `"Read,Grep,Glob,Bash"`).
- `--allowedTools` / `--disallowedTools`: Fine-grained allow/deny rules (e.g. `"Bash(git *)"`, `"Edit,Write"`).
- `--permission-mode <mode>`: `dontAsk`, `plan`, `auto`, `acceptEdits`, `bypassPermissions`, `manual`.
- `--permission-prompts none`: Auto-deny anything that would prompt instead of hanging in headless mode.
- `--effort <level>`: `low | medium | high | xhigh | max`.
- `--model <alias|name>`: e.g. `opus`, `sonnet`, `fable`, or full model name.
- `--add-dir <dir...>`: Grant read access outside `cwd`.
- `--no-session-persistence`: Skip saving transcript (omit if you want `--resume` recovery on timeout!).
- `--output-format`: `text` (default), `json`, `stream-json`.
- `--restricted`: Strips Bash/code-running/WebFetch tools and confines file tools to `cwd`/`--add-dir`.

### Session Recovery & Gotchas
- **Transcripts location:** `~/.claude/projects/<encoded-cwd>/<uuid>.jsonl`.
- **Timeout recovery:** `cd <dir> && timeout 240 claude --resume <uuid> -p --strict-mcp-config --tools "Read,Grep,Glob,Bash" --allowedTools "Read,Grep,Glob,Bash" --disallowedTools "Edit,Write,NotebookEdit" --permission-mode dontAsk --permission-prompts none --effort low --max-turns 3 --output-format text -- "Do NOT call tools; emit your complete report now."` *(Keep `--tools` matching the prior session — passing `--tools ""` on a multi-turn tool transcript can trigger `'No response requested.'` / timeout!)*
- **Gotchas:**
  1. **Always pass `--strict-mcp-config`:** Without it, Claude Code auto-loads ~150+ cloud MCP tools into headless `-p` context, inflating latency by 2–3×.
  2. **No `--cwd` flag** — always `cd <dir> &&` first.
  3. **Avoid `--permission-mode plan` in headless `-p`:** Can exit with `"No response requested."` or buffer until timeout; prefer `--tools "Read,Grep,Glob"` (pure read) or `--tools "Read,Grep,Glob,Bash" --allowedTools "Read,Grep,Glob,Bash" --disallowedTools "Edit,Write,NotebookEdit"` + `--permission-mode dontAsk --permission-prompts none`.
  4. **`-p` buffers stdout until completion; recover via `--resume` with `--effort low` and matching `--tools`:** A `timeout` exit (`124`) leaves `0 B` stdout; check `ls -lt ~/.claude/projects/<encoded-cwd>/*.jsonl` and resume with `--effort low --max-turns 3` keeping `--tools "Read,Grep,Glob,Bash" --allowedTools "Read,Grep,Glob,Bash" --disallowedTools "Edit,Write,NotebookEdit"` (passing `--tools ""` on `--resume` over a tool transcript causes `'No response requested.'` / stall, whereas matching tools + `"Do NOT call tools; emit report now"` recovers `14+ KB` cleanly in `<60s`!). Sessions killed mid-`api-request` before flushing the session index can fail `--resume` (`No conversation found with session ID`), so keep prompts surgical as primary defense.
  5. **Multi-file batching & `--max-turns` sweet spot (`RC=0`):** Instruct parallel `Read` calls + **ONE combined Bash check** on small targets (`--effort medium --max-turns 14`), OR set **`--max-turns >= 22..28`** on `>=5`-file / JSON-heavy delta audits (`--max-turns 14–16` exits `RC=1` with `Error: Reached max turns`, though `--resume <uuid> -p --strict-mcp-config ... --max-turns 10` recovers the accumulated session cleanly in `<30s`). Avoid `--model sonnet` + `< prompt.txt` stdin (can exit `0 B`).
  6. **Pure-text (no-tool) analytic turns:** `cd <dir> && timeout 300 claude -p --strict-mcp-config --tools "" --permission-mode dontAsk --permission-prompts none --effort high --max-turns 2 --output-format text -- "$PROMPT" < /dev/null` (verified 10–17 KB JSON turns in `<4 min`). Without `< /dev/null` it can hang on stdin until `timeout` (`RC=124`, `0 B`).
  7. **`--resume` is cwd-scoped:** sessions live under `~/.claude/projects/<encoded-cwd>/`; always `cd` to the ORIGINAL cwd before `--resume <uuid>` (resuming another cwd's UUID silently opens a different conversation). Find the right UUID by grepping the transcripts for a unique token (e.g. the `conjecture_id`). **Never pass `--bare`** under OAuth login (`Not logged in`, `RC=1`; `--bare` only reads `ANTHROPIC_API_KEY`).
  8. **Always pass `--allowedTools`, `--permission-prompts none`, and `-- "$PROMPT"` with `--permission-mode dontAsk`:** Omitting `--allowedTools "Read,Grep,Glob,Bash"` under `--permission-mode dontAsk` denies subsequent `Bash` calls after the first command! Without `--`, a positional `$PROMPT` placed directly after `--disallowedTools` is parsed as extra tool-deny rules, exiting immediately with `0 B` stdout! Also pass `--add-dir /tmp` (and any sibling read paths) whenever `--permission-mode dontAsk` runs out-of-tree tests or cross-repo parity checks.

---

## 2. xAI Grok CLI (`grok 1.0.92`)

**Best for:** Hardcore physical, structural, thermal, fluid, aerospace, manufacturing, and bare-metal C11/Rust/PTX/cryptographic engineering.

### Canonical Command
```bash
# Default for multi-tool code/PR/hardware audits (finishes cleanly in 90-150s with `--reasoning-effort low`!):
PYTHONDONTWRITEBYTECODE=1 timeout 300 grok \
  -m grok-4.7-build-fast \
  --reasoning-effort low \
  --no-subagents \
  --max-turns 14 \
  --always-approve \
  --no-memory \
  --disallowed-tools search_replace \
  --cwd <dir> \
  -p "$PROMPT" > "$OUT/out.md" 2> "$OUT/out.stderr"

# Heavy physics/architecture synthesis (batch into <=3 tool calls, 8-10 min timeout):
PYTHONDONTWRITEBYTECODE=1 timeout 480 grok \
  -m grok-4.7 \
  --reasoning-effort medium \
  --no-subagents \
  --max-turns 10 \
  --always-approve \
  --no-memory \
  --disallowed-tools search_replace \
  --cwd <dir> \
  -p "$PROMPT" > "$OUT/out.md" 2> "$OUT/out.stderr"
```

### Verified Models (`grok models`)
- `grok-4.7-build-fast` *(recommended default for multi-file PR/code/hardware audits — fast per-turn latency)*
- `grok-4.7` *(heavy reasoning — use only with `timeout 600+` and `<=8` turns, or via `opencode-go/grok-4.7`)*
- `grok-4.6` | `grok-4.5`

### Key Flags (from `grok --help`)
- `-p, --single <prompt>` / `--prompt-file <path>`: Headless single-run print to stdout and exit.
- `--cwd <dir>`: Working directory (**NEVER pass `--add-dir` to `grok`!** While parsed by CLI help, `grok 1.0.92` fails immediately at session creation with `Invalid params: "additionalDirectories is not supported: a session works only in its cwd"`!).
- `-m, --model <id>` & `--reasoning-effort <level>` *(alias `--effort`)*.
- `--max-turns <N>`, `--always-approve`, `--no-memory`, **`--no-subagents` (MANDATORY for headless!)**, `--disable-web-search`.
- `--permission-mode <mode>`: `default | acceptEdits | auto | dontAsk | bypassPermissions | plan`.
- `--tools <csv>` / `--disallowed-tools <csv>` / `--allow <rule>` / `--deny <rule>`.
- `--output-format`: `plain` (default), `json`, `streaming-json`, `streaming-messages-json`.
- `-r, --resume <id|title>` / `grok sessions list` / `grok export`: List, resume, or export sessions.

### Session Recovery & Gotchas
- **Transcripts location:** `~/.grok/sessions/<url-encoded-cwd>/<uuid>/chat_history.jsonl` (live turn timing in `~/.grok/logs/unified.jsonl`).
- **Timeout / max-turns recovery (proven reliable!):** If `timeout` or `--max-turns` stops a Grok run after it already read files/ran tests (last entry in `chat_history.jsonl` is `tool_result`), harvest its accumulated audit directly (use zero-tool harvest when all tests already ran!):
  ```bash
  # Zero-tool instant report harvest (note `-m grok-4.7-build-fast --reasoning-effort low` overrides heavy `grok-4.7` on resume!):
  PYTHONDONTWRITEBYTECODE=1 timeout 180 grok -r <uuid> \
    -m grok-4.7-build-fast --reasoning-effort low \
    --no-subagents --max-turns 1 --always-approve --no-memory \
    --disallowed-tools run_terminal_command,read_file,grep,list_dir,search_replace \
    --cwd <dir> \
    -p "Do NOT call any tools. Emit your complete report and verdict from the receipts already gathered."

  # Or allow <=1 remaining test command before reporting:
  PYTHONDONTWRITEBYTECODE=1 timeout 300 grok -r <uuid> \
    -m grok-4.7-build-fast --reasoning-effort low \
    --no-subagents --max-turns 4 --always-approve --no-memory \
    --disallowed-tools search_replace --cwd <dir> \
    -p "Finish your review NOW (at most 1 remaining test command if not yet run), then emit your complete report and verdict."
  ```
- **Gotchas:**
  1. **Always pass `--no-subagents --disallowed-tools search_replace`:** Without `--no-subagents`, Grok may spawn an internal reviewer subagent and time out with only a preamble; `search_replace` is Grok's built-in edit tool (passing `--disallowed-tools write_file,edit_file,create_file` warns `"name no tool, so they remove nothing"`). Also set `--max-turns >= 25` on `grok-4.7-build-fast` for `>1K`-line files or multi-file CUDA checks.
  2. **Heavy `grok-4.7` reasoning-effort trap & `--prompt-file`/multi-tool-ban hang:** On `>=1K`-line CUDA + multi-file syntheses, BOTH `--reasoning-effort high` (`660s`) AND `--reasoning-effort medium` (`420s`) — and even `opencode-go/grok-4.7` (`420s`) — can stall inside `streaming_reasoning` with `0 B` output. Prefer `-m grok-4.7-build-fast --reasoning-effort low -p "$PROMPT" --no-subagents --disallowed-tools search_replace` (NEVER pass `--prompt-file` AND multi-tool exclusions `--disallowed-tools run_terminal_command,read_file,...` simultaneously, which can stall `grok 1.0.92` at `inference_start` even on `-r <uuid>`!). If a long `3`-part answer hits `180s` stream timeout mid-output, split remaining untouched parts into a clean fresh `-p` prompt with inline facts (`<=120s`).
  3. **Always pass exact file/repo paths in the prompt:** Give exact absolute paths so turn 1 reads source directly. For no-tool JSON/text turns, prefix `"Do NOT call any tools"` and allow `--max-turns >= 6`: with `--max-turns 4` Grok may spend its turns on a self-check and emit only a one-line preamble (`97 B`). Always pass `< /dev/null` with `--always-approve` (headless `--permission-mode dontAsk` refuses bash).
  4. **Sessions are scoped to `--cwd`:** Run `cd <original-dir> && grok sessions list` to see sessions for that directory (`grok export <uuid>` exports transcripts as Markdown).
  5. **Prevent `Max turns reached` on read+test audits:** If prompting multiple targeted file reads plus shell tests/mutants, set `--max-turns 14` (or batch file inspection inside `run_terminal_command`); if `Max turns reached` hits right after reads, `-r <uuid> --max-turns 5 --disallowed-tools read_file,grep,list_dir,search_replace` executes the remaining shell batch and emits the report cleanly in ~2m.

---

## 3. Mistral Vibe CLI (`~/.local/bin/vibe 3.1.4`)

**Best for:** High-volume parallel cross-family theory, adversarial proofs, PR reviews, red-teaming, and bulk multi-file sweeps across 4 tiers.

### Canonical Command
```bash
PYTHONDONTWRITEBYTECODE=1 timeout 360 ~/.local/bin/vibe \
  --model <MODEL_ID> \
  --workdir <dir> \
  --trust \
  --auto-approve \
  --enabled-tools bash \
  --enabled-tools read_file \
  --max-turns 22 \
  --time-limit 330 \
  -p "<prompt>" > "$OUT/out.md" 2> "$OUT/out.stderr"
```

### Verified Model Tiers (pass `--model` explicitly on new sessions)
- **Tier 1 (Frontier theory / hardest adversarial review):** `mistral-large-4-0`
- **Tier 2 (Heavy cross-family formal/code audit):** `zai-glm-5-3`
- **Tier 3 (Fast PR review / red-team / targeted bugs):** `zai-glm-5-3-flash`
- **Tier 4 (Superspeed bulk technical sweeps):** `deepseek-v4-1-flash-1017`

### Key Flags & Built-in Tool Names (from `vibe --help` & `vibe config schema`)
- `-p, --prompt <text>` / `--prompt-file <path>`: Headless programmatic mode.
- `--workdir <dir>` / `--add-dir <dir>` *(repeatable)*.
- `--trust`: Trust working directory for this invocation only (**does NOT approve bash calls**).
- `--auto-approve` *(or `--approval-policy auto-approve`)*: Required for headless `bash` execution! Always pair with `--disabled-tools edit --disabled-tools write_file` for read-only safety.
- **Built-in tool names (`vibe 3.1.4`):** `read_file`, `bash`, `git_bash`, `edit`, `write_file`, `web_fetch`, `web_search`, `task`, `todo`, `skill`, `ask_user_question` *(Note: `grep` is **not** a built-in tool name in `vibe 3.1.4` — passing `grep` to `--enabled-tools` emits a stderr ignore warning; models search via `bash`)*.
- `--max-turns <N>`, `--time-limit <sec>` *(interrupts cleanly with exit 3)*, `--thinking <off|low|medium|high|xhigh|max>`, `--output <text|json|streaming>`, `--output-dir <dir>` *(writes `export.json` + session journal)*.

### Session Recovery & Gotchas
- **Session IDs (`vibe 3.1.4`):** Sessions live under **`~/.vibe/logs/session/unified/<uuid>/`** (indexed by `~/.vibe/logs/session/unified/.session-index.json`, NOT legacy `session_*` globs!) — match the exact session via `find ~/.vibe/logs/session/unified -maxdepth 1` or `meta.json` (`start_time`).
- **Turn-limit / time-limit resume & dump:**
  ```bash
  # Zero-tool final dump when all file/shell checks already finished:
  timeout 330 ~/.local/bin/vibe --resume "$SID" --trust \
    --disabled-tools bash --disabled-tools read_file \
    --max-turns 1 --time-limit 300 \
    -p "Do NOT call any tools. Emit your complete, self-contained report."

  # Or keep --enabled-tools bash --enabled-tools read_file if turn_limit stopped mid-check:
  TMPDIR=/dev/shm timeout 220 ~/.local/bin/vibe --resume "$SID" --workdir <dir> \
    --trust --auto-approve --enabled-tools bash --enabled-tools read_file \
    --max-turns 14 --time-limit 180 --output text -p "Finish remaining checks and emit report."
  ```
- **Gotchas:**
  1. **Pass `--model <ID>` & `--thinking <level>` ONLY on new sessions (no `-m` short flag, NEVER with `--resume`):** Vibe rejects `-m` (`exit 1`) on new runs, and both `--model` and `--thinking` fail immediately on `--resume`.
  2. **`--trust` alone denies headless `bash`:** Without `--auto-approve`, Vibe logs `Tool call denied: file_system.bash (needs approval, which a headless run cannot give)` and burns turns.
  3. **Use `--enabled-tools bash --enabled-tools read_file` (do NOT drop `read_file` or pass `grep`, and forbid `write_file`):** Vibe auto-spools long `bash` outputs to disk and denies `read_file`/`write_file` if excluded (`Tool call denied: file_system.read_file` / `write_file`), burning turns; passing `--enabled-tools bash --enabled-tools read_file` removes `edit`/`write_file` cleanly while keeping spooled-output reading intact (`grep` is not a Vibe tool name), and explicitly instructing `"Use inline bash heredoc (<<'PY'), never write_file"` avoids denied scratch writes.
  4. **Specify `"Respond strictly in English"` & prefer `deepseek-v4-1-flash-1017` over `zai-glm-5-3-flash` on `--resume`:** `zai-glm-5-3-flash` injects Chinese tokens, stutters digests, and hallucinates non-existent files/values during zero-tool `--resume` synthesis even when raw `journal/0000000000000001.jsonl` tool stdout passed cleanly — verify raw `structured_content.stdout` or fail over to `deepseek-v4-1-flash-1017` / `zai-glm-5-3` / `grok-4.7-build-fast`. `deepseek-v4-1-flash-1017` + 1-turn zero-tool `--resume "$SID"` reliably delivers `13–20+ KB` hallucination-free English reports.
  5. **Vibe `read_file` omits line numbers -> `mistral-large-4-0` line-counting bloat:** Vibe's built-in `read_file` returns raw text without line numbers, causing `mistral-large-4-0` to burn `~80 KB` / `>300s` manually counting lines when asked for exact `file:line` citations. For deep line-cited static audits, inline pre-numbered files (`NL: line`) via `--prompt-file` + `--thinking medium --max-turns 1 --disabled-tools bash --disabled-tools read_file` (completes reliably in ~4 min).
  6. **No-tool text turns:** `--disabled-tools bash --disabled-tools read_file ...` alone does not stop the model from *attempting* bash (`Tool call denied` → `Stopped: turn_limit`, `RC=3`, `0 B`). Prefix the prompt with `"Do NOT call any tools (no bash, no file reads). Reason internally and answer directly."` and use `--max-turns >= 4 --time-limit >= 200`. The harmless stderr line `Settings for model 'zai-glm-5-3-flash-vibe-free' are ignored` can be ignored.
  7. **Pass prompts via `--prompt-file`, forbid `>` repo redirects explicitly, keep runs synchronous (`--max-turns >= 20`), and avoid `>30 KB` bash dumps:** Unescaped backticks in `-p "..."` trigger shell command substitution before Vibe launches; `--enabled-tools bash` without `write_file` does **not** block shell `>`/`>>` redirects into the repo (so explicitly instruct `"NEVER write or redirect > files inside the repo; keep outputs in stdout"` and always snapshot pre/post `sha256sum`); forbid `&` background polling (use synchronous inline `-c` checks and `--max-turns >= 20` on multi-area math+suite runs — note `--output-dir <exp>` writes `session/meta.json` cleanly for `--resume "$SID"` recovery); parse `>30 KB` bash JSON outputs in-memory via Python, normalize non-ASCII/zero-width artifacts before persisting, and set `TMPDIR=/dev/shm`.

---

## 4. OpenCode CLI (`opencode v2.4.1`)

**Best for:** Cross-continent frontier reasoning & specialist verification across OpenAI, DeepSeek Pro, Alibaba Qwen, Moonshot Kimi, MiniMax, Xiaomi, and Tencent.

### Canonical Command
```bash
cd <dir> && PYTHONDONTWRITEBYTECODE=1 timeout 360 opencode run \
  --auto \
  --archived \
  -m <provider/model> \
  --title "<short-task-title>" \
  "<prompt>" > "$OUT/out.md" 2> "$OUT/out.stderr"
```

### Verified Frontier Models (`opencode models`)
- `opencode-go/gpt-6-luna` | `opencode-go/deepseek-v4-pro` | `opencode-go/qwen4-max` | `opencode-go/kimi-k3.1-pro`
- Also available: `opencode-go/deepseek-v4.1-flash`, `opencode-go/glm-5.3`, `opencode-go/glm-5.3-flash`, `opencode-go/minimax-m3`, `opencode-go/mimo-v2.6-pro`, `opencode-go/hy4`, `opencode/gpt-6.2-astra`, `opencode/gpt-6.2-sol`, `opencode/claude-fable-5-2`.

### Key Flags (from `opencode run --help`)
- `--auto`: Auto-approve permissions not explicitly denied.
- `-m, --model <provider/model[#variant]>`: Required for deterministic routing.
- `-s, --session <ses_id>` / `-c, --continue` / `--fork`: Continue or fork a session (`opencode session list` shows IDs + titles).
- `--archived`: Keep scripted runs out of interactive session lists.
- `--title <str>`: Makes session lookup instant in `opencode session list`.
- `-f, --file <path>`: Attach a file directly to the prompt.
- `--format default|json`, `--thinking`, `--standalone` *(private server instead of shared daemon)*.

### Session Recovery & Gotchas
- **Timeout recovery:** Find `<ses_id>` via `opencode session list`, then run:
  `timeout 240 opencode run --auto -s <ses_id> -m <model> "Do NOT run long scripts. Emit your complete report now."`
- **Gotchas:**
  1. Tool logs go to `stderr`; final markdown answer goes to `stdout`. If a model spends too many turns searching for definitions/paths, `timeout` yields `0 B` stdout — always supply exact file paths and exact math definitions up front, and `--session` resume if timed out.
  2. Default system Python lacks `numpy`/`sympy` — if a script needs `torch`/`safetensors`/`numpy` (CPU-only), specify `/home/shahid/.venvs/aletheia-gpu/bin/python` with `CUDA_VISIBLE_DEVICES=""`. Always explicitly instruct `python3 -I -B` inside prompts since OpenCode's internal bash may not propagate `PYTHONDONTWRITEBYTECODE=1`.
  3. **`opencode-go/*` usage quotas (5-hour AND weekly):** If stderr returns `OpenCode Go 5 hour usage limit reached` or `OpenCode Go weekly usage limit reached` (exit `1`, `0 B` stdout), fail over automatically (for `qwen4-max`: native `qwen -m qwen4-max --approval-mode plan --max-wall-time 420`; the same model ids also exist under the separately-billed `opencode/<model>` Zen provider — confirm billing before routing there): to Vibe Pro (`mistral-large-4-0`, `zai-glm-5-3`, `zai-glm-5-3-flash`), Grok CLI (`grok-4.7-build-fast --reasoning-effort low` / `grok-4.7`), Claude Code, CommandCode, or Hermes until the 5-hour window resets.

---

## 5. CommandCode CLI (`commandcode 1.93.3`)

**Best for:** Thinking Machines (`inkling-2-mini` / `inkling`) looped-transformer & architecture critiques, plus rapid access to 105 OSS/frontier models.

### Canonical Command
```bash
cd <dir> && PYTHONDONTWRITEBYTECODE=1 timeout 360 commandcode \
  -p "<prompt>" \
  -t \
  --permission-mode plan \
  --max-turns 25 \
  --no-session \
  --skip-onboarding \
  > "$OUT/out.md" 2> "$OUT/out.stderr"
```

### Selected Models (`commandcode --list-models`, 105 total)
- Default: `thinkingmachines/inkling-2-mini` (also `thinkingmachines/inkling`, `thinkingmachines/inkling-small`).
- Pass `-m <id> --effort <low|medium|high>` for e.g. `deepseek/deepseek-v4-pro`, `moonshotai/kimi-k3.1-pro`, `qwen/qwen4-max`, `zai-org/glm-5.3`, `nvidia/nemotron-3-ultra-550b-a55b`, `sakana/fugu-ultra`, `meta/muse-spark-1.1`.

### Key Flags (from `commandcode --help`)
- `-p, --print [query]`: Non-interactive output and exit.
- `-t, --trust`: Auto-trust project.
- `--permission-mode <default|plan|accept-edits|yolo|dont-ask>`: Use `plan` for strict read-only.
- `--max-turns <N>`: Cap turns in `-p` mode (**exits with code `8` on cap hit**).
- `--no-session` *(omit if resumable via `-r`/`--session`)*, `--skip-onboarding`, `--add-dir <dir>`, `--output-format text|json`, `--verbose` *(tool progress to stderr)*.
- `--tools-enable <csv>` / `--tools-all`: Opt in to tools withheld in headless `-p` mode.

### Gotchas
- **Exit code `8`** means `--max-turns` was hit (not a crash). Omit `--no-session` if expecting complex multi-file audits that might need `--resume`.
- **Pin single-file scope explicitly on default model (`thinkingmachines/inkling-2-mini`):** Instruct `"Read ONLY this ONE file and DO NOT open, search, or list any other files"` — otherwise it burns turns browsing sibling notes. With single-file scope, default `inkling-2-mini` completes `15–18 KB` reports reliably in `30–60s`. Non-default `-m deepseek/...` and `-m qwen/...` models can stall indefinitely in headless mode; route those via Vibe or OpenCode instead.

---

## 6. Hermes Agent (`hermes v0.23.4`)

**Best for:** Independent multi-step security/triage audits, cross-checking prior reviewer reports against live source, and strict budgeted oneshot runs (`nous` provider).

### Canonical Commands
```bash
# Preferred (hard wall-clock self-wrap-up via --run-budget; quiet final output):
PYTHONDONTWRITEBYTECODE=1 timeout 330 hermes chat \
  --oneshot -Q \
  --in <dir> \
  --max-turns 20 \
  --run-budget 270 \
  -t file,terminal \
  --ignore-rules \
  -q "<prompt>" > "$OUT/out.md" 2> "$OUT/out.stderr"

# Ultra-clean pipe mode (prints ONLY final text, zero session_id line, auto-bypasses approvals):
PYTHONDONTWRITEBYTECODE=1 timeout 300 hermes \
  --in <dir> \
  -t file,terminal \
  --ignore-rules \
  -z "<prompt>" > "$OUT/out.md" 2> "$OUT/out.stderr"
```

### Key Flags & Toolsets (from `hermes --help`, `hermes chat --help`, `hermes tools list`)
- `hermes chat --oneshot -Q` *(or top-level `hermes -z "<prompt>"`)*: Non-interactive single-query execution.
- `--query-file <path>`: Pass large/quoted prompts safely without shell escaping (`-` reads stdin).
- `--in <dir>`: Run inside `<dir>` without needing `cd`.
- `--run-budget <sec>`: **Gold feature** — at 80% elapsed, Hermes sends itself a wrap-up notice and caps provider timeouts so it emits a finished report instead of dying with `0 B`. Always set `~30-60s` below outer `timeout`.
- `-t, --toolsets <csv>`: Restrict enabled toolsets! Useful read/audit subsets from `hermes tools list`: `file` (file ops only), `file,terminal` (files + shell), `file,terminal,code_execution`.
- `-m, --model <id>`, `--provider <name>`, `--reasoning <none|minimal|low|medium|high|xhigh|max|ultra>`.
- `--ignore-rules` *(skips AGENTS.md/SOUL.md/memory auto-injection for clean isolation)*, `--source tool` *(keeps automated runs out of interactive session lists)*, `--format text|stream-json`.
- `--resume <sid>` / `hermes sessions list`: Resume a session by ID (`session_id:` is printed to stderr in `hermes chat --oneshot -Q`).

### Gotchas
- `hermes chat --oneshot -Q` prints `session_id: ...` to stderr (keep stdout clean by redirecting `2> out.stderr`); top-level `hermes -z` omits even that line and supports `--usage-file <path>` for cost/token accounting.
- Default model in `~/.hermes/config.yaml` is configured on provider `nous` (`tencent/hy4-flash:free`); override with `-m` / `--provider` if a specific model is requested.

---

## 7. Qwen Code CLI (`qwen 0.28.4`)

**Best for:** High-context (`1M`) architectural/codebase verification and fast multi-vendor runs (`qwen4-max` + QwenCloud Token Plan endpoints).

### Canonical Commands
```bash
# Pure static read-only analysis (no shell execution):
cd <dir> && PYTHONDONTWRITEBYTECODE=1 timeout 360 qwen \
  -m qwen4-max \
  --approval-mode plan \
  --chat-recording=false \
  --max-session-turns 12 \
  --max-wall-time 330 \
  --output-format text \
  "$PROMPT" > "$OUT/out.md" 2> "$OUT/out.stderr"

# Read-only code/test audit needing shell tests (write/edit tools hard-excluded!):
cd <dir> && PYTHONDONTWRITEBYTECODE=1 QWEN_CODE_SUPPRESS_YOLO_WARNING=1 timeout 420 qwen \
  -m qwen4-max \
  --advisor off \
  --add-dir /tmp \
  --approval-mode yolo \
  --exclude-tools edit write_file enter_worktree agent save_memory manage_memory \
  --max-session-turns 22 \
  --max-wall-time 380 \
  --output-format text \
  "$PROMPT" > "$OUT/out.md" 2> "$OUT/out.stderr"
```

### Verified Models (`~/.qwen/settings.json` `modelProviders.openai`)
- `qwen4-max` *(default `xhigh`, `1M` ctx — flagship verifier)* | `qwen3.8-max` | `qwen3.7-plus` | `qwen3.8-flash`
- Also configured on QwenCloud Token Plan: `deepseek-v4-pro-0813`, `deepseek-v4.1-flash`, `glm-5.3`.

### Key Flags & Tool Names (from `qwen --help` & `ToolNames`)
- Positional `"$PROMPT"`: Headless one-shot text mode (`-p` deprecated; use `--output-format text|json|stream-json`).
- `--approval-mode <plan|default|auto-edit|auto|yolo>`: `plan` blocks both edits and shell commands; `yolo` + `--exclude-tools edit write_file ...` permits headless shell tests without file edits.
- **Built-in tool names:** `read_file`, `glob`, `grep_search`, `run_shell_command`, `edit`, `write_file`, `enter_worktree`, `exit_worktree`, `agent`, `lsp`, `save_memory`, `manage_memory`.
- `--max-session-turns <N>`, `--max-wall-time <sec|5m>` *(exits `55` on exceed)*, `--max-tool-calls <N>` *(exits `55`)*, `--add-dir` (`--include-directories`), `--chat-recording=false`, `-r <id>` / `qwen sessions list`, `--json-schema`, `--advisor off`.

### Gotchas
1. **NEVER pass `--bare` without `--auth-type openai`:** `--bare` skips loading `security.auth.selectedType` from settings, failing immediately with `No auth type is selected`.
2. **`--max-session-turns <= 14` risks `RC=53` on chunked file reads + shell checks:** Always set `--max-session-turns >= 22` when auditing multi-file/large targets (or instruct batching inspection inside read-only shell commands), and keep recording enabled if `-r <session-id>` recovery might be needed.
3. **Place a non-array flag (`--output-format text`) AFTER yargs `[array]` options (`--exclude-tools ...`, `--add-dir ...`)** before positional `"$PROMPT"`, so the prompt is not parsed as an extra tool/directory argument.
4. **Always pass `--advisor off` & `--max-wall-time >= 420` on `qwen4-max` batched audits:** `qwen4-max` (`xhigh`) can spend `3–4 min` thinking on Turn 1 before calling tools, and even after hitting `RC=55`, a completed final text message is often saved verbatim in the last line of `~/.qwen/projects/<cwd-slug>/chats/<sid>.jsonl` (omit `--chat-recording=false` so recovery/inspection works cleanly).
5. **Prevent bash stop-on-first-failure (`set -e`) masking multi-check batches:** When asking any headless harness to run `twin-check` + `audit-check` + `diff` in one shell command, explicitly instruct running each sub-check independently regardless of individual exit code so one non-zero gate does not skip the rest.
6. **Qwen tool-deny rules inspect inside `run_shell_command` (`extractShellOperationsAcrossCommands`):**
   - `--exclude-tools edit` blocks shell strings containing `rm`, `cp`, `mv`, heredocs (`<<`), redirects (`>`/`>>`), `-o`, **`>` comparisons inside inline Python** (e.g. `if x > y`), OR **backticks** (`` ` ``) with `Matching deny rule: "edit"`. Route `/tmp` builds requiring `rm`/`-o` to Grok/Vibe, or pass `python3 -c` with `<`/`<=` only and `chr(45)+"o"` inside `tempfile.TemporaryDirectory()`.
   - `--exclude-tools read_file` ALSO blocks `run_shell_command` invocations containing file-reading operations (`cat`, `head`, `open`, `sha256sum`) with `Matching deny rule: "read_file"`! **NEVER exclude `read_file`/`glob`/`grep_search` when `run_shell_command` is enabled.**
7. **Keep recording ON on long `--max-wall-time` Qwen runs; avoid `--approval-mode plan` on shell-test or `>30 KB` 1-line JSON audits:** Passing `--chat-recording=false` discards un-flushed streamed output if `--max-wall-time` triggers `RC=55`, leaving zero recovery log; omit it so turns persist in `$HOME/.qwen/projects/<cwd-slug>/chats/<sid>.jsonl` (extract completed text if stalled!), budget ~60-90s for post-turn `managed-auto-memory-extractor`, and pass `--exclude-tools skill agent enter_worktree exit_worktree save_memory manage_memory`. Crucially, **`--approval-mode plan` blocks `run_shell_command` completely** (forcing chunked `read_file`/`grep_search` loops that truncate compact 1-line JSONs at `~25–30 KB` and hit `RC=55` with `0 B` stdout!) — route audits needing read-only `git diff`/`sha256sum`/`python3 -I -B` or large compact JSON parsing either to `--approval-mode yolo --exclude-tools edit write_file ...` (within rule #6's shell-deny syntax) or directly to Claude/Vibe.
8. **qwen4-max pure-text turns: route via OpenCode.** `qwen -m qwen4-max --approval-mode plan --max-wall-time 180` exited `RC=55` with `0 B` on a 5 KB no-tool prompt (Turn-1 xhigh thinking exceeds the wall clock). For no-tool text/JSON turns use `timeout 300 opencode run --auto --archived --standalone -m opencode-go/qwen4-max "$PROMPT"`; keep native `qwen` for tool-using codebase audits with `--max-wall-time >= 420`.
9. **Python `-I` + Aletheia CLI, `unittest`, & `mutate` `_HERE` / venv traps on `publish/*`:** Stock `python3 -I` implies `-P` (drops `cwd` and `PYTHONPATH`), so invoking `-I -B -m aletheia` from a repo checkout fails with `No module named aletheia`, and `-I -B -m unittest dir/test_foo.py` fails with `No module named 'dir'` (use `-m unittest discover -s dir -p 'test_*.py'` or run the test script directly as a file) — invoke `PYTHONPATH=. python3 -B -m aletheia ...` from a current v2 checkout (e.g. `publish/aletheia-s119-s120-barrington-bridges`, or `aletheia-py -I -B` on PyTorch-dependent repos like `holosphere`, where stock `/usr/bin/python3` lacks `torch` and silently skips/fails tests so `mutate` drops kill rate!), run `/usr/bin/python3 -I -B test_foo.py` directly as a script (inserting `_HERE` cleanly), pass `--test-cmd "..." --work-root .` (exact CLI flag; `--repo-root` is invalid) or `--add-cwd` to `mutate` **from inside `<track_dir>`** (`_HERE = Path(__file__).resolve().parent` imports unmutated repo files if given an absolute path, while nested relative paths without `--work-root .` fail `BASELINE_TEST_FAILED` in `/dev/shm` sandbox slots). Also omit CUDA-requiring live GPU scripts (`[ERR_NO_CUDA]`) from CPU-only `audit-check --scripts ...` R4 sweeps, and inspect Vibe session journals (`~/.vibe/logs/session/unified/<uuid>/journal/*.jsonl`) whenever Flash hits `turn_limit`/`deadline` on `--resume`.
