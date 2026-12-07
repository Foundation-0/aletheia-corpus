You are a senior systems engineer building a mechanical, bounded-behavior Context Hygiene Enforcement System inside the Antigravity plugin at $HOME/.gemini/config/plugins/aletheia-research/.

STRICT CONTEXT & SCOPE:
- Pure systems engineering / Antigravity CLI plugin hooks / deterministic state-machine enforcement (zero ML/RL/quantization/inference code).
- Work strictly as ONE agent. Do NOT spawn subagents.
- Use PYTHONDONTWRITEBYTECODE=1 and python3 -I -B for all Python checks/tests. Zero bare `assert`s in production code. Zero raw `[REDACTED_SECRET:unix_home_path]` literals in committed plugin docs/rules/policies (use `$HOME` or `os.path.expanduser("~")`).
- Keep `AGENTS.md` strictly `< 24,000 B` (only touch `AGENTS.md` if adding a tiny <=2-line pointer, or leave `AGENTS.md` untouched if already near 23,830 B!).

STEP 1 — INSPECT EXACT ANTIGRAVITY HOOK & PLUGIN SPECIFICATION (ZERO GUESSING):
1. Read `[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/builtin/skills/agy-customizations/SKILL.md` (and any referenced hook/plugin docs in that skill directory) to determine the EXACT supported:
   - Plugin manifest & hooks configuration schema (`plugin.json`, `hooks/hooks.json`, etc.)
   - Exact hook event names (e.g., `PreToolUse`, `PostToolUse`, `PreInvocation`, `UserPromptSubmit`, etc.)
   - Exact stdin JSON payload fields (specifically: how to detect tool name, tool args, tool output, conversation/session ID, and crucially how to distinguish the root `@coordinator` from subagents/swarm workers so workers are NOT blocked from deep excavation!)
   - Exact stdout JSON response schema (how to `block`/`deny` a tool call with an actionable message vs `allow` vs inject `additionalContext` / system message).
2. Read the existing plugin tree at `$HOME/.gemini/config/plugins/aletheia-research/` (`plugin.json`, `hooks/`, `scripts/`, etc.) so our new bounded-behavior system integrates cleanly with existing hooks (such as the post-compaction `PreInvocation` hook) without breaking or duplicating them.
3. Also check `$HOME/Projects/expedition/cartography/KAIZEN_CHANGELOG.md` (tail/recent K-01/K-02 entries) for real historical coordinator context-bloat incidents.

STEP 2 — DESIGN & IMPLEMENT `aletheia-hygiene` BOUNDED-BEHAVIOR SYSTEM:
Design a deterministic, fail-closed, bounded-behavior system driven by a clean JSON policy file (`hooks/hygiene_policy.json`) + lightweight stdlib-only Python hooks (`python3 -I -B`, <30ms latency, zero external dependencies, atomic file locking, fail-open ONLY on unexpected internal hook crash with logged warning — never silently broken — and fail-closed on verified policy violations!):

A. **Scope Detection (Coordinator-Only Strictness):**
   - Strictly enforce thin-coordinator gates ONLY on the root coordinator session.
   - Auto-detect subagents / swarm workers (using exact payload fields or environment/conversation metadata documented in `agy-customizations` and Antigravity's swarm state, e.g., checking whether `conversation_id` belongs to a worker in swarm `members.json` or has a parent agent ID). Document exact detection logic and test both coordinator and worker modes!

B. **Mechanical Pre-Tool Gates (`hooks/context_hygiene_pre.py`):**
   Enforce bounded behavior mechanically BEFORE bloat enters context:
   1. **Gate H1 — `read_file` Bounded Span & Wide-File Guard:**
      - Block `read_file` in `@coordinator` if `StartLine` or `EndLine` is omitted on files > 4,096 B, OR if requested line span `EndLine - StartLine + 1 > 40`, OR if reading known wide ledgers/reports/logs (`*_REPORT.md`, `AUDIT-*.md`, `BRIEF_*.md`, `AUDIT_LOG.md`, `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, `AGENTS.md`, `SKILL.md`, `QUICK_REFERENCE.md`, `*.log`, `*.jsonl`, `*.json` > 4 KiB) with span > 20 lines.
      - Exception: allow small receipts `*_RECEIPT.md` <= 2,500 B and images (`.png`, `.jpg`, `.jpeg`, `.webp` for visual `grim` verification!).
   2. **Gate H2 — Inline Excavation & Bloat Command Ban in `@coordinator`:**
      - Block `search_web` in `@coordinator` (excavation MUST go to workers).
      - Block `run_command` in `@coordinator` when invoking inline excavation / network / unbounded reading tools directly: `curl`, `wget`, `lynx`, `hf ` / `huggingface-cli`, `gh api` / `gh pr view` / `gh repo view` / `gh issue view` / `gh search`, multi-line `python3 -c`, raw `cat` on >4 KiB files or reports/logs, or unbounded `sed`/`awk`/`grep`/`rg`/`jq` reading `scratch/*REPORT*.md`, `AUDIT*.md`, `*_LOG.md` without delegation.
      - **Clean Allowlist (never break legitimate coordinator operations!):**
        - Launching external CLI workers via `scripts/ext_worker_run.py` OR redirecting `qwen`/`claude`/`vibe`/`muse`/`opencode`/`hermes`/`commandcode` stdout/stderr to a log file (`> "$LOG" 2>&1` or `&>`).
        - Running our bounded `scripts/reanchor_receipt.py` or `scripts/host_resource_guard.py --status`.
        - Display/system control commands (`hyprctl`, `grim`, `aletheion-brightness-sync`, `aletheion-display`, `systemctl --user`, `nvidia-smi --query-gpu=...`, `pgrep`, `ps`, `sha256sum`, `wc`).
        - Note: NEVER block `write_file` to `scratch/PROMPT_*.md` or `scratch/BRIEF_*.md` (needed to brief workers!).
   3. **Gate H3 — Stateful Per-Turn & Session Bounded Inspection Budget (The Anti-Slice-Chaining Gate!):**
      - Persist lightweight per-session JSON state under `$HOME/.cache/aletheia-hygiene/<session_id>.json` (atomic temp-file + `os.replace`, `O_NOFOLLOW` check).
      - Track per-turn inspection calls (`read_file` excluding images + read-only inspection `run_command`s, excluding worker launchers & system controls) and cumulative inspection output bytes returned in the current user turn.
      - **Hard Turn Budget:** Max **`2` direct inspection calls** AND max **`4,096 B` cumulative inspection output** per user turn in `@coordinator`!
      - If `@coordinator` attempts a 3rd inspection call OR already exceeded `4,096 B` in this turn, **BLOCK** the tool call with a crisp, actionable message:
        `[HYGIENE-H3 BLOCKED] Coordinator per-turn inspection budget exhausted (calls=2/2, bytes=4120/4096). Stop slicing files in @coordinator; synthesize from existing receipts or delegate via scripts/ext_worker_run.py.`
      - Also guard `read_board`: block `read_board` in `@coordinator` if `limit > 2` (unless `seqs` has <=2 items).
   4. **Gate H4 — Mechanical No-Claude-on-ML/RL/Quant/Inference Guard:**
      - If `run_command` invokes `claude` (directly or via `ext_worker_run.py`) AND the command line OR referenced prompt file (`PROMPT_*.md`) contains ML/RL/quantization/inference/post-training/LoRA/ES/model-architecture targets (unless explicitly scoped to pure-Lean/UI/systems), **BLOCK** with clear explanation routing to `qwen`/`vibe`/`muse`/`hermes` instead!

C. **Post-Tool Budget Accountant & Rolling Watermark (`hooks/context_hygiene_post.py`):**
   - Measure ACTUAL bytes & line counts of tool responses (`read_file`, `run_command`, `read_board`).
   - Update both `turn_bytes`/`turn_inspections` and cumulative `session_bytes` (since last compaction) in `$HOME/.cache/aletheia-hygiene/<session_id>.json`.
   - Inject a compact 1-line `additionalContext` telemetry ping ONLY when crossing thresholds (`turn_bytes >= 3072` [75%], `session_bytes >= 100000` [warn], or `session_bytes >= 160000` [recommend `/compact`]) — ZERO noisy chatter on normal small calls!

D. **Turn & Compaction Reset Hook (`hooks/context_hygiene_reset.py`):**
   - Hook into `UserPromptSubmit` (and/or `PreInvocation` compaction detection) so `turn_inspections=0` and `turn_bytes=0` reset cleanly on every new user turn, and `session_bytes=0` resets on compaction (`<CONTEXT_SUMMARY>`).

E. **Standardized Zero-Slice External Worker Launcher (`scripts/ext_worker_run.py`):**
   - A clean, stdlib-only CLI wrapper (`python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli qwen --prompt <PROMPT.md> --log <LOG> --receipt <RECEIPT.md> [--expect <f1> ...] [--cwd <dir>] [--timeout 1200]`) that:
     - Supports `qwen`, `claude`, `vibe`, `muse`, `opencode`, `hermes`, `commandcode` with our exact verified flags (e.g., `qwen -m qwen4-max --approval-mode yolo --chat-recording=false --max-session-turns 48 --fallback-model deepseek-v4-pro-0813,glm-5.3 -o stream-json`, `claude -p --model claude-opus-5-5 --effort high ...`).
     - Enforces the **No-Claude-on-ML/RL/Quant/Inference** check fail-closed before spawning!
     - Redirects ALL raw streaming output to `--log` so stdout stays clean.
     - Automatically parses the final assistant result / `--receipt` file on exit and prints ONLY a **strictly bounded `<=18 lines / <=1,800 B` summary** (exit code, elapsed seconds, artifact SHA-256 prefixes, and the concise receipt text) — eliminating any temptation for `@coordinator` to run follow-up `sed`/`grep`/`jq` slicing!

F. **Bounded Re-Anchor Helper (`scripts/reanchor_receipt.py`):**
   - A 1-command `<=12L` post-compaction re-anchor script (ledger SHA-256s, `AGENTS.md` byte count, `MemAvailable`, `nvidia-smi`, `aletheia diagnose` summary, display status, `gh` active account, hygiene budget status) so Turn-1 Re-Anchor is always guaranteed bounded `<1,200 B`!

STEP 3 — RIGOROUS VERIFICATION:
1. Write a comprehensive test suite under `$HOME/.gemini/config/plugins/aletheia-research/tests/test_context_hygiene.py` covering:
   - H1 (`read_file` unbounded, >40L, wide report >20L blocked; small receipt & `.png` allowed)
   - H2 (`search_web` blocked; `curl`/`hf`/`gh api`/`sed` report slicing blocked; `ext_worker_run.py`, `reanchor_receipt.py`, `hyprctl`, `grim`, redirected worker launch allowed)
   - H3 (per-turn 2-call / 4096 B cap blocks 3rd call and over-byte calls; `UserPromptSubmit` resets turn budget; compaction resets session budget)
   - H4 (`claude` + quantization/RL prompt blocked; `claude` + UI/systems/pure-Lean prompt allowed; `qwen` + quantization prompt allowed)
   - Worker/subagent exemption (verified that non-coordinator sessions are NOT blocked by H1/H2/H3!)
   - `ext_worker_run.py` dry-run & receipt truncation (`<=18L / <=1,800 B`) & No-Claude-on-ML guard
   - `reanchor_receipt.py` output strictly `<=15L / <=1,500 B`
   - Real `R4` parity: run under ALL THREE modes:
     - `python3 -I -B -m unittest ...`
     - `python3 -I -O -B -m unittest ...`
     - `python3 -I -B -W error -m unittest ...`
2. Run `agy plugin validate --strict $HOME/.gemini/config/plugins/aletheia-research` and verify **0 errors, 0 warnings**!
3. Run `aletheia` safety/audit check on our new plugin files (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <file> --safety-scan`) and verify 0 issues & 0 `[REDACTED_SECRET:unix_home_path]` leaks!
4. Write a concise `<=15`-line summary receipt to:
   `$HOME/Projects/expedition/scratch/HYGIENE_SYSTEM_BUILD_RECEIPT.md`
   listing every file created/modified, exact SHA-256 prefixes, exact hook events wired, test pass counts across `3x -I`, and `agy plugin validate --strict` result.

When finished, print ONLY the <=15-line receipt.
