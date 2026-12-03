# Task Spec: Deeply Encode Context-Lifecycle & Cold-Cache Hygiene (`CS-15`) into `Foundation-0/aletheia`

- **Target Clone:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-context-lifecycle`
- **Branch:** `feat/context-lifecycle-and-cache-hygiene` (strict `+1` DCO commit off live `origin/main @ 49abcbac6641328f8a980690ee4dbbe05008a779`; ZERO pushes — leave committed locally for independent cross-family verification).
- **Strict Non-Collision:** Do NOT touch `studies/` or `tests/test_study_*` (zero conflict with open PRs `#124`, `#109`, `#107`, `#96`) and do NOT alter any `twin_contract.json`-pinned lines (e.g., `LICENSE`, `` `14` verifier scripts `` in `README.md`, or add unknown `AUDIT-xxx` IDs in `spec/**/*.md` / `README.md`).

## 1. Core Architectural Scope (Encode Persistently for ALL Users & Harnesses)

Encode four concrete, measurable efficiency optimizations permanently across spec, CLI code, role prompts, bundled plugin, and all 6 platform adapters:

1. **Ephemeral Worker Retire & Respawn:** Once a worker lands its task cleanly on disk and its history is no longer relevant to the next task, retire it permanently (confirming zero active background tasks and landed work) and spawn a fresh zero-context worker referencing the exact disk artifacts.
2. **Cold-Cache Reactivation Guard:** Never leave a bloated (`>150K`-token default threshold) idle worker parked past prompt-cache TTL only to reactivate it cold (billing full stale history as an uncached cache miss). Either retire it in favor of a fresh zero-context worker on the next round, or run manual pre-idle compaction (`/compact` in interactive sessions) before extended idle delays.
3. **External-File-In-Place Discipline:** Never pull long blocks of text, raw logs, multi-file SHA-256 manifests, full diffs, or large JSON payloads into chat sessions or swarm board messages. Write/read them in place on disk (`verification/reports/`, `scratch/`), filter command outputs (`tail`/`jq`/summary scripts), and keep board messages concise (`<= 12` lines: verdict/status + disk path + digest + action).
4. **Wave-Boundary Rotation for Persistent Operational Roles:** Rotate high-churn operational roles (cartographer/portal-keeper, verifier/router, peer-weaver, corpus compiler) between waves instead of accumulating recursive compactions inside one thread.

## 2. Exact Deliverables in `publish/aletheia-context-lifecycle`

### A. Canonical Spec (`spec/proposals/CONTEXT_LIFECYCLE_AND_CACHE_HYGIENE.md`)
- Define **`CS-15` (Context-Bloat & Cold-Cache Reactivation Trap)** and the 4 invariants above cleanly in neutral, portable framework prose (zero host-specific paths, zero personal handles, zero model/vendor names, zero unknown `AUDIT-xxx` IDs).
- Include the exact pure-`Q` billing dominance model:
  - Cold-cache reactivation cost: $C_{\text{cold}}(L) = c_{\text{miss}} L$ (when $\tau_{\text{idle}} \ge \tau_{\text{TTL}}$) vs. warm reactivation $C_{\text{warm}}(L) = c_{\text{hit}} L$.
  - Fresh ephemeral respawn cost: $C_{\text{respawn}}(L_0) = c_{\text{miss}} L_0$ (strictly dominates cold reactivation whenever $L_0 < L$).
  - Pre-idle compaction cost: $C_{\text{compact}}(L_{\text{sys}}, S) = c_{\text{out}} S + c_{\text{miss}}(L_{\text{sys}} + S)$ (strictly dominates cold reactivation whenever $L > L^* = L_{\text{sys}} + S(1 + c_{\text{out}} / c_{\text{miss}})$).

### B. Executable Pure-`Q` Module & CLI Subcommand (`aletheia/context_hygiene.py` + `aletheia/cli.py` + `aletheia/scaffold.py`)
- Create `aletheia/context_hygiene.py` (stdlib-only, pure `int` / `fractions.Fraction`, ZERO floats, ZERO bare `assert`s, `O_RDONLY | O_NOFOLLOW | O_NONBLOCK` + `S_ISREG` + byte cap `<= 16 MiB` + strict `loads_strict_json` rejecting floats/NaN/dup keys/oversized ints, structured `AletheiaError` -> `RC=2` zero tracebacks):
  - `evaluate_reactivation_policy(...)`: exact `Fraction` comparison returning `RETIRE_AND_RESPAWN`, `PRE_IDLE_COMPACT`, or `KEEP_WARM`, exact rational savings (`num/den`), and exact crossover threshold `L*`.
  - `audit_context_hygiene(*, board_path=None, workers_path=None, max_board_lines=12, max_board_chars=2000, cold_context_tokens=150000, cache_ttl_seconds=300, max_compactions=5)`: deterministic `CS-15` scanner returning structured JSON (`schema: "aletheia.context_hygiene.v1"`, `status: "CLEAN" | "WARNING" | "ALERT"`, findings list, exact rational totals/ratios).
  - `run_context_hygiene_demo()` and `run_context_hygiene_self_test()` (including negative must-fail R1/R3/R5 controls!).
- Wire additive subcommand `aletheia context-hygiene [--demo | --self-test | --board <jsonl> | --workers <json>] [--max-board-lines N] [--max-board-chars N] [--cold-context-tokens N] [--cache-ttl-seconds N] [--max-compactions N] [--fail-on-warning] [--json]` into `aletheia/cli.py` (do NOT break `aletheia diagnose`'s 12-pattern contract or any existing CLI tests!).
- Update `aletheia/scaffold.py` so `aletheia init` templates embed the external-file-in-place & retire/respawn discipline into generated workspaces (keeping all existing `init` tests passing!).

### C. Deep Persistence Across ALL Prompts, Bundled Plugin, & ALL 6 Adapters
Add crisp, consistent, zero-bloat Context-Lifecycle & Cold-Cache Hygiene (`CS-15`) directives to:
- `AGENTS.md` (repo root) and `README.md` (brief pointer to `aletheia context-hygiene` & `CONTEXT_LIFECYCLE_AND_CACHE_HYGIENE.md`; keep `twin_contract.json` lines intact).
- `.agents/plugins/aletheia-research/rules/AGENTS.md`, `.agents/plugins/aletheia-research/skills/aletheia-research/SKILL.md`, `.agents/plugins/aletheia-research/skills/aletheia-research/references/QUICK_REFERENCE.md`.
- `prompts/coordinator.md`, `prompts/portal-keeper.md`, `prompts/domain-probe.md`, `prompts/synthesizer.md`, `prompts/verifier-tomography.md`, `prompts/peer-weaver.md`, `prompts/single-agent-loop.md`.
- `adapters/antigravity/README.md`, `adapters/claude-code/CLAUDE.md`, `adapters/claude-code/commands/aletheia.md`, `adapters/codex/AGENTS.md`, `adapters/cursor/.cursor/rules/aletheia-research.mdc`, `adapters/gemini-cli/GEMINI.md`, `adapters/generic-llm/SYSTEM_PROMPT.md`, `adapters/generic-llm/SINGLE_AGENT_LOOP.md`.

### D. Comprehensive R5 Tests (`tests/test_context_hygiene_r5.py`) & Verification Gates
- Add `tests/test_context_hygiene_r5.py` covering exact `Fraction` dominance & crossover edge cases, inline-bloat / cold-cache / compaction-churn detection, R1/R2/R3/R5 must-fail fixtures (symlinks, FIFO non-blocking, oversized files, malformed JSON, float/bool traps, invalid thresholds), CLI exit codes (`0`/`2`), and `3× -I` parity.
- Verify ALL gates pass cleanly (`0` failures):
  1. Full existing + new test suite across `3× -I`: `python3 -I -B tests/run_all.py`, `python3 -I -O -B tests/run_all.py`, `python3 -I -B -W error tests/run_all.py` (NOTE: run `tests/test_context_hygiene_r5.py` standalone AND full `tests/run_all.py`!).
  2. `python3 -I -B -m aletheia context-hygiene --self-test --json` (bit-identical across `-I -B`, `-I -O -B`, `-I -B -W error`).
  3. `aletheia mutate aletheia/context_hygiene.py --work-root . --add-cwd --max-mutants 0 --workers 4 --timeout 30 --test-cmd "python3 -B -m unittest tests/test_context_hygiene_r5.py"` -> **`100.0%` KILLED (`0` survived)** (both default and `--guards require_ok`), plus whole-file AST `BoolOp` `100%` killed!
  4. `python3 -B -m aletheia audit-check . --strict-ancestors --safety-scan --strict-unseeded` -> `PASS` (`0` leaks, `0` bare `assert`s, `0` CRLF, `0` `.pyc`).
  5. `git merge-tree --write-tree origin/main HEAD` -> `RC=0` (and verify zero overlap with open PRs `#124`, `#109`, `#107`, `#96`).
  6. Commit with `git commit -s` (`feat(context-hygiene): encode CS-15 ephemeral lifecycle, cold-cache guard & external-file discipline across CLI, prompts, and all adapters`).
