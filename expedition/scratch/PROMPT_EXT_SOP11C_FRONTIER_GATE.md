Implement Aletheia SOP-26 Systemic Fix (`SOP-11c` / `K-14` — Frontier-Only Gemini Discipline & Mechanical Rote-Work Outsource Gate) inside `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/` and record the PI directive in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.

### Root Cause Being Eliminated Permanently
11 frontier Gemini subagents (`invoke_subagent(TypeName="self", Model="inherit")`) were spawned for rote packaging, form-sheet generation, branch pruning, PR review nits, and YAML/README/workflow boilerplate — wasting frontier scientific intelligence on mechanical tasks that free/unlimited external CLIs (`devin` `swe-2-1`, `muse` `muse-ember-1.1`, `opencode` `subq-savant-1.4-free` / `muse-ember-1.1-free`, `hermes` `tencent/hy4-flash:free`) handle via `scripts/ext_worker_run.py` at zero Gemini token cost. Existing `hooks.json` guarded `run_command`/`read_file` but had NO `PreToolUse` guard on `invoke_subagent` or `swarm` `add`, and `epistemic_health_check.py` had no `K-14` check.

### Exact Implementation Deliverables (ALL Mandatory)
1. **New Deterministic `PreToolUse` Hook: `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/hooks/frontier_routing_pre.py`**
   - Follow the exact conventions of `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/hooks/deterministic_safety_pre.py` (read it first!): stdlib-only, `#!/usr/bin/env python3`, LF-only, zero bare `assert`s (use `if not ...: raise RuntimeError(...)`), zero literal `/home/<user>` paths, ALWAYS emit explicit JSON decision (`{"decision": "allow"}` or `{"decision": "deny", "reason": "..."}` — NEVER `{}`), fail-open on unexpected errors.
   - Intercept `invoke_subagent` AND `swarm` (`action == "add"`):
     - Ignore non-frontier spawns (`Model` in `{"flash", "flash_lite"}` or `TypeName == "image-generator"`, or `swarm` `model` explicitly set to non-frontier/hydrogen/external, or `name` in `{"kaizen-core"}`).
     - When `invoke_subagent` uses `Model` omitted / `"inherit"` / `"pro"` (or `swarm` `add` omits `model` or specifies a frontier Gemini model like `neon`/`carbon`/`pro`):
       - Classify `Role` + `Prompt` (or `name` + `brief`) using transparent deterministic regexes:
         - **Explicit Frontier Override Tag:** If `[FRONTIER_SCIENCE]` or `[FRONTIER_DISCOVERY]` is present -> `allow` immediately.
         - **Rote / Mechanical Ops Signals:** packaging/Palomar form sheets/submission prep (`palomar.*packag`, `package\s+pq-`, `form\s+sheet`, `copy-paste`, `backport`, `sha\s+check`, `pr\s+review\s+fix`, `review\s+changes`, `file\s+(an?\s+)?issue`, `open\s+pr`, `port\s+to\s+module`, `module\s+port`, `boilerplate`, `readme`, `formalization\.yaml`, `comparator\.json`, `sync\s+files`, `move\s+files`, `organize\s+folder`, `rename`, `workflow`, `preflight\s+ci`, `audit\s+fix`, `erratum\s+fix`, `conflict\s+fix`, `upload\s+pdf`, `text\s+files`).
         - **Frontier Science / Discovery Signals:** `novel\s+theorem`, `open\s+conjecture`, `open\s+problem`, `discover`, `falsif`, `counterexample`, `sop-27`, `layer\s+peel`, `cross-domain\s+braid`, `obstruction\s+theorem`, `new\s+lower\s+bound`, `novel\s+proof`, `architecture\s+design`, `physical\s+mechanism`, `spectral\s+gap\s+discovery`, `kaizen-core`, `frontier\s+science`.
       - **Decision Rule:** If `rote_hits >= 1` AND `frontier_hits == 0` (OR `rote_hits >= 2` and `Role`/`name` itself matches rote ops like `PACKAGE|FORM|PR.*FIX|SHA-CHECK|ISSUE|SYNC|BACKPORT|UPLOAD|ERRATUM|CONFLICT`): emit **`decision: "deny"`** with a concise, actionable reason naming the matched rote trigger(s) and giving the exact 1-line `scripts/ext_worker_run.py` replacement command using free external CLIs (`devin --model swe-2-1`, `muse --model muse-ember-1.1`, `opencode --model opencode/muse-ember-1.1-free`, `hermes --model tencent/hy4-flash:free`), plus noting `[FRONTIER_SCIENCE]` if genuinely novel science.
       - Otherwise emit `{"decision": "allow"}`.
   - Include a thorough `--selftest` CLI mode testing >=10 realistic cases (Palomar package prep -> DENIED, PR review fix -> DENIED, SHA check -> DENIED, file issue -> DENIED, novel conjecture + counterexample discovery -> ALLOWED, SOP-27 layer-peeling discovery -> ALLOWED, `[FRONTIER_SCIENCE]` tag -> ALLOWED, `Model="flash_lite"` -> ALLOWED, `swarm add` `kaizen-core` -> ALLOWED, `swarm add` rote README formatter -> DENIED, malformed JSON -> fail-open ALLOWED).
   - `chmod +x` the file and verify `3x -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) `--selftest` all exit `0`!

2. **Wire Hook into `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/hooks.json`:**
   - Add an enabled block `"aletheia-frontier-routing-guard"` with `PreToolUse` matcher `"invoke_subagent|swarm"` running `"python3 -I -B ./hooks/frontier_routing_pre.py"` (`timeout: 5`). Validate JSON syntax strictly.

3. **Add `rote_packaging` / `mechanical_ops` Task Route in `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py`:**
   - Read the task definitions in `select_pareto_model.py` first. Add `rote_packaging` and `mechanical_ops` (aliasing to fast/free P1 external coding peers: `devin/swe-2-1`, `muse/ember-1.1`, `opencode/subq-savant-1.4-free`, `hermes/hy4-flash-free`, explicitly excluding P2/frontier models). Run `select_pareto_model.py --selftest` and `--task rote_packaging --count 3` across `3x -I`!

4. **Add `K-14` (`frontier_routing_discipline`) Audit Check in `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py`:**
   - Read `epistemic_health_check.py` around `K-12`/`K-13` first. Add `K-14`: verifies that (a) `hooks/frontier_routing_pre.py` exists and is wired & enabled in `hooks.json` matching `invoke_subagent|swarm`, and (b) `scripts/select_pareto_model.py` supports `rote_packaging` routing. Verify `epistemic_health_check.py` exits `0` (`HEALTHY`, `0` alerts)!

5. **Codify `SOP-11c` in `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` + Reference Doc:**
   - Create `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/skills/aletheia-research/references/FRONTIER_ROUTING_GATE_SOP11C.md` documenting the Frontier-Only Gemini Discipline, rote-vs-frontier taxonomy, exact `ext_worker_run.py` free-CLI recipes (`devin swe-2-1`, `muse muse-ember-1.1`, `opencode`, `hermes`), the `hooks/frontier_routing_pre.py` gate, and `K-14`.
   - Edit `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` to add a crisp `SOP-11c` sentence inside Rule 11 (**CRITICAL HARD CONSTRAINT:** `AGENTS.md` is currently `23,909 B` — you MUST tighten a couple redundant words elsewhere in `AGENTS.md` WITHOUT deleting any rule/SOP/ban so final `wc -c AGENTS.md` stays **STRICTLY `< 24,000` bytes**!). Also check `SKILL.md` stays `< 24,000` bytes.

6. **Log PI Directive & Systemic Fix in Expedition Ledgers (`SOP-12` + `SOP-26`):**
   - Append a new entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (`kind: "sop26_systemic_fix"`, concise JSON line).
   - Add **`LPI-84` (Frontier-Only Gemini Discipline — `SOP-11c` / `K-14`)** and update **`LPI-83`** (noting `#1` & `#2` submitted, 2-submission Palomar concurrency cap, 1-paragraph `Notes`, dedicated `palomar-submissions/` folder, and return to frontier science once `#5-#7` wrap up) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`.
   - Append a crisp entry in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/KAIZEN_CHANGELOG.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.

7. **Full End-to-End Verification Gate (Zero Shortcuts):**
   - Run `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` on `hooks/frontier_routing_pre.py --selftest`, `hooks/deterministic_safety_pre.py --selftest` (if supported), and `scripts/select_pareto_model.py --selftest`.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py`.
   - Verify `wc -c [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` `< 24000`.
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan --include-host-hygiene [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/hooks/frontier_routing_pre.py` (0 findings, 0 bare asserts, 0 home paths).
   - Run `agy plugin validate --strict [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research` (must PASS!).
   - Return a concise receipt (<=15 lines) with exact byte count of `AGENTS.md`, selftest counts, `epistemic_health_check` status, and `agy plugin validate` status.
