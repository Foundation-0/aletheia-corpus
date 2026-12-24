# LPI-193 Fast Ops: Bump Hermes Limit + Log LPI-193 & LPI-140 + Ensure 1337isnot1337 Forks & Solved-Conjectures PR Checklist

Execute ALL 4 bounded steps below cleanly in one pass and write a concise `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_LPI193_OPS.md`.

## Step 1: Increase Hermes Per-Turn Run Limit (PI Directive LPI-193)
1. Inspect `hermes --help` and `hermes chat --help` (bounded output), `~/.hermes/config.yaml`, and `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (where `hermes` is invoked).
2. Find the exact setting/flag controlling Hermes's per-turn tool/iteration cap (e.g., `max_iterations` / `max_turns` / `agent.max_iterations`).
3. Create timestamped backups before editing (`~/.hermes/config.yaml.bak.lpi193` and if editing `ext_worker_run.py`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/ext_worker_run.py.bak`).
4. Raise Hermes's per-turn run limit cleanly (e.g. `200` iterations if currently `<=90`, or double/triple safely within Hermes's accepted range; also update `ext_worker_run.py` if it hardcodes a lower cap or passes a flag).
5. Verify syntax (`python3 -I -B -m py_compile` on `ext_worker_run.py`, YAML load check on `~/.hermes/config.yaml`) and run a fast non-destructive `hermes` CLI flag validation (`hermes chat --help` / config check — do NOT burn API tokens). Record old vs new values in the receipt.

## Step 2: Persist LPI-193 Across All 5 Ledgers + Log LPI-140 Iter-7
Update these files under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`:
1. `cartography/PI_INBOX.jsonl`: append 1 compact JSONL line for `LPI-193` (`2026-12-20T06:00:00Z`): DeepSeek v4.1 Flash CLI priority waterfall (`commandcode` #1 -> `opencode-go` #2 -> `hermes` #3 last to conserve Hermes catalog) + bump Hermes per-turn run limit + progressive DeepSeek v4.1 Flash Frontier Ceiling Ladder (Rung 1 `VP!=VNP 3-CNF->HC` + BSS `4/3`, escalating until empirical ceiling) + standing ongoing approval to post verified, `apros`-formatted, blinded-audited work to all `1337isnot1337/*` repos (`bsd-further`, `solved-conjectures`, `cops`).
2. `cartography/PI_IDEAS_LEDGER.md`: add `LPI-193` (`ALIVE`, active operators, links to Rung 1 & `1337isnot1337` standing PR pipeline).
3. `cartography/EXPERIMENTATION_QUEUE.md`: add `EXP-Q-LPI193-RUNG1` (`VP!=VNP` algebraic complexity Lean ceiling rung 1 on `commandcode/deepseek/deepseek-v4.1-flash`) AND keep open `WIP <= 25` (archive/close any already-shipped rows like `math0#287`–`#290` 1-for-1 if needed).
4. `verification/AUDIT_LOG.md`: append SHA-256 preregistration for `PROMPT_LPI193_RUNG1_VPVNP_LEAN.md` + `LPI-193` waterfall/standing-approval entry.
5. `cartography/MODEL_CAPABILITY_ATLAS.md`: document the `LPI-193` DeepSeek v4.1 Flash CLI priority waterfall (`commandcode` -> `opencode-go` -> `hermes`) and the progressive Frontier Ceiling Ladder table (Rung 0 `math0#289` PASS 135 thms; Rung 0.5 `math0#290` PASS 115 thms; Rung 1 IN_PROGRESS).
6. `cartography/frontier_portals.md`: append 1 concise line logging `LPI-140` watcher iter 7 (`scratch/portal_watch/LATEST_DELTA_SUMMARY.md`: 0 collisions; `formal-conjectures` 17 updated open PRs / 4 new; `atlas-lean` 1 merged `#61221`, 100 updated open PRs).

## Step 3: Ensure GitHub Forks & `fork` Remote Ready for 1337isnot1337 Repos
1. Check if `ahrazzle/bsd-further` and `ahrazzle/solved-conjectures` exist via `gh repo view ahrazzle/<name> --json nameWithOwner,isFork` (if missing, run `gh repo fork 1337isnot1337/<name> --clone=false`).
2. In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo`, ensure git remote `fork` points to `https://github.com/ahrazzle/bsd-further.git` (do NOT touch `.lake/` or checkout away from current branch unless clean; verify `git remote -v` and that branches `refactor/c15-small-polynomial-mass` and `refactor/tensor-rate-triangle-behrend` exist cleanly).

## Step 4: Inspect `1337isnot1337/solved-conjectures` PR Checklist & Issue `#1726`
1. Fetch `CONTRIBUTING.md` (or `README.md` PR instructions), `lean/lean-toolchain`, and `.github/workflows/*` filenames from `1337isnot1337/solved-conjectures` (via `gh api` or shallow clone in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/repo` if already cloned — check first!).
2. Check exact file path & statement of `Conjectures/FastJohnsonLindenstrauss.lean` and Issue `#1726` so we know the exact CI & formatting rules for porting `math0#290` to `1337isnot1337/solved-conjectures`.

Write the final `<=30L` summary to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_LPI193_OPS.md` with exact old->new Hermes config values, ledger WIP count, fork status, and `solved-conjectures` PR rules.
