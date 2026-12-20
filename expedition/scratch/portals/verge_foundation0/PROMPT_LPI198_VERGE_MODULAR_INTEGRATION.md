# Task: LPI-198 — Modular `Foundation-0/verge` Integration as an Aletheia Tool/Protocol (+ `upstream_pr_preflight.py` PR-File Pagination Fix)

You are integrating `Foundation-0/verge` into the Aletheia Research plugin as a **first-class tool and protocol** while keeping `Foundation-0/verge` a **modularly independent repository** (ZERO vendoring, ZERO copying of `verge` source code into the plugin!).

## Hard Constraints
1. **DO NOT edit `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/rules/AGENTS.md`** (`23,981 B`, only 19 B headroom under `24,000 B`!). Put the full protocol in `references/` and concise pointers in `SKILL.md` and `QUICK_REFERENCE.md`.
2. **Modular independence**: `scripts/verge_run.py` must NEVER copy/vendor `verge` modules. It discovers an external checkout of `Foundation-0/verge` via `--verge-repo`, `$VERGE_REPO`, or standard local locations (`~/Projects/verge`, `~/Projects/expedition/scratch/portals/verge_foundation0/pr28_mathlib`, `~/Projects/expedition/scratch/portals/verge_foundation0/repo`), and fails closed with a clear message + `git clone https://github.com/Foundation-0/verge.git` instructions if absent.
3. **R4 Hygiene**: Stdlib-only Python, zero bare `assert`s, zero `float()` in exact checks, zero `/home/<user>` hardcoded paths (use `Path.home()` / `os.path.expanduser` / env vars), zero secrets. Pass `3× R4` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).
4. **Plugin integrity**: Back up any edited plugin files to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/verge_foundation0/backups_lpi198/` BEFORE editing, and finish with `agy plugin validate --strict` (must exit 0!).

## Context to Inspect First
- Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/verge_foundation0/RECEIPT_VERGE_EXCAVATION.md`
- Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/verge_foundation0/RECEIPT_VERGE_BSD_STRIKE_A.md`
- Inspect CLI flags/entry points of `pr28_mathlib` (`scratch/portals/verge_foundation0/pr28_mathlib`) and PR `#27` / `#26` layout in `scratch/portals/verge_foundation0/` so `verge_run.py` wraps the real entrypoints and flags accurately.
- Inspect `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/skills/aletheia-research/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/QUICK_REFERENCE.md` (check exact byte sizes and structure).

## Deliverables

### 1. New Protocol Reference: `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/references/VERGE_PROOF_VERIFICATION_PROTOCOL.md`
Write a crisp, operational reference covering:
- Architecture: `Foundation-0/verge` remains an independent repo (git-versioned on its own cadence); Aletheia invokes it via `scripts/verge_run.py`.
- Capabilities by module/branch:
  - `m3-motif-scanner` (PR `#28` + `feat/m3-mathlib-lake-env-and-exclude`): kernel-measured Lean 4 proof-DAG motif extraction with DI-1 admission gate, Mathlib/Lake support (`--use-lake-env`), `--exclude-paths`, and `--timeout`. Note edge case: files with zero eligible theorems currently fail `K_after must be positive` — guard/skip cleanly.
  - `m9-v2-axiom-pruning` (PR `#27`): kernel-checked transitive Lean axiom minimization (`P0..P4`, e.g., certified 84 axiom reductions + 11 axiom-free constants on `FastJL` in 45s).
  - `m13-lmi-lakatos` (PR `#26`): exact-rational polynomial/conic PSD lifting.
- Mandatory 4-Stage Verge Workflow on External/Internal Lean Repos:
  1. **Preflight & Anti-Collision** (`scripts/upstream_pr_preflight.py` with paginated PR files + `LPI-196` Claim-Issue-First).
  2. **Read-Only Kernel Scan** (run `verge_run.py motif-scan` / `axiom-prune` against a temporary read-only Lake wrapper or isolated worktree — NEVER dirtying warm `.lake/` caches!).
  3. **Source-Level Feasibility Gate** (kernel DAG node savings `ΔK` are a *candidate signal*, NOT proof of net-negative source lines/modules — always verify actual source refactor reduces lines/modules and passes `lake build`, `leanchecker --fresh`, and repo import checks before opening a claim issue or PR).
  4. **Blinded Cross-Family Audit & Upstream Contribution**.

### 2. New Modular Thin Wrapper: `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/verge_run.py`
- Executable Python 3 CLI (`chmod +x`), stdlib-only, R4-clean, zero hardcoded `/home/<user>`.
- Subcommands:
  - `status`: resolves `verge` checkout (honoring `--verge-repo` / `VERGE_REPO` / canonical paths), prints JSON or compact text with `repo_path`, `branch`, `head_sha`, `capabilities` (`m3_motif_scanner`, `m3_has_use_lake_env`, `m9_axiom_pruner`, `m13_lmi_lakatos`), exits 0 if found else 2 with clone instructions.
  - `motif-scan`: forwards cleanly to the detected `m3` scanner script with pass-through args (`--use-lake-env`, `--exclude-paths`, `--timeout`, etc.), verifying script existence before exec and propagating exit codes cleanly.
  - `axiom-prune`: forwards cleanly to the detected `m9` axiom-pruning entry point if present (else fails closed with clear branch/PR guidance).
  - `--self-test`: deterministic offline test (temp fake repo + missing-repo fail-closed `rc=2` check + capability detection check + live discovery check if a local checkout exists), passing all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with identical stdout SHA-256!

### 3. Concise Pointers in `SKILL.md` & `QUICK_REFERENCE.md` (NOT `AGENTS.md`!)
- Add a tight 2–4 line entry for `verge_run.py` + `references/VERGE_PROOF_VERIFICATION_PROTOCOL.md` in `SKILL.md` and `QUICK_REFERENCE.md`. Keep `SKILL.md` total size well under budget and verify `AGENTS.md` is UNCHANGED (`23,981 B`).

### 4. Pagination Fix in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/upstream_pr_preflight.py`
- `task-68937` discovered `gh pr view --json files` truncates at 100 files (e.g., `bsd-further#4` has 253 files!).
- Upgrade `upstream_pr_preflight.py` to fetch full paginated PR files via `gh api --paginate repos/<owner>/<repo>/pulls/<num>/files --jq '.[].filename'` (falling back gracefully only if needed, and preserving existing CLI/self-test contracts), add an offline unit test covering `>100` paginated files, and verify `3× R4 --self-test` PASS!

### 5. Ledger Correction for `LPI-198`
- Update the `LPI-198` entry in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (and append a clean `LPI-198-UPDATE` line to `cartography/PI_INBOX.jsonl` + verification entry to `verification/AUDIT_LOG.md`) so `LPI-198` accurately records PI's actual directive (modular `Foundation-0/verge` integration as an Aletheia tool/protocol while keeping `verge` an independent repo, + preflight pagination upgrade) and its verified completion receipts.

## Validation Commands (MUST ALL PASS)
1. `3× R4` on `verge_run.py --self-test` (`-I -B`, `-I -O -B`, `-I -B -W error`) + identical SHA-256.
2. Live `verge_run.py status --json` against our local `pr28_mathlib` checkout (exit 0, detects `m3_has_use_lake_env: true`).
3. `3× R4` on `scripts/upstream_pr_preflight.py --self-test`.
4. `agy plugin validate --strict` (must exit 0!) and `wc -c ~/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` (unchanged `23981`).

## Receipt
Write a concise `<=25`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/verge_foundation0/RECEIPT_LPI198_VERGE_INTEGRATION.md` with exact file paths, SHA-256s, `3× R4` hashes, `verge_run.py status --json` summary, and `agy plugin validate --strict` exit code.
