# Brief: Upstream Peer PR & Issue Preparation for mbzuai-oryx/LoopedWSP (MIT)

STRICT CONSTRAINTS:
- Strict H4 compliance: ZERO Claude references. No local CUDA (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` for all Python runs).
- Do NOT run `git push`, `gh pr create`, or `gh issue create`. Prepare the verified branch, tests, diffs, and `apros`-gated markdown files locally for coordinator inspection and shipping.
- Do NOT touch `training_study/` (upstream open PR #1 touches `training_study/`).
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting `PR_BODY.md` and `ISSUE_PARABOLIC_FP32.md`.

WORKSPACE:
- Source excavation report & cloned repo:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_looped_wsp/FINDINGS.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_looped_wsp/EXCAVATION_REPORT.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_looped_wsp/LOOPED_WSP_WHY_PEEL.md`
  - Clean source checkout: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_looped_wsp/repo`
- Target staging directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/upstream_prs/LoopedWSP`
  - Clone fresh from `https://github.com/mbzuai-oryx/LoopedWSP.git` (or copy cleanly from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_looped_wsp/repo` and verify `origin/main` is up to date & check open PRs/issues via `gh` with `--jq`).
  - Create clean branch `fix/cli-guards-and-sparse-flops`.

TASKS:
1. Check `CONTRIBUTING.md`, recent commits, and existing open PRs/issues on `mbzuai-oryx/LoopedWSP` (confirm zero overlap with PR #1). Match the repo's exact code style and test conventions (`test_run.py`).
2. Implement clean, minimal, surgical fixes (no bloat, no unrelated refactors):
   a. `looped.py` (around line 98): guard empty `satlib` / empty task string gracefully with a clear error or empty-input handling instead of crashing with an opaque `ValueError`.
   b. `looped.py` (around line 165): fix `--backend torch32` on CPU (do not crash in CPU SDPA / missing CUDA assumptions; handle CPU execution cleanly or match existing backend semantics).
   c. `run_grid.py` (around line 39): fix `n=129` (or out-of-range grid size) `IndexError` with an explicit bounds/capacity guard matching the program's encoding limit.
   d. `flops.py`: add exact sparse-FLOPs reporting (counting nonzero operations for sparse matrices like `chess_v16` where dense counting overcounts by ~2,382x and triggers the 5e15 cap at R=100k) while preserving full backward compatibility for existing dense FLOPs output/API! Check carefully how `flops.py` is called across the repo before editing.
3. Add a compact, deterministic CPU regression test file (e.g. `tests/test_cli_guards_and_flops.py` or matching existing test layout) verifying all 4 fixes plus existing `test_run.py`!
   - Run all tests in 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s in our added test/script code or use `unittest`/`pytest` standard assertions if repo uses pytest — check repo style and keep zero bare `assert`s where R4 requires, e.g. `unittest.TestCase` `assertEqual`/`assertRaises`!).
   - Verify with `$HOME/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES=""`).
4. Draft two external markdown files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/upstream_prs/LoopedWSP_docs/`:
   - `PR_BODY.md`: crisp, plain-language, evidence-led PR description (before/after repro table, exact test counts, zero em-dashes, zero hype/flattery/openers, zero internal IDs like `LPI-*`/`SOP-*`/`Portal *`/`EXP-*`, zero `[REDACTED_SECRET:unix_home_path]` host paths, ending with `> Automated posting by agentic team with human oversight.`).
   - `ISSUE_PARABOLIC_FP32.md`: crisp engineering issue reporting the exact `maze.npz` FP32 parabolic lifting `(r, c, r^2 + c^2)` precision collapse (`s=1388` first tie, `s=1648` 4-way zero tie, `s=2049` sign flip `target_w=0.0000`) with a minimal 10-line CPU reproduction script and a concise note on relative/centered coordinates as a fix (same `apros` discipline + footnote).
5. Run fail-closed prose gate on BOTH files:
   `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes <file>` -> MUST exit 0 on both!
   Verify zero `/home/`, zero internal IDs, clean `git diff`, clean `git status` (only intended files committed on `fix/cli-guards-and-sparse-flops`).
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/upstream_prs/LoopedWSP_docs/FINDINGS.md` (`<=25L`) with commit SHA, `git diff --stat`, exact test results, gate RC=0 receipts, and file SHA-256 hashes.
