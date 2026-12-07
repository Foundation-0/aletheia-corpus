# Brief: upstream-pr-stage-w1

Role: Zero-drop upstream contribution packager (`SOP-23` / `CS-32`, `$0.00` spend, local patch staging ONLY — NEVER push to external repos or open external GitHub PRs/issues directly!).

## Context & Required Skills
- Read `$HOME/.agents/skills/apros/SKILL.md` + `$HOME/.agents/skills/apros/references/source-examples.md` (`SOP-24` mandatory on ALL drafted PR/issue prose!).
- Inspect the top external-repo rows in `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` (`rg -n`, `<=120L` slices) PLUS the 2 brand-new leads in `$HOME/Projects/expedition/scratch/PLATO_ADJACENT_PORTALS_REPORT.md`:
  1. **`kindelia` / `HigherOrderCO` repos** (check exact findings/status in `UPSTREAM_PR_QUEUE.md`: archived vs active, exact verified bugs/fixes/formalizations!)
  2. **`lean-stochastic-thermodynamics`** (MIT, Lean `4.36.0`, `GAP.md` `G1..G8` from our Wave-A `RP-1` blinded-PASS work!)
  3. **`lamm-mit/ByTheirOwnMaking`** (`valid_pos==0` `-0:` slice bug from `2611` portal!)
  4. **`open-agent-infra/RSInfer`** (`checks.py` tuple/alias bypasses from `2612.05815v1` portal!)

## Tasks
1. For each of the 4 targets above:
   - Check live GitHub repo metadata via `gh repo view <owner>/<repo> --json isPrivate,isArchived,licenseInfo,defaultBranchRef` and check `CONTRIBUTING.md` + open PRs/issues (`gh pr list`, `gh issue list`) so we NEVER duplicate an existing PR or open a PR on an archived repo!
   - Append `lamm-mit/ByTheirOwnMaking` and `open-agent-infra/RSInfer` cleanly to `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` (if not already present).
2. For every ACTIVE, non-archived, non-duplicate verified bug/improvement among the 4 targets:
   - Clone shallow into `$HOME/Projects/expedition/worktrees/upstream_<repo>/` (or inspect existing local checkout).
   - Reproduce the exact bug or gap cleanly with a minimal failing test BEFORE fixing (or verify the Lean `4.36.0` gap proof with `lake build -j2` + `leanchecker --fresh` for `lean-stochastic-thermodynamics` if feasible within light RAM!).
   - Produce a surgical, minimal `git diff` patch saved to `$HOME/Projects/expedition/scratch/upstream_prs_w1/<repo>.patch` with regression test passing `3x -I -B` / `-I -O -B` / `-I -B -W error`.
   - Draft a crisp, authentic `apros`-voiced PR/issue title & body (`0` internal IDs, `0` host paths, `0` secrets, honest scope) saved to `$HOME/Projects/expedition/scratch/upstream_prs_w1/<repo>_PR_DRAFT.md`.
3. Run `audit-check --safety-scan` on all patches and drafts (`0` leaks/internal IDs/secrets).
4. Write a concise master index (repo, archived/active, license, duplicate check, patch SHA-256, test verdict, PI-sign-off checklist) to:
   `$HOME/Projects/expedition/scratch/UPSTREAM_PR_W1_RECEIPT.md`

## Constraints
- **NEVER `git push`, `gh pr create`, or `gh issue create`** on third-party repos! Local staging + verification ONLY (blinded audit + PI sign-off required before external submits per `SOP-23`).
- Stay `<350K` context (`rg -n`, `<=120L` slices); keep `MemAvailable` safe (`-j2` max if any Lean build).
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with receipt path, SHA-256, count of staged patches/drafts & exact repos) + `swarm_wait`.
