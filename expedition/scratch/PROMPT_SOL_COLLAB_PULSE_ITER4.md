# Task: 12h Math Collaborator Portals Pulse — Iteration 4 (`1337isnot1337/*` & `mgpai22/*`)

## Objective
Run Iteration 4 of the scheduled 12h Math Collaborator Portals Pulse (`SOP-9/10/18/19/23`, `K-11`, `$0` spend, `H4` non-Claude, `PRIV=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `THIRD_PARTY_PRS=0`).

## Constraints
- **DO NOT edit any files inside `$HOME/Projects/expedition/cartography/`** (concurrent `@kaizen-core` owns those files). Write ALL outputs inside `$HOME/Projects/expedition/scratch/collab_pulse_iter4/` and the compact receipt at `$HOME/Projects/expedition/scratch/collab_pulse_iter4_receipt.txt`.
- Clone any needed repos ONLY under `$HOME/.cache/aletheia-work/collab-pulse-iter4/` via HTTPS and `rm -rf $HOME/.cache/aletheia-work/collab-pulse-iter4` before exiting (`CLEANUP_OK=YES`).
- **DO NOT open any GitHub PRs or issues on `1337isnot1337/*` or `mgpai22/*` during this scan** (`THIRD_PARTY_PRS=0`); log concrete contribution candidates locally.

## Exact Execution Steps
1. Read `$HOME/Projects/expedition/cartography/collaborator_portals_state.json` to establish the Iteration-3 baseline (known repos, SHAs, branches, open PRs, and PR comments for `1337isnot1337` and `mgpai22`).
2. Live GitHub enumeration via `gh api` (`--paginate`, public `isPrivate==false` only):
   - Enumerate ALL public repos, non-`main` branches, open PRs, recent commits since the Iteration-3 baseline, and any new maintainer replies/reviews on our PRs across BOTH `1337isnot1337/*` and `mgpai22/*` (including `1337isnot1337/alpoge-lean-deobfuscated`, `1337isnot1337/solved-conjectures`, `mgpai22/math`, and any newly created repos).
3. For EVERY newly pushed solve, repo, branch, commit, or maintainer reply since Iteration 3:
   - Perform `K-11` anti-skim full-text read of the actual Lean/Python/LaTeX/Markdown proof files (not just commit titles or READMEs!).
   - Distill any new mathematical mechanisms to bare operators (`Stage A -> Stage B`, `0` vocabulary smuggling) and run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "<slug>" --text "<bare operators>" --json` against `epistemic_rag.sqlite`.
   - If a concrete new theorem/obstruction/bug appears, run a quick standalone `3x -I/-O/-W` exact-$\mathbb{Q}/\mathbb{Z}$ check (`0` bare `assert`s, `<100 MiB` RSS).
4. Write:
   - `$HOME/Projects/expedition/scratch/collab_pulse_iter4/UPDATED_STATE_PROPOSAL.json` (drop-in updated `collaborator_portals_state.json` for `@kaizen-core` to merge),
   - `$HOME/Projects/expedition/scratch/collab_pulse_iter4/COLLAB_PULSE_ITER4_REPORT.md` (exact diff table, maintainer replies on our PRs, `SOP-19` interposition hits/obstructions, and ranked `SOP-23` contribution / convergence opportunities),
   - `$HOME/Projects/expedition/scratch/collab_pulse_iter4_receipt.txt` (`<=25` lines):
     `PULSE=COLLAB_ITER4`
     `USERS=1337isnot1337,mgpai22`
     `NEW_REPOS=...`
     `NEW_COMMITS_OR_SOLVES=...`
     `NEW_NON_MAIN_BRANCHES=...`
     `NEW_PR_REPLIES=...`
     `K11_FULL_READS=...`
     `INTERPOSE_TOP_HITS=...`
     `ACTIONABLE_1337_GUIDANCE=...`
     `MGPAI22_CANDIDATES_HOLD=...`
     `STAGE1_CHECK_3X_I=PASS/NA`
     `REPORT_PATH=~/Projects/expedition/scratch/collab_pulse_iter4/COLLAB_PULSE_ITER4_REPORT.md`
     `STATE_PROPOSAL=~/Projects/expedition/scratch/collab_pulse_iter4/UPDATED_STATE_PROPOSAL.json`
     `BARE_ASSERTS=0`
     `LAKE_BUILDS=0`
     `GPU_RUNS=0`
     `SPEND_USD=0`
     `THIRD_PARTY_PRS=0`
     `CLEANUP_OK=YES`
