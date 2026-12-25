# Housekeeping Wave B: `solved_conjectured_1337` Fast-JL Lemmas (`5b4563d3`) Salvage & `math0` `[gone]` Branch Cleanup

CPU-only (`CUDA_VISIBLE_DEVICES=""`, ZERO GPU, ZERO `rm -rf`, ZERO touching `chabi/`).
If running ANY Lean build (`lake build` / `leanchecker --fresh`), MUST run MAX 1 Lean build solo wrapped in:
`python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 12 --timeout-seconds 420 -- <cmd>`

## Mandatory Reads First
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/STRANDED_AND_LLAMACPP_AUDIT_RECEIPT.md`

## Task 1 — Salvage Fast-JL Lemmas (`five_step_grid_le_993`, `five_step_rat_wall`) from `solved_conjectured_1337/repo` (`5b4563d3`)
- Locate `solved_conjectured_1337/repo` (check under `[REDACTED_SECRET:unix_home_path]/Projects/expedition` and `[REDACTED_SECRET:unix_home_path]/Projects`).
- Inspect commit `5b4563d3` (`git show 5b4563d3 --stat` and locate exact declarations of `five_step_grid_le_993`, `five_step_rat_wall`, and any helper lemmas they depend on).
- Check BOTH `Foundation-0/math0` (`main` + open PRs via `gh pr list -R Foundation-0/math0 --state all --search "Fast JL OR five_step OR 290"`) AND `1337isnot1337/solved-conjectures` (`PR #2709` status via `gh pr view 2709 -R 1337isnot1337/solved-conjectures --json state,mergedAt,files`):
  - Confirm whether `five_step_grid_le_993` and `five_step_rat_wall` are genuinely absent from `Foundation-0/math0` `main` and open PRs.
  - Confirm ZERO `sorry`, ZERO `axiom`, ZERO `native_decide` in those lemmas!
- If genuinely absent from `Foundation-0/math0` and clean Lean 4:
  - Create a clean fresh worktree or clone of `Foundation-0/math0` in `/tmp/hk_math0_fastjl_work` (using `mktemp -d` or a clean fresh path — share `.lake` read-only or use `git worktree add` inside local `math0` checkout so Mathlib cache is reused cleanly without rebuilding Mathlib!).
  - **NOTE:** Reusing local `math0`'s existing `.lake` (via a new branch `feat/salvage-fastjl-five-step-lemmas` in a clean worktree or directly after checking `math0` `git status` is clean!) avoids a 20-minute Mathlib rebuild! Verify `git -C <math0_dir> status --short` first.
  - Add `five_step_grid_le_993` and `five_step_rat_wall` into the existing Fast-JL Lean file in `Foundation-0/math0` (check where `math0#290` landed!).
  - Compile & kernel-verify via `host_resource_guard.py --exec --pool lean --min-mem-gib 12 --timeout-seconds 420`:
    - `lake build <TargetModule>` (`RC=0`, `0` sorry, `0` warnings if clean)
    - `$HOME/.local/bin/leanchecker --fresh <TargetModule>` (`RC=0`!)
  - Push branch `feat/salvage-fastjl-five-step-lemmas` and open a clean `apros`-gated PR on `Foundation-0/math0` (`verify_apros_gate.py --dupes` exit 0 pre & post on live PR body; closing footnote `> Automated posting by agentic team with human oversight.`, ZERO `/home/` paths, ZERO internal IDs, ZERO model/CLI names).
  - Do NOT open a 3rd-party PR on `1337isnot1337/solved-conjectures` yet — just record whether `solved-conjectures#2709` is merged/open and whether a follow-up note/PR is warranted for Raz!

## Task 2 — Audit, Back Up, & Safely Prune `math0`'s `8` `[gone]` Local Branches (and Verify `fc_fast_push`)
- Locate local `math0` checkout (likely `[REDACTED_SECRET:unix_home_path]/Projects/math0` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`).
- Run `git fetch --prune origin` and list all local branches with `git branch -vv`.
- For EVERY local branch marked `[gone]` (and check `fc_fast_push` wherever it lives):
  1. **MANDATORY BACKUP FIRST:** Write EVERY `[gone]` branch name, commit SHA, subject, and `git diff --stat origin/main...<branch>` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/housekeeping_backups/math0_gone_branches_20261225.txt`, and for any branch where `git log origin/main..<branch>` is non-empty, check `gh pr list -R Foundation-0/math0 --state all --head <branch> --json number,state,mergedAt,title`!
  2. Classify each `[gone]` branch:
     - `MERGED_ANCESTOR` (`git merge-base --is-ancestor <branch> origin/main`): safe to delete with `git branch -d <branch>`.
     - `SQUASH_MERGED_VERIFIED` (`gh pr list --head <branch>` shows `state == MERGED` AND every changed file/lemma is confirmed present on `origin/main`!): save `git format-patch` backup under `housekeeping_backups/math0_gone_patches/<branch>/` first, THEN safely delete local tracking branch (`git branch -D <branch>` ONLY after `MERGED` PR + patch backup verified!).
     - `UNMERGED_UNIQUE`: DO NOT DELETE! Keep branch intact and report exact SHA + diff summary!
- Also verify `fc_fast_push` (`78373380`): confirm `google-deepmind/formal-conjectures#10793` and `Foundation-0/math0#190` supersede it 100%, back up its ref to `housekeeping_backups/fc_fast_push_ref.txt`, and note its exact path/status (do NOT delete `fc_fast_push` if it's in a 3rd-party repo checkout unless cleanly verified merged; report cleanly!).

## Deliverable
Write concise (`<=40L`) receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/HOUSEKEEPING_MATH0_RECEIPT.md` covering:
1. `5b4563d3` Fast-JL lemmas audit: exact Lean target, `lake build` + `leanchecker --fresh` RC=0 status, live `Foundation-0/math0` PR URL + `apros --dupes` exit 0 pre & post, and `1337isnot1337/solved-conjectures#2709` status.
2. Per-branch audit table for all `math0` `[gone]` branches (backup file SHA, PR merge status, deleted vs kept count, remaining `git branch -vv` cleanliness).
3. `fc_fast_push` verification summary.
