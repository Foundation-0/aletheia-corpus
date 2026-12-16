Task: File a concise, polite, high-signal GitHub Bug Issue (NOT a PR, because the repository currently has no `LICENSE` file!) on `basetenlabs/rl-rollouts` reporting the TWO verified bugs in `publish_checkpoint.py` confirmed in `$HOME/Projects/expedition/scratch/baseten_rl_rollouts_pr_receipt.txt` and `$HOME/Projects/expedition/scratch/ext_codex_baseten_rl_rollouts_pr.log`.

## Strict Rules (Third-Party Repo SOP-23 + Copyright Hygiene)
1. Read `$HOME/.agents/skills/apros/SKILL.md` for our concise, direct technical prose style.
2. Inspect the relevant sections of `$HOME/Projects/expedition/scratch/ext_codex_baseten_rl_rollouts_pr.log` (or `PORTAL690_EXCAVATION.md`) to get the EXACT line numbers, function names, and minimal reproduction details for BOTH verified bugs:
   - Bug 1 (`YES_SWAPPED_SHARD_MAP`): key-set-only comparison silently passing swapped shard mappings (e.g. `{a: S1, b: S2}` vs `{a: S2, b: S1}`) into delta encoding.
   - Bug 2 (`YES_MISSING_CHANGED_TENSOR`): delta verification missing `new_dir=args.new` / changed-tensor check.
3. Confirm via `gh issue list --repo basetenlabs/rl-rollouts --state all --limit 20` that NO existing issue already reports these two bugs.
4. DO NOT copy large chunks of repo source code into the issue; describe the exact line references, minimal reproduction scenario, expected vs actual behavior, and politely mention that we have a clean minimal patch + regression test ready to submit as a PR if/when a license is added to the repository.
5. Hygiene: ZERO internal IDs (`Portal 690`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-*`), ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO AI/model/vendor mentions.
6. File the issue cleanly via `gh issue create --repo basetenlabs/rl-rollouts --title "..." --body-file - <<'EOF'`.
7. Write a compact receipt (`<= 10` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/baseten_rl_rollouts_issue_receipt.txt`:
   `REPO=basetenlabs/rl-rollouts`, `ISSUE_URL=...`, `BUG1_REPORTED=YES`, `BUG2_REPORTED=YES`, `LICENSE_NOTED=YES`, `VERDICT=PASS`.
