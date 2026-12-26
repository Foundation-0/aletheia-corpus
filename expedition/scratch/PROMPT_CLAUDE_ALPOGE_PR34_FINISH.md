FINISH & SHIP PASS inside CWD `$HOME/.cache/aletheia-work/alpoge_pr34` (`1337isnot1337/alpoge-lean-deobfuscated` Solo PR #34).

Your prior pass already made edits to `Guides/ClassGroupsAndFields.md`!
1. Run `git status` and `git diff --stat` to inspect the existing changes in `Guides/ClassGroupsAndFields.md`.
2. Finish any remaining edits if needed, and verify EVERY cited theorem/definition name and file path in `Guides/ClassGroupsAndFields.md` exists verbatim in the Lean sources on `main` (NO local `lake build`!). Confirm zero overlap with open PR #549 (`Guides/MordellPlaneCurves.md`) and zero overlap with any other open PR (`gh pr list --repo 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 30`).
3. Verify zero internal IDs, zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero AI/model/vendor names, zero `Co-Authored-By` trailers.
4. Create a clean branch `docs/class-groups-and-fields-guide`, set `git config user.name "Ahraz Arifuddin"`, commit your changes, push with `git push -q -u fork docs/class-groups-and-fields-guide`, and open the PR against `1337isnot1337/alpoge-lean-deobfuscated` `main` via `gh pr create --repo 1337isnot1337/alpoge-lean-deobfuscated --head ahrazzle:docs/class-groups-and-fields-guide --base main --title "..." --body-file - <<'EOF'` in crisp, direct mathematical prose.
5. Write receipt (`<= 12` lines, ZERO host paths) to `$HOME/Projects/expedition/scratch/alpoge_pr34_receipt.txt`:
   `PR_URL=...`, `COMMIT_SHA=...`, `TARGET_GUIDE=Guides/ClassGroupsAndFields.md`, `DIFF_STAT=...`, `OVERLAP_CHECK=NONE`, `VERDICT=PASS`.
