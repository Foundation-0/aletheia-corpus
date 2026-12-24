# Task: Quick GitHub Status Check for `Foundation-0/math0`, `lsernau/abc-lean`, and `facebookresearch/atlas-lean`

Run fast read-only `gh` commands (do NOT modify anything!) and write a concise `<=25 line` report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LPI153_UNIVERSAL_LAW/GH_PR_STATUS_CHECK.md`

Check:
1. `Foundation-0/math0`:
   - Current open issues (specifically find the clean Breakthrough Tracking issue number & title, plus Erdős tracking issue number).
   - Open PRs (`gh pr list -R Foundation-0/math0 --state open --limit 15`) and latest 5 commits on `main` (`git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 status -sb && git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 log -5 --oneline`).
   - Quick file listing of `[REDACTED_SECRET:unix_home_path]/Projects/math0/site/` (`find [REDACTED_SECRET:unix_home_path]/Projects/math0/site -maxdepth 3`).
2. `lsernau/abc-lean`:
   - Check if `ahrazzle` has any open/closed PRs on `lsernau/abc-lean` (`gh pr list -R lsernau/abc-lean --state all --limit 15`), and check if PRs are enabled / repo default branch & latest commit SHA on `main`.
3. `facebookresearch/atlas-lean`:
   - Check any PRs by `ahrazzle` (`gh pr list -R facebookresearch/atlas-lean --author ahrazzle --state all --limit 10`) and any PRs mentioning `977` (`gh pr list -R facebookresearch/atlas-lean --search "977" --state all --limit 10`).

Keep `GH_PR_STATUS_CHECK.md` strictly `<=25 lines`, dense, factual, zero fluff.
