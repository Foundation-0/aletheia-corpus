You are checking PR eligibility, contribution rules, existing forks, and Erdős problem presence across THREE upstream repositories (strictly read-only — DO NOT create forks or PRs yet!).

Repositories:
1. `lsernau/abc-lean`
2. `google-deepmind/formal-conjectures`
3. `facebookresearch/atlas-lean`

Run clean `gh api` / `gh pr list` / `gh repo list` queries to check:
1. For ALL THREE repos: `archived`, `disabled`, `default_branch`, `license.spdx_id`, `allow_forking`, `open_issues_count`, recent open/merged external PRs (count & examples), and `CONTRIBUTING.md` (if present — exact requirements like CLA, Lean toolchain, formatting, AI-disclosure policy, license/submission terms!).
2. Specifically for `facebookresearch/atlas-lean`:
   - Inspect `LICENSE` and `CONTRIBUTING.md` carefully: does `atlas-lean` accept external PRs? Does submitting a PR require Meta's CLA? What Lean toolchain (`lean-toolchain`) does it use? Does it have files for Erdős problems `#936`, `#977`, `#367`, `#935`, `#373`, `#393`, `#208` (check repo tree / search via `gh api`)? Are any of them already solved in open or merged PRs?
3. Specifically for `google-deepmind/formal-conjectures`:
   - Check if ANY open or recently merged PR touches `936.lean`, `977.lean`, `367.lean`, `935.lean`, `373.lean`, `393.lean`, `208.lean`, or `Abc`!
   - Check `CONTRIBUTING.md` (Google CLA, `category` attribute requirements, `@[category research solved]` vs `of_abc` variants, etc.).
4. Check if user `ahrazzle` ALREADY has forks of `abc-lean`, `formal-conjectures`, or `atlas-lean` (`gh repo list ahrazzle --fork --limit 50 --json name,parent`).

Write TWO files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/`:
- `UPSTREAM_PR_ELIGIBILITY_REPORT.md` (full details)
- `UPSTREAM_PR_ELIGIBILITY_SUMMARY.md` (STRICTLY `<=28` lines concise table with eligibility, toolchain, CLA/policy, collision check, and exact fork/branch readiness for all 3 repos!).
