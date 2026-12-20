# Task: Fetch Full Review Feedback & Repo Context for Our 3 PRs on `facebookresearch/atlas-lean`

You are a fast scout worker. Collect complete, exact review data for all PRs authored by `ahrazzle` on `facebookresearch/atlas-lean` and inspect local `atlas-lean` clones/toolchains so 3 main fixer models (`mistral-5-0-flash`, `claude-opus-5-5`, `gpt-6.3-astra`) can address every review comment cleanly.

## Output Directory
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/`

## Steps
1. Run `gh pr list --repo facebookresearch/atlas-lean --author ahrazzle --state all --limit 20 --json number,title,state,headRefName,headRepository,headRepositoryOwner,baseRefName,url,updatedAt,reviewDecision,mergeable,files`.
   Also check `gh pr list --repo facebookresearch/atlas-lean --state open --limit 50 --json number,title,author,headRefName` just in case any PR was opened under another handle, and confirm the exact 3 PRs.
2. For each of our open PRs (and any closed/merged ones for context), fetch ALL feedback via GitHub API:
   - `gh api repos/facebookresearch/atlas-lean/pulls/<N>`
   - `gh api --paginate repos/facebookresearch/atlas-lean/pulls/<N>/reviews`
   - `gh api --paginate repos/facebookresearch/atlas-lean/pulls/<N>/comments` (inline review comments — include `path`, `line`, `original_line`, `diff_hunk`, `user.login`, `body`, `in_reply_to_id`, `id`)
   - `gh api --paginate repos/facebookresearch/atlas-lean/issues/<N>/comments` (top-level PR comments)
   - `gh api repos/facebookresearch/atlas-lean/pulls/<N>/files` (changed files, patch, status)
   - `gh pr checks <N> --repo facebookresearch/atlas-lean` (and if any check failed, fetch the failing job log summary via `gh run view <run-id> --repo facebookresearch/atlas-lean --log-failed | tail -n 120`!)
   Save everything verbatim (no truncation of review comments!) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/PR_<N>_CONTEXT.md`.
3. Inspect upstream repo conventions and CI:
   - Check `facebookresearch/atlas-lean` `lean-toolchain`, `lakefile.lean` / `lakefile.toml`, `CONTRIBUTING.md`, `README.md`, and `.github/workflows/*.yml`.
   - Save exact rules, required commands, linters, style rules, header/doc requirements, and Lean version to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/REPO_RULES.md`.
4. Inspect local clones/forks:
   - Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean`, `[REDACTED_SECRET:unix_home_path]/Projects/atlas-lean*`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/*atlas*`, and check `git remote -v`, `git branch -a`, whether `.lake/build` exists (prebuilt Mathlib!), and which `lean-toolchain` is installed in `$HOME/.elan/toolchains`.
   - Record exact paths and Mathlib build status in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/REPO_RULES.md`.
5. Write a compact summary (`<= 35 lines`, max 150 chars/line) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/INDEX.md` containing:
   - Exact local repo path, `lean-toolchain`, whether `.lake/build` is already populated, and fork remote (`ahrazzle/atlas-lean`?).
   - For each of the 3 PRs: `#<N>`, title, branch, files touched, CI status, difficulty/nature of the Lean & math review comments (e.g. proof gap vs style/CI vs statement formalization), and a bulleted checklist of every distinct reviewer request.

Do NOT edit any git repos or post anything to GitHub yet. Only inspect and write the files under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/`.
