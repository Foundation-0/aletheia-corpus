# Upstream PR Submission: `teorth/optimizationproblems` Verified Mathematical Bounds

Ahraz Arifuddin (`ahrazzle`, owner of `Foundation-0/math0`) has authorized submitting verified mathematical bound improvements from `Foundation-0/math0` to `teorth/optimizationproblems`, transparently crediting AI assistance in the same format used by his previous PRs on that repository.

## Step 1 — Style Guide & Repository Audit
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` so the PR titles and descriptions match Ahraz's composed technical writing style (direct proposition first, concise connected reasoning, natural British spelling where appropriate, no filler intros).
2. Inspect Ahraz's previous PRs on `teorth/optimizationproblems` (`gh pr list --repo teorth/optimizationproblems --author ahrazzle --state all --limit 40`) plus open PRs by all authors (`gh pr list --repo teorth/optimizationproblems --state open --limit 60`) and `CONTRIBUTING.md`.
   - Match the exact AI-assistance disclosure convention already established in Ahraz's prior PRs on `teorth/optimizationproblems` (using plain `"AI"` for the assistance field/note, and omitting boilerplate review-pending disclaimers).
3. Inspect the candidate bounds in `Foundation-0/math0`:
   - PR `#206` ($K_5 / K_6$ bound)
   - PR `#239` ($K_7$ bound)
   - PR `#247` ($C_{1d}$ constant / bound)
   - Also scan `gh pr list --repo Foundation-0/math0 --state all --limit 85 --json number,title` for any other recent verified record targeting a problem in `teorth/optimizationproblems`.
4. **Non-Duplication & Strict Improvement Check:**
   - For each candidate, check current `teorth/optimizationproblems` `main` AND all open PRs.
   - Skip any problem where an equal or better bound is already merged or in an open PR (log the exact existing PR/commit in your receipt).
   - Keep ONLY candidates that strictly improve the live record on `teorth/optimizationproblems` `main` and all open PRs.

## Step 2 — Stage, Verify & Open PR(s)
1. Sync `ahrazzle/optimizationproblems` with `teorth/optimizationproblems` `main` and clone shallowly into `$HOME/Projects/expedition/scratch/pr_stage/ext_teorth_opt/` (never `/tmp`).
2. Format every update strictly according to `teorth/optimizationproblems`'s existing file layout, data schema, and bibliography/attribution conventions.
3. Run `teorth/optimizationproblems`'s own local test/validation suite (`pytest` / check scripts) AND an exact-$\mathbb{Z}/\mathbb{Q}$ Python verifier (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s) confirming every submitted bound passes 100%.
4. **Clean-Diff Check:** Confirm the diff contains only repository-appropriate mathematical content — zero local machine paths (`[REDACTED_SECRET:unix_home_path]`), zero internal lab tracking codes (`LPI-`, `SOP-`, `EXP-`, `CS-`, `KG-`, `Track S`, `AUDIT-`), zero build caches (`.olean`, `.lake`, `__pycache__`), and clean commit authorship (`Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`).
5. Push clean branch(es) to `ahrazzle/optimizationproblems` and open PR(s) against `teorth/optimizationproblems` `main` via `gh pr create`. Verify HTTP 200 and `MERGEABLE`.

## Step 3 — Cleanup & Receipt
1. Remove `$HOME/Projects/expedition/scratch/pr_stage/ext_teorth_opt/` once branches are pushed and live PR URLs are verified.
2. Append a concise summary row for each opened PR to `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md`.
3. Write a `<= 30`-line receipt to `$HOME/Projects/expedition/scratch/ext_pr_teorth_opt/RECEIPT.md` listing every candidate audited (`#206`, `#239`, `#247`, etc.), posted vs skipped (with exact existing PR/reason), old -> new record values, verifier SHA-256 & repo CI status, live PR URL(s), and cleanup status.
