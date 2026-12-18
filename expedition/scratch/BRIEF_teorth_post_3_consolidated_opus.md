ALETHEIA-SCOPE: pure-math

# Task: Post the 3 PI-Approved Consolidated PRs (`49a`, `100a`, `98a`) on `teorth/optimizationproblems`

The user explicitly approved posting all three consolidated PRs that were staged and verified in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_post_and_stage3_receipt.txt`:
1. **`49a`** (`#1093`, `#1127`, `#1135`): branch `ahrazzle:49a-consolidated-1093-1127-1135` (`0234e47b3405235369e11a2d83e54acaa24821f4`), body `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_49a_consolidated_pr/body.md`
2. **`100a`** (`#1041`, `#1136`): branch `ahrazzle:100a-consolidated-1041-1136` (`145728924566d05881befe0de240b946c0c32340`), body `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_100a_consolidated_pr/body.md`
3. **`98a`** (`#1074`, `#1116`, `#1119`, `#1137`): branch `ahrazzle:98a-consolidated-1074-1116-1119-1137` (`eaec8b71cd96ea7aa2b87648232ade0d9a8378bd`), body `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_98a_consolidated_pr/body.md`

## Exact Steps
1. Fetch latest `upstream` (`teorth/optimizationproblems`) and check current `upstream/main` SHA + live open PRs touching `constants/49a.md`, `constants/100a.md`, `constants/98a.md`.
2. For EACH of the 3 clusters (`49a`, `100a`, `98a`):
   - Verify no new unexpected open PR entered that cluster (if a new PR appeared, STOP for that cluster and report without dropping it).
   - Verify the staged branch still merges cleanly with zero conflicts onto current `upstream/main` (`git merge-tree --write-tree`). If `upstream/main` moved and causes a conflict, cut a clean `-v2` branch from latest `upstream/main` preserving every contributor's exact commit authorship/rows/attribution, verify `PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_pages.py` matches `upstream/main` (`0` new errors/warnings), and push non-force to `origin`.
   - Double-check the draft PR body for zero `"I"` / `"we"`, past tense for completed automated checks, `"AI"` (no vendor/model names), zero `"The asterisk stays..."` or `"Human review..."`, zero internal IDs/host paths.
   - Open the upstream PR via `gh pr create --repo teorth/optimizationproblems --base main --head ahrazzle:<branch>`:
     - `49a` title: `49a: Consolidate #1093, #1127, and #1135 lower bounds (>1.571689079515775735*)`
     - `100a` title: `100a: Consolidate #1041 and #1136 upper bounds (0.546303906949*)`
     - `98a` title: `98a: Consolidate #1074, #1116, #1119, and #1137 lower bounds (>1.56811607689366*)`
   - Post ONE concise, polite, third-person pointer comment on our own superseded PR (`#1135` for `49a`, `#1136` for `100a`, `#1137` for `98a`) linking to the new consolidated PR and noting that our earlier PR can be closed once the consolidated PR is reviewed/merged (do NOT close them unilaterally, matching `#1133`).
3. Write a compact receipt (<= 25 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_post_3_consolidated_receipt.txt` with `UPSTREAM_MAIN_SHA`, `PR_49A_URL`, `COMMENT_1135_URL`, `PR_100A_URL`, `COMMENT_1136_URL`, `PR_98A_URL`, `COMMENT_1137_URL`, `CLEANUP_OK=YES`.
