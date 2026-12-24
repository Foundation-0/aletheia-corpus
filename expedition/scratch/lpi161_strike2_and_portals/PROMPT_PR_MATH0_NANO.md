Finish opening the `Foundation-0/math0` PR from `/tmp/wt_math0_tropical_erdos311` (branch `feat/tropical-farkas-z5-and-erdos311-crossing`) in TWO fast bash steps:

Step 1 (Verify all committed files in `/tmp/wt_math0_tropical_erdos311`):
- List files in `studies/tropical-farkas-z5/` and `studies/erdos-open-progress/erdos-311/`.
- Compile and fresh-check EVERY new `.lean` file using the pre-built Mathlib `LEAN_PATH` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/peel_311_astra/lean`:
  ```bash
  dest=$(mktemp -d)
  trap 'rm -rf "$dest"' EXIT
  export LEAN_PATH="$dest:$(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/peel_311_astra/lean && lake env printenv LEAN_PATH)"
  # for each .lean file f with basename b:
  # lean +leanprover/lean4:v4.33.1 -o "$dest/$b.olean" "$f"
  # leanchecker +leanprover/lean4:v4.33.1 --fresh -v "$b"
  ```
- Run BOTH `.py` scripts inside `/tmp/wt_math0_tropical_erdos311` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (check identical stdout & 0 bare `assert`s).
- Run `rg -n 'LPI-|SOP-|CS-|FB-|EXP-|Track S|AUDIT-|[REDACTED_SECRET:unix_home_path]|codex|astra|mistral|vibe|gemini|claude'` across the new/modified files (fix any stray hit if found).
- Ensure `studies/tropical-farkas-z5/README.md` exists and is clean concise technical prose (`apros` style, honest scope, no stock intros), and `studies/erdos-open-progress/erdos-311/` clearly attributes prior `#185` bound without claiming an improved upper bound.

Step 2 (Commit, Push, Open PR, Clean up):
- `git -C /tmp/wt_math0_tropical_erdos311 add studies/erdos-open-progress/erdos-311/ studies/tropical-farkas-z5/` (ensure ZERO `.lake/` or `.olean` files staged!).
- Commit cleanly, `git push -u origin feat/tropical-farkas-z5-and-erdos311-crossing`.
- Run `gh pr create --repo Foundation-0/math0 --head feat/tropical-farkas-z5-and-erdos311-crossing --base main --title "..." --body "..."` with concise, honest technical prose (zero internal IDs/model names/private paths).
- Remove `/tmp/wt_math0_tropical_erdos311` via `git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree remove --force /tmp/wt_math0_tropical_erdos311`.
- Write a <=15-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/math_resurrections/PR_RECEIPT_MATH0.md` with PR URL, commit SHA, files, 3x R4, and Lean fresh-checker receipts.
