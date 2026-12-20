# Task: Live `70a78b29` Mathematical-Shortcut Census on `1337isnot1337/bsd-further` (Zero-Overlap with PR #4)

`1337isnot1337/bsd-further` has moved to `HEAD 70a78b29` (PRs #5–#26 merged). A kernel-motif scan surfaced only tactic-level `field_simp`/`ring` artifacts (`KERNEL_ONLY_SKIP`). We now want **genuinely high-value mathematical proof shortcuts** (eliminating a real helper module OR cutting `>= 40` real proof lines with zero statement/axiom changes and strictly non-increasing `scripts/check-imports.sh main`) leveraging our unique mathematical toolkit (Sylvester/Binet–Cauchy/Schur-complement/Plücker-Grassmann/Gram-Cholesky/Vandermonde/minimax/exact-rational identities).

## Hard Rules
- **STRICTLY READ-ONLY** inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo`. Do NOT edit any file there, do NOT run `lake build` there, and do NOT modify `.lake/`.
- **Zero Overlap:** Exclude EVERY path listed in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/verge_foundation0/bsd_verge_scan/merged_files.txt` (PR `#4`'s full paginated 253 files + `7dea51c0..70a78b29` diff). Also run a quick live `gh issue list --repo 1337isnot1337/bsd-further --state open` and `gh pr list --repo 1337isnot1337/bsd-further --state open` check so we catch any brand-new PRs/issues opened in the last hour.
- **Do NOT open any GitHub issues or PRs.**

## Method
1. Inventory all `.lean` files in `scratch/portals/bsd_further_1337/repo/OAI/` that are **NOT** in `merged_files.txt` (or any newly-opened PR). Group by directory and line count, finding the largest self-contained proof files and multi-file subtrees.
2. Inspect the top 3–5 mathematical proof subtrees (especially linear algebra / determinants / Gram / Schur / lattices / height / analytic / convexity / combinatorics modules outside PR `#4`) for genuine mathematical shortcuts:
   - Entire intermediate lemma chains replaceable by a direct identity (e.g., Schur complement, Cauchy–Binet, Gram/Cholesky PSD, telescoping/generating-function collapse, direct Mathlib theorem already imported in the file's transitive imports).
   - Redundant/dead helper files or split-file boilerplate that can cleanly collapse `-1` module AND `>= 40` net lines without touching any public theorem signature or increasing `scripts/check-imports.sh main`.
3. For each candidate (top 2–3 max), verify:
   - Exact file path(s), current line count, exact downstream importers across the whole repo (`rg`),
   - Exact mathematical shortcut and conservative estimated net line / module reduction,
   - Whether any new import is required (prefer ZERO new imports so `scripts/check-imports.sh main` strictly decreases or stays flat).

## Output
Write a concise `<=30`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/verge_foundation0/RECEIPT_BSD_LIVE_MATH_SHORTCUTS.md` ranking the top 1–3 genuine zero-overlap mathematical shortcut targets (or `NO_CLEAN_HIGH_VALUE_TARGET` honestly if PR `#4` + PRs `#5`–`#26` already cover everything clean), plus a recommended 2-sentence `LPI-196` Claim Issue title & body for Target #1.
