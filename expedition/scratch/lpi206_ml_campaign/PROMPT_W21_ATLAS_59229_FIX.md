You are the **main fixer** (`Mistral 5 Flash`) for `facebookresearch/atlas-lean#59229` (`feat/erdos-936-977-364-from-abc`), part of a 3-PR 3-model rotation where the other two models (`Claude Opus 5.5` and `Codex 6.3 Astra`) will independently review your work before pushing.

**CRITICAL INSTRUCTIONS (Avoid Previous Shallow-Clone Pitfall!):**
- **DO NOT touch `.git/shallow` or run `git rebase` inside `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59229`!** That repo is a shallow worktree shared with another active worker (`atlas-wt-59231`).
- Instead:
  1. Read the current PR #59229 files and diff ONLY (read-only) from `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59229` (`git -C [REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59229 diff --stat 90a31f49307..HEAD` and inspect those exact files).
  2. Create a clean, isolated shallow clone of `https://github.com/facebookresearch/atlas-lean.git` (`--depth=20`, branch `main`) at `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59229`, add remote `fork` (`https://github.com/ahrazzle/atlas-lean.git`), and create a fresh branch `feat/erdos-936-977-364-from-abc` directly from `origin/main` (current `facebookresearch/atlas-lean` `main`!).
  3. Port ONLY the exact PR #59229 files/changes onto this fresh `origin/main` branch cleanly (resolving whatever caused the `CONFLICTING` status against current `main`!).
  4. Symlink or reuse existing Mathlib oleans / run `lake exe cache get` cleanly so `lake build` ONLY builds the new/modified module(s) instead of rebuilding all of Mathlib!
- **Do NOT push to GitHub yet!** Leave your fixed, cleanly verified commits on local branch `feat/erdos-936-977-364-from-abc` in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59229` so the two independent reviewers can audit the diff first.
- **Do NOT mention the Meta CLA anywhere** in any draft reply, PR description, or commit message (the contributor has already signed it).

### Read First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/atlas_59229.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/atlas_59231.md` and `atlas_59233.md` (ONLY to keep the shared `abc` proposition in `MathlibExt` identical across all three PRs!).

### Verify ALL 4 of `zibo-yang`'s Requested Changes on Current `upstream/main`
1. **Reuse `Nat.IsKFull 2` so statements exclude zero** (`2^0 - 1`, `0! - 1`, `1! - 1` excluded; `1` included; `n, n + 1, n + 2` indexing in docstrings/description).
2. **Distinguish conditional conclusions from original questions** (#977 factorial variant ratio tends to infinity vs main `2^n - 1`; #364 conditional finiteness vs nonexistence/stronger gap; exact Formal Conjectures revision SHA and source locators).
3. **Share the `abc` proposition cleanly in `MathlibExt`:** Check what current `upstream/main` has in `MathlibExt` and `WantedExt`. Keep the wanted target untouched in `WantedExt`, place/keep the shared `abc` proposition + bridge in `MathlibExt` (record exact module path & SHA-256 in your report so `#59231` and `#59233` match byte-for-byte!), use strictly as a hypothesis.
4. **Supply verified `Graph:` and `Place:` metadata** matching current `upstream/main` conventions/scripts (no generated graph files in the Lean PR).

### Verification & `apros` Gate
- Run `lake build <TargetModule>` cleanly (`0` errors, `0` warnings, `0` `sorry`, `0` unexpected axioms).
- Run the repo's `public-references` / metadata checks from `.github/workflows/` or `scripts/` locally!
- Set git author/committer:
  `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`.
- Write the proposed PR body/comment to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/DRAFT_ATLAS_59229_REPLY.md` (ZERO em dashes, ZERO CLA mention, ZERO internal IDs, ZERO `/home/` paths) and verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` exits `0`.

### Output Report
Write a concise report (`<= 55` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_ATLAS_59229_FIX.md`
including: `origin/main` base SHA, new local HEAD SHA in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59229`, changed files, exact shared `abc` module path + SHA-256, `lake build` + repo-check results, and confirmation nothing was pushed yet.
