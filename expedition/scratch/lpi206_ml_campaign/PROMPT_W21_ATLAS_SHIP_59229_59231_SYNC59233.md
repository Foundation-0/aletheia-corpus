You are shipping the final synchronized `facebookresearch/atlas-lean` abc-conjecture PR bundle (`#59229`, `#59231`, and a 1-line docstring sync on `#59233`). All three PRs have passed independent two-model peer review (`VERDICT: PASS` from both reviewers on every PR).

CRITICAL RULES:
- **NEVER mention the Meta CLA** anywhere in any PR title, body, comment, or commit message (the user already signed it).
- **ZERO em dashes** (`—`) and ZERO `apros` warnings anywhere. Every file posted to GitHub (`FINAL_BODY_59229.md`, `FINAL_COMMENT_59229.md`, `FINAL_BODY_59231.md`, `FINAL_COMMENT_59231.md`) MUST pass:
  `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes <files>`
  with `rc=0`, `0 failure(s)`, `0 warning(s)` (remember warning `A8` triggers if consecutive bullets without blank lines exceed 420 chars total; put blank lines between long bullets if needed).
- Preserve author/committer on any git commit amend:
  `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
- Do NOT push until all local checks, byte-identity checks, and `verify_apros_gate.py --dupes` pass with exit code `0`.

EXACT STEPS:
1. **Verify full preflight on `#59229` (`[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59229`, HEAD `9dff851773`):**
   - Inspect what preflight command Atlas uses (e.g. `scripts/preflight` or `python3 scripts/preflight.py` — check `git status` and `scripts/`) and run it to full completion (`rc=0`) in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59229` so `#59229`'s preflight claim is 100% backed by a completed exit-0 run.
   - Confirm `sha256sum [REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59229/library/MathlibExt/NumberTheory/AbcConjecture.lean` equals `8437b3c1c25fba48bb61b992f40c80d213b93d7bf818f6c93634df735f7e5d45`.

2. **Sync `AbcConjecture.lean` byte-identically into `#59231` and `#59233`:**
   - Copy `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59229/library/MathlibExt/NumberTheory/AbcConjecture.lean` verbatim into:
     - `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59231/library/MathlibExt/NumberTheory/AbcConjecture.lean`
     - `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59233/library/MathlibExt/NumberTheory/AbcConjecture.lean`
   - Verify `cmp` and `sha256sum` are 100% identical across all three repos for `library/MathlibExt/NumberTheory/AbcConjecture.lean`, AND verify `chan2023powerful.bib` and `granville2002abc.bib` are 100% byte-identical between `atlas-clean-59229` and `atlas-wt-59231`.
   - In `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59231`: verify `git diff` touches ONLY the 3-line docstring in `AbcConjecture.lean`, run `lake build MathlibExt.NumberTheory.AbcConjecture` (and quick `git diff --check`), then amend the single commit on `origin/main` (`git commit --amend --no-edit` with Ahraz Arifuddin author/committer).
   - In `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59233`: verify `git diff` touches ONLY the 3-line docstring in `AbcConjecture.lean`, run `lake build MathlibExt.NumberTheory.AbcConjecture` (and `git diff --check`), then amend the single commit on `origin/main` (`git commit --amend --no-edit` with Ahraz Arifuddin author/committer).

3. **Prepare and `apros`-gate final GitHub payloads:**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/DRAFT_ATLAS_59229_REPLY.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/DRAFT_ATLAS_59231_REPLY.md` (and check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/FINAL_BODY_59233.md` and `FINAL_COMMENT_59233.md` for exact conventions).
   - Write clean, non-redundant payloads under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/`:
     - `FINAL_BODY_59229.md` (the PR description body including `Graph: new` and exact `Place:` lines, without any `Proposed title:` wrapper line)
     - `FINAL_COMMENT_59229.md` (concise reply comment addressing review feedback, confirming all checks passed and `AbcConjecture.lean` is byte-identical across `#59229`, `#59231`, `#59233`)
     - `FINAL_BODY_59231.md` (the PR description body including `Graph: new` and exact `Place:` lines, without any `Proposed title:` wrapper line)
     - `FINAL_COMMENT_59231.md` (concise reply comment addressing review feedback, confirming all checks passed and `AbcConjecture.lean` is byte-identical across `#59229`, `#59231`, `#59233`)
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on all 4 `FINAL_*.md` files and confirm `rc=0`, `0 failure(s)`, `0 warning(s)`.
   - Grep all 4 files (case-insensitive) for `CLA` or `—` and confirm zero matches.

4. **Push & Update GitHub PRs (`#59229`, `#59231`, `#59233`):**
   - Check `git remote -v` in each repo (`origin` vs `ahrazzle` fork) before pushing! Push each branch to the fork remote (`ahrazzle/atlas-lean`) using `--force-with-lease`:
     - `#59229`: push `feat/erdos-936-977-364-from-abc`, update PR title (`Derive powerful-number finiteness (#936, #364) and factorial prime-factor growth (#977 variant) from abc`) and body via `gh pr edit 59229 --repo facebookresearch/atlas-lean --title ... --body-file FINAL_BODY_59229.md`, and post `FINAL_COMMENT_59229.md` via `gh pr comment 59229 --repo facebookresearch/atlas-lean --body-file FINAL_COMMENT_59229.md`.
     - `#59231`: push `feat/erdos-367-935-393-from-abc`, update PR title (check exact title in `DRAFT_ATLAS_59231_REPLY.md`, or keep existing if already exact) and body via `gh pr edit 59231 --repo facebookresearch/atlas-lean ... --body-file FINAL_BODY_59231.md`, and post `FINAL_COMMENT_59231.md` via `gh pr comment 59231 --repo facebookresearch/atlas-lean --body-file FINAL_COMMENT_59231.md`.
     - `#59233`: push `feat/fermat-catalan-beal-from-abc` (`--force-with-lease`) to sync the 1-line `AbcConjecture.lean` docstring trim ONLY. Do NOT post a duplicate comment on `#59233`.
   - Wait ~10s and inspect `gh pr view <num> --repo facebookresearch/atlas-lean --json number,state,mergeable,title,headRefOid,url` for `#59229`, `#59231`, and `#59233`.

5. **Write Receipt:**
   Write a concise summary (<=35 lines, ZERO em dashes) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_ATLAS_ALL3_SHIPPED.md`
   recording exact commit SHAs, canonical `AbcConjecture.lean` SHA-256, `apros` gate result, comment URLs, and `mergeable` status for all 3 PRs.
