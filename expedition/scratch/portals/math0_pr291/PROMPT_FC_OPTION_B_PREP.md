# Prep `google-deepmind/formal-conjectures` Option B PR with Full Authorship Preservation (`LPI-202`)

PI approved **Option B** for `google-deepmind/formal-conjectures` (`Wikipedia/ModularityConjecture.lean` fix), with the explicit requirement:
> *"option b for google deepmind but preserve authorship of previous PRs' authors if our PR supersedes theirs."*

## Staged Local Repo
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_fc_modularity_bugfix/repo`
- Branch: `fix/modularity-conjecture-qexpansion-width-one` (currently commit `f9eea086bb17b66c5168012dfdf1b8b2ad4aaeb5`, fixing BOTH `qExpansion N -> qExpansion 1` AND raw `E.ap p` `ℚ`-rescaling defect via Mathlib `E.LFunction p`).

## Exact Steps
1. **Inspect Previous PRs `#5519` and `#10567` on `google-deepmind/formal-conjectures` (read-only `gh`):**
   - Fetch author login, PR title, exact commit list (`author.name`, `author.email`, commit SHA, commit message), `statusCheckRollup` (specifically whether **`cla/google`** is `SUCCESS` or `FAILURE`!), and exact file diffs of `#5519` and `#10567`.
   - Also inspect `CONTRIBUTING.md` in `pr_fc_modularity_bugfix/repo` for exact Google CLA, `Co-authored-by:`, and AI-assistance disclosure rules!
2. **Preserve Previous Authors' Authorship Cleanly (CLA-Safe!):**
   - Determine the cleanest authorship-preserving git history that ALSO passes `cla/google`:
     - If `#5519` (and/or `#10567`) author(s) have `cla/google = SUCCESS` on their PR AND we can either (i) cherry-pick / build cleanly on their exact original commit (preserving their commit author untouched!) plus our second commit adding the `E.LFunction p` `ℚ`-rescaling fix & test, **OR** (ii) include exact `Co-authored-by: <Name> <email>` trailers for every CLA-verified author whose `qExpansion 1` fix is superseded — prefer preserving their commit directly OR `Co-authored-by:` with their exact CLA-signed email!
     - If an author's `cla/google` check is NOT passing or email is private/unknown, do NOT break CLA with an invalid trailer — instead credit them explicitly by GitHub `@handle` and PR `#5519`/`#10567` in BOTH the commit message body and the PR description, and document the exact CLA check status in the receipt!
3. **Sync Against Live `origin/main` & Re-Verify:**
   - Fetch `origin/main` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_fc_modularity_bugfix/repo`. Rebase cleanly onto live `origin/main` if `main` moved (confirm zero conflicts).
   - Ensure our fork remote `fork` (`https://github.com/ahrazzle/formal-conjectures.git`) exists (check via `gh repo view ahrazzle/formal-conjectures --json nameWithOwner,isFork`; if missing, create fork with `gh repo fork google-deepmind/formal-conjectures --clone=false`).
   - Run Lean verification (`lake --wfail build FormalConjectures.Wikipedia.ModularityConjecture FormalConjectures.Wikipedia.SatoTateConjecture` or `lake --wfail test`) + repo Python tests/linters if any file changed, confirming RC=0 and 0 warnings.
   - Confirm `git diff --check` RC=0, zero untracked junk, zero internal IDs (`LPI-`, `SOP-`, `EXP-`, `Track S`, `CS-`), zero `/home/` paths, zero AI `Co-Authored-By` lines.
   - **Do NOT push or call `gh pr create`!** Coordinator will review the receipt & PR body first, then push & open PR.
4. **Draft External PR Title & Body Using `apros` Skill:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` FIRST!
   - Write the final PR body to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/FC_MODULARITY_PR_BODY_APROS.md` (with `TITLE:` on line 1, blank line, then body):
     - Natural, direct, technically dense Raz prose (no stock intros, no generic PR fluff, British/clean style, honest uncertainty/scope).
     - Clearly explains BOTH bugs in `Wikipedia/ModularityConjecture.lean`: (1) `qExpansion N` forcing `a_1 = 0` for `N > 1` (plus `S_2(SL_2(ℤ)) = 0` at `N = 1`), making the statement formally false for every elliptic curve over `ℚ`; (2) raw `E.ap p` failing `ℚ`-isomorphism invariance (e.g. discriminant-37 curve `E.ap 2 = -2`, `E.ap 3 = -3` both dropping to `0` under `ℚ`-rescaling), fixed by Mathlib's minimal-model `E.LFunction p`.
     - Explicitly credits `#5519` and `#10567` and their authors by `@handle` (explaining how authorship was preserved and why this PR combines the `qExpansion 1` fix with the `E.LFunction p` `ℚ`-invariance fix).
     - Includes clean AI-assistance disclosure per `google-deepmind/formal-conjectures` `CONTRIBUTING.md`.
     - ZERO internal IDs, ZERO `/home/` paths, ZERO model/vendor names.

Write a `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_FC_OPTION_B_READY.md` reporting `#5519`/`#10567` authors + exact `cla/google` status, chosen authorship preservation method, live `origin/main` SHA, commit SHA(s), fork status, build/lint RCs, and `apros` PR body path.
