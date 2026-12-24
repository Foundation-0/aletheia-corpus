You are the **main fixer** (`Claude Opus 5.5`) for `facebookresearch/atlas-lean#59231` (`feat/erdos-367-935-393-from-abc`), part of a 3-PR 3-model rotation where the other two models (`Mistral 5 Flash` and `Codex 6.3 Astra`) will independently review your work before pushing.

**IMPORTANT:**
- **Do NOT push to GitHub yet!** Leave your fixed, cleanly rebased, verified commits on local branch `feat/erdos-367-935-393-from-abc` in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59231` so the two independent reviewers can audit the exact diff first.
- **Do NOT mention the Meta CLA anywhere** in any draft reply, PR description, or commit message (the contributor has already signed it).

### Read First
1. Read the verbatim review dossier: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/atlas_59231.md`
2. Also inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/atlas_59229.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/atlas_59233.md` plus check the shared `abc` file already present in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59231` (and compare against `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59229` if updated) so the shared `abc` proposition in `MathlibExt` is 100% identical across all three PRs!
3. Fetch latest `upstream/main` (`facebookresearch/atlas-lean`) and inspect why `#59231` currently reports `mergeable: CONFLICTING; mergeStateStatus: DIRTY`.

### Exact Tasks
1. **Clean Rebase onto current `upstream/main`:**
   - Rebase `feat/erdos-367-935-393-from-abc` cleanly onto current `upstream/main` with zero conflict markers and zero stray files. (Do NOT touch `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59229` or `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59233` — work ONLY inside `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59231`!)
2. **Audit & Complete ALL 3 of `zibo-yang`'s Requested Changes (checking what commits `6907b5ff` / `c2b547eb` already fixed vs what still needs polish or broke during rebase):**
   - **(1) Reuse the existing powerful-part API:** Ensure `Nat.powerfulPart` and `Nat.powerfulPart_factorization` are reused cleanly (extending for general `r` if needed while preserving squareful names), use `Nat.ascFactorial` or local interval notation instead of a duplicate public `blockProduct`, and clearly explain/bridge the positive finite-exception `abc` hypothesis with the signed constant-form wanted statement in `WantedExt` (using the shared `MathlibExt` proposition strictly as a hypothesis, never importing the wanted declaration as a proof!).
   - **(2) Graph placement & precise source credit:** Supply verified `Graph:` and `Place:` metadata matching current `upstream/main` conventions/scripts (block results vs factorial-width result in their proper topics; pin the adapted Formal Conjectures revision; distinguish adapted statements from supplied proofs; no generated graph files in the Lean PR).
   - **(3) Explicit quantifiers & boundary conventions:** Ensure eventual thresholds explicitly depend on block length and exponent slack, width-divergence clearly assumes `abc`, finiteness concerns each minimum-width fibre, and focused checks/examples cover full prime exponents, shared primes across the block, and the zero-width sentinel at `n = 0, 1`.
3. **Full Verification:**
   - Run `lake build` on every touched/new Lean module cleanly (`0` errors, `0` warnings, `0` `sorry`, `0` unexpected axioms).
   - Run any `public-references` or metadata/lint validation scripts defined in `.github/workflows/` or `scripts/` so CI checks will pass cleanly!
   - Set git author/committer on commits:
     `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
4. **Draft Updated PR Description & Reply (`apros` + `clean-writing` v1.9.2):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`.
   - Write the proposed PR body/comment to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/DRAFT_ATLAS_59231_REPLY.md` (ZERO em dashes, ZERO CLA mention, ZERO internal IDs, ZERO `/home/` paths) and verify with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes`.

### Output Report
Write a concise report (`<= 60` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_ATLAS_59231_FIX.md`
including: upstream/main base SHA, new local HEAD SHA, changed files, exact shared `abc` module path + SHA-256 hash so we can verify byte-identity with `#59229` and `#59233`, `lake build` + repo-check results, and confirmation that nothing was pushed yet.
