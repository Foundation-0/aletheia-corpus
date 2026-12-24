You are the **main fixer** (`Codex 6.3 Astra`) for `facebookresearch/atlas-lean#59233` (`feat/fermat-catalan-beal-from-abc`), part of a 3-PR 3-model rotation where the other two models (`Mistral 5 Flash` and `Claude Opus 5.5`) will independently review your work before pushing.

**CRITICAL INSTRUCTIONS:**
- **DO NOT touch `.git/shallow` or run `git rebase` inside `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59233`!** Read existing PR #59233 files read-only from `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59233`.
- Create a clean clone of `https://github.com/facebookresearch/atlas-lean.git` (`--depth=20`, branch `main`) at `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59233`, verify `origin/main` base SHA (matching `#59229` & `#59231`: `696b1189bef69016b9ea711fa068979f635f58c8` or latest `main`), add remote `fork` (`https://github.com/ahrazzle/atlas-lean.git`), and create branch `feat/fermat-catalan-beal-from-abc` directly from `origin/main`.
- **Do NOT push to GitHub yet!** Leave verified commits locally in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59233` so `Mistral 5 Flash` and `Claude Opus 5.5` review first.
- **Do NOT mention the Meta CLA anywhere** in any draft reply, PR description, or commit message (the contributor already signed it).
- Avoid writing large temporary files to `/tmp` (keep any scratch outputs under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/w21_59233_out/`).

### Read First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/atlas_59233.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_ATLAS_59229_FIX.md` and `REPORT_W21_ATLAS_59231_FIX.md` (to guarantee 100% byte-identity of shared files!).

### Exact Tasks
1. **Resolve the `CONFLICTING` status cleanly against `origin/main`:**
   - Upstream replaced `docs/references.bib` with per-key files under `graph/references/<key>.bib`.
   - Use byte-identical copies of shared files from `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59231`:
     - `library/MathlibExt/NumberTheory/AbcConjecture.lean` (must have exact SHA-256 `d7dc2b8d84904e29e6a541e2b49e7bf8187402e494a8db8d14b1ccdaf0def599`!)
     - `graph/references/granville2002abc.bib` (byte-identical with `#59231` and `#59229`!)
     - Plus any additional per-key `.bib` files needed by `#59233` created cleanly under `graph/references/<key>.bib` (using `fragments.py check` to validate!).
2. **Audit & Complete ALL 3 of `zibo-yang`'s Requested Changes:**
   - **(1) Shared `abc` hypothesis in `MathlibExt`:** Uses `library/MathlibExt/NumberTheory/AbcConjecture.lean` strictly as a hypothesis; `WantedExt` target untouched and never imported as a proof.
   - **(2) Describe the proof the Lean actually uses:** Clearly state in docstrings and PR description that Beal triples are included in the Fermat-Catalan set and inherit its `ε = 1/84` proof (not a separate `ε = 1/12` Beal estimate), note that both count ordered triples of powers rather than base-exponent tuples, note Beal finiteness does not rule out counterexamples, give precise source locators, and clearly identify adapted Formal Conjectures sources (pinned revision) or original-file header!
   - **(3) Verified `Graph:` and `Place:` metadata:** Include `Graph: new` and verified `Place:` lines in the draft PR body matching `#59229` & `#59231` (`higher-degree-equations | abc conjecture` for `AbcConjecture`, verified planned pages for Fermat-Catalan & Beal; no generated graph files in the Lean PR).
3. **Full Verification:**
   - Reuse cached `.lake` oleans cleanly or `lake exe cache get` so you only build touched/new modules.
   - Run `lake build` on all touched/new modules (`0` errors, `0` warnings, `0` `sorry`, `#print axioms` strictly standard `[propext, Classical.choice, Quot.sound]`).
   - Run `scripts/check.sh preflight` (`fragments.py check`, `check_quoted_passages`, copyright, public references) with `0` findings!
   - Set git author/committer:
     `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
4. **Draft Updated PR Description & Reply (`apros` + `clean-writing` v1.9.2):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`.
   - Write proposed PR body/comment to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/DRAFT_ATLAS_59233_REPLY.md` (ZERO em dashes, ZERO CLA mention, ZERO internal IDs, ZERO `/home/` paths) and verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` exits `0`.

### Output Report
Write a concise report (`<= 55` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_ATLAS_59233_FIX.md`
including: `origin/main` base SHA, new local HEAD SHA in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59233`, changed files, SHA-256 verification of shared `AbcConjecture.lean` & `.bib` files vs `#59229`/`#59231`, `lake build` + `preflight` results, and confirmation nothing was pushed yet.
