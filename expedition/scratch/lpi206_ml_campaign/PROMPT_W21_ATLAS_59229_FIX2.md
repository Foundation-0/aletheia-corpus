You are the main fixer (`Mistral 5 Flash`) for `facebookresearch/atlas-lean#59229` (`feat/erdos-936-977-364-from-abc`) in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59229`.

Peer reviewer #1 returned `VERDICT: CHANGES_REQUESTED` with 3 blocking metadata/draft items (the Lean proofs themselves passed every check). Read:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REVIEW_W21_ATLAS_59229_OPUS.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/DRAFT_ATLAS_59229_REPLY.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/DRAFT_ATLAS_59231_REPLY.md` (reference format for PR title + body + reply separation)
4. `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59229/docs/contributing/working.md`

### Required Fixes (DO NOT push yet — wait for both peer reviewers to PASS!)
1. **Fix `DRAFT_ATLAS_59229_REPLY.md`** to contain TWO clearly separated sections (just like `DRAFT_ATLAS_59231_REPLY.md`), following `apros` / clean-writing discipline (`0` em dashes, `0` Meta CLA mentions — contributor already signed it, NEVER mention CLA — `0` internal IDs, `0` `/home/` paths):
   - **Proposed PR Title & Body** containing:
     - Crisp summary, module table, accurate Formal Conjectures (`052e41081fc7cd924311c33dbde51b56b2d6dd40`) attribution and checks.
     - `Graph: new` **FIRST**, immediately followed on plain lines by:
       ```
       Graph: new
       Place: MathlibExt/NumberTheory/AbcConjecture -> NumberTheory/diophantine-equations/higher-degree-equations | abc conjecture
       Place: MathlibExt/NumberTheory/ErdosPowerfulFromAbc -> NumberTheory/arithmetic-functions/special-integer-classes/powerful-and-power-free-numbers | Powerful and k-full numbers
       ```
       (Confirm both taxonomy paths/topics exist in `graph/taxonomy/`!)
     - Trailing note: `> Automated posting by agentic team with human oversight.`
   - **Proposed Review Reply Comment** replying concisely to `zibo-yang`'s 4 points, accurately describing the updated PR description (`Graph: new` + both `Place:` lines) and NOT mentioning Meta CLA.
2. **Optional tiny docstring cleanup:** Check `library/MathlibExt/NumberTheory/ErdosPowerfulFromAbc.lean:182-183` ("the values `n = 0`" -> "the value `n = 0`"). If you amend the commit in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59229`, use `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"` and re-run `lake build MathlibExt.NumberTheory.AbcConjecture MathlibExt.NumberTheory.ErdosPowerfulFromAbc` (confirm `0` errors/warnings).
3. **Run ALL repo verification checks in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59229`:**
   - `scripts/check.sh preflight`
   - `scripts/graph/fragments.py check --base origin/main`
   - `scripts/checks/check_public_references.py` on the commit range with the exact proposed PR title and body
   - `scripts/checks/check_quoted_passages.py` (if present)
   - `cmp` and `sha256sum` comparing `library/MathlibExt/NumberTheory/AbcConjecture.lean`, `graph/references/chan2023powerful.bib`, and `graph/references/granville2002abc.bib` against `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59231` (must be byte-identical!)
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/DRAFT_ATLAS_59229_REPLY.md` (must exit `0` with `0` errors/warnings and `0` em dashes!)
4. **Do NOT push** to GitHub yet.

Write a concise update report (`<= 35` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_ATLAS_59229_FIX2.md`
with exact local HEAD SHA, command exit codes, `cmp`/SHA-256 receipts, and `verify_apros_gate.py` result.
