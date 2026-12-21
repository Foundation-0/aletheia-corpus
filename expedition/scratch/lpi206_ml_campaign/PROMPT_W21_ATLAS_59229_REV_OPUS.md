You are an **independent peer reviewer** (`Claude Opus 5.5`, read-only audit — do NOT modify repo files and do NOT push) reviewing `facebookresearch/atlas-lean#59229` (`feat/erdos-936-977-364-from-abc`), whose main fix was prepared in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59229`.

### Read & Audit
1. Verbatim original review: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/atlas_59229.md`
2. Fixer report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_ATLAS_59229_FIX.md`
3. Proposed PR description & reply: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/DRAFT_ATLAS_59229_REPLY.md`
4. Actual local git diff and files in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59229` (`git diff origin/main..HEAD`), PLUS cross-check byte-identity of shared files (`library/MathlibExt/NumberTheory/AbcConjecture.lean`, `graph/references/chan2023powerful.bib`, `graph/references/granville2002abc.bib`) against `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59231`!

### Strict Adversarial Review Checklist
1. **All 4 `zibo-yang` items:** Does every Lean declaration, docstring, and test strictly satisfy (1) `Nat.IsKFull 2` excluding 0 and including 1 with `n, n+1, n+2` indexing, (2) exact distinction of #977 factorial variant and #364 conditional finiteness with verified source locators & pinned FC SHA, (3) shared `AbcConjecture` in `MathlibExt` used strictly as a hypothesis with zero `WantedExt` import, (4) valid `Graph:` and `Place:` metadata matching `docs/contributing/graph-in-pull-requests.md` and consistent with `#59231`?
2. **Sibling byte-identity & conflict check:** Are `AbcConjecture.lean`, `chan2023powerful.bib`, and `granville2002abc.bib` byte-identical between `#59229` and `#59231`? Are there any `fragments.py check` / `public-references` / `check_quoted_passages` issues or missing `.bib` keys?
3. **Mathematical & Lean soundness:** Inspect every proof in `ErdosPowerfulFromAbc.lean` and `AbcConjecture.lean` for edge cases, subtle vacuity, missing `sorry`/axiom/warning traps, or mismatched claims in docstrings vs Lean statements.
4. **Prose & hygiene check on `DRAFT_ATLAS_59229_REPLY.md`:** Confirm `0` em dashes, `0` Meta CLA mentions (contributor already signed it, must NOT be mentioned!), `0` internal IDs, `0` `/home/` paths, and accurate description matching the actual Lean code.

### Output Verdict
Write a crisp review (`<= 45` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REVIEW_W21_ATLAS_59229_OPUS.md`
starting with **`VERDICT: PASS`** or **`VERDICT: CHANGES_REQUESTED`**, followed by exact blocking issues (with `file:line`) if any, and non-blocking notes if any.
