You are **independent peer reviewer #2** (`Mistral 5 Flash`, static read-only audit — do NOT modify repo files and do NOT push) reviewing `facebookresearch/atlas-lean#59233` (`feat/fermat-catalan-beal-from-abc`), whose main fix was prepared in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59233`.

### Read & Audit
1. Verbatim original review: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/atlas_59233.md`
2. Fixer report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_ATLAS_59233_FIX.md`
3. Proposed PR description & reply: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/DRAFT_ATLAS_59233_REPLY.md`
4. Actual git diff and files in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59233` (`git diff origin/main..HEAD`), PLUS verify byte-identity (`cmp`/`sha256sum`) of `library/MathlibExt/NumberTheory/AbcConjecture.lean`, `graph/references/granville2002abc.bib`, `graph/references/chan2023powerful.bib` against `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59229` and `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59231`.

### Strict Adversarial Review Checklist
1. **All `zibo-yang` review items:**
   - Per-key `graph/references/*.bib` layout replacing obsolete `docs/references.bib`, zero generated graph files modified.
   - Shared `AbcConjecture` in `MathlibExt.NumberTheory.AbcConjecture` matches `WantedExt` target token-for-token, used strictly as hypothesis, zero `WantedExt` import.
   - Clear and accurate distinction of ordered triples of powers, Fermat-Catalan vs Beal finiteness (`ε = 1/84`, allowing finitely many counterexamples, not proving Beal's conjecture itself), verified Granville & Tucker / Chan / pinned Formal Conjectures citations.
   - `Graph: new` FIRST followed on plain lines by exact `Place:` lines matching `docs/contributing/working.md`, `graph/taxonomy/`, AND identical `AbcConjecture` placement across `#59229`, `#59231`, `#59233` (`MathlibExt/NumberTheory/AbcConjecture -> NumberTheory/diophantine-equations/higher-degree-equations | abc conjecture`)!
2. **Mathematical & Lean soundness:** Inspect `FermatCatalanBealFromAbc.lean` and `AbcConjecture.lean` for any edge cases, vacuity, `sorry`/axiom traps, or docstring-vs-code mismatches. Verify `scripts/graph/fragments.py check --base origin/main` and `scripts/checks/check_public_references.py`.
3. **Prose & hygiene on `DRAFT_ATLAS_59233_REPLY.md`:** Must have BOTH a clear Proposed PR Description (carrying `Graph: new` + `Place:` lines) AND a concise Review Reply Comment, with `0` em dashes, `0` Meta CLA mentions (contributor already signed it, must NOT be mentioned!), `0` internal IDs, `0` `/home/` paths.

### Output Verdict
Write a crisp review (`<= 45` lines, zero em dashes!) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REVIEW_W21_ATLAS_59233_FLASH.md`
starting with **`VERDICT: PASS`** or **`VERDICT: CHANGES_REQUESTED`**, followed by exact blocking issues (with `file:line`) if any, and concise non-blocking notes if any.
