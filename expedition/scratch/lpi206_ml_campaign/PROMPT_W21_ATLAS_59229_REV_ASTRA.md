You are **independent peer reviewer #2** (`Codex GPT-6.3 Astra`, static read-only audit — do NOT modify repo files and do NOT push) reviewing `facebookresearch/atlas-lean#59229` (`feat/erdos-936-977-364-from-abc`), whose updated commit (`f5c17bf7ab77b809c4b84b6d0e41902a854a842b`) is in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59229`.

### Read & Audit
1. Verbatim original review: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/atlas_59229.md`
2. Fixer report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_ATLAS_59229_FIX.md`
3. Reviewer #1 report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REVIEW_W21_ATLAS_59229_OPUS.md` (note: fixer just updated `DRAFT_ATLAS_59229_REPLY.md` and amended commit `f5c17bf7ab77b809c4b84b6d0e41902a854a842b` to address all 3 blockers!)
4. Updated PR description & reply: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/DRAFT_ATLAS_59229_REPLY.md`
5. Actual git diff (`git diff origin/main..HEAD`) and files in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59229`, PLUS cross-check byte-identity (`cmp`/`sha256sum`) of `library/MathlibExt/NumberTheory/AbcConjecture.lean`, `graph/references/chan2023powerful.bib`, `graph/references/granville2002abc.bib` against `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59231` and `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59233`!

### Strict Adversarial Review Checklist (including `docs/contributing/sources.md`!)
1. **All 4 `zibo-yang` items:**
   - `Nat.IsKFull 2` used throughout (excludes 0, includes 1; `#364` indexed `n, n+1, n+2`).
   - Exact distinction of `#977` factorial variant vs main `2^n - 1`, `#364` conditional finiteness vs nonexistence/gap conjecture, verified citations & pinned Formal Conjectures (`052e41081fc7cd924311c33dbde51b56b2d6dd40`) locators with zero overclaiming under `docs/contributing/sources.md`!
   - Shared `AbcConjecture` in `MathlibExt.NumberTheory.AbcConjecture` token-identical to `WantedExt`, strictly as hypothesis, zero `WantedExt` import.
   - `Graph: new` FIRST followed by exact `Place:` lines matching `docs/contributing/working.md`, `graph/taxonomy/`, AND identical `AbcConjecture` placement across `#59229`, `#59231`, `#59233`!
2. **Mathematical & Lean soundness:** Check every declaration, proof, edge case, docstring, and check whether `f5c17bf7ab77b809c4b84b6d0e41902a854a842b` has clean diff from previous head `0b21b7b7` (did `lake build` stay valid? Note any Lean edit in `f5c17bf7`!).
3. **Repo scripts & prose hygiene:** Run `scripts/graph/fragments.py check --base origin/main`, `scripts/checks/check_quoted_passages.py --enforce`, `scripts/checks/check_public_references.py` (with final PR title and body), and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on `DRAFT_ATLAS_59229_REPLY.md`. Confirm `0` em dashes, `0` Meta CLA mentions (NEVER mention CLA!), `0` internal IDs, `0` `/home/` paths!

### Output Verdict
Write a crisp review (`<= 45` lines, zero em dashes!) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REVIEW_W21_ATLAS_59229_ASTRA.md`
starting with **`VERDICT: PASS`** or **`VERDICT: CHANGES_REQUESTED`**, followed by exact blocking issues (with `file:line`) if any, and concise non-blocking notes if any.
