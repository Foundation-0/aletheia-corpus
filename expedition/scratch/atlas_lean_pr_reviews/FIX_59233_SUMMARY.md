# #59233 fix summary (local only; not pushed)

- Worktree `atlas-wt-59233`, branch `feat/fermat-catalan-beal-from-abc`
- New commit `438a2692707e8eb8a2f2fe94255119f71b636c91` on top of PR head `ed30eb09de77` (no history rewrite of the pushed head)
- Files (4 changed, +421/-43):
  - A `library/MathlibExt/NumberTheory/AbcConjecture.lean` (258 lines)
  - M `library/MathlibExt/NumberTheory/FermatCatalanBealFromAbc.lean` (174 lines)
  - A `library/tests/MathlibExtTest/NumberTheory/AbcConjecture.lean` (44 lines)
  - A `library/tests/MathlibExtTest/NumberTheory/FermatCatalanBealFromAbc.lean` (46 lines)
- `SHARED_ABC_BRIDGE.lean` sha256 `5a8fbc3030f6103f76d338b10090e04e83d338380fa1f564598be7b62cf2db63` (= repo file)

## Receipts (Lean v4.36.0 toolchain, Mathlib v4.36.0)
- `leanchecker -v`: `MathlibExt.NumberTheory.AbcConjecture` EXIT=0; `MathlibExt.NumberTheory.FermatCatalanBealFromAbc` EXIT=0;
  `MathlibExtTest.NumberTheory.AbcConjecture` EXIT=0; `MathlibExtTest.NumberTheory.FermatCatalanBealFromAbc` EXIT=0
- `#print axioms` = `[propext, Classical.choice, Quot.sound]` for all 10: `abcConjectureNat_iff_finite`, `abcConjecture_iff_nat`,
  `abcConjecture_iff_finite`, `AbcConjecture.nat`, `AbcConjectureNat.abcConjecture`, `AbcConjecture.finite`,
  `AbcConjectureFinite.abcConjecture`, `AbcConjecture.finite_le`, `fermat_catalan_of_abc`, `beal_finite_of_abc`
- grep: 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`
- Repo checks: `import_policy.py` ok; `check_copyright.py --all` ok; `check_quoted_passages.py` ok (4 files);
  `check_health.sh` ok; `check_public_references.py` (commits + PR body) 0 findings
- Leak grep (Lean files, commit message, PR body): 0 home paths, 0 internal IDs, 0 model/CLI/vendor names
- Worktree clean after commit: no untracked `.lake/`, `.olean` or temp files

## Review mapping (zibo-yang, CHANGES_REQUESTED at `ed30eb09`)
1. Share abc across #59233/#59229/#59231 -> `AbcConjecture.lean`: `AbcConjecture` (= WantedExt statement),
   `AbcConjectureNat`, `AbcConjectureFinite`, proved equivalent; `finite_le` feeds Goormaghtigh. Theorems take
   `AbcConjecture` as hypothesis; `WantedExt` untouched and not imported. Contract frozen in `SHARED_CONTRACT*.md`.
2. Describe the real proof + locators + FC provenance -> Beal docstring and PR text: Beal ⊆ Fermat–Catalan set via
   `fermatLastTheoremThree`, inherits ε = 1/84 (1/12 claim removed); Granville–Tucker p. 1227 section + eq. (10);
   FC commit `052e4108…` files named, Apache "Portions adapted" header in both modules.
3. `Graph:`/`Place:` -> `Graph: new` (no planned page; abc assumed, so `abc-conjecture` not claimed); `Place:` both
   modules -> `NumberTheory/diophantine-equations/higher-degree-equations`.

Note: commit message carries no co-author trailer (zero vendor names rule). PR body: `PR_59233_BODY.md`.
