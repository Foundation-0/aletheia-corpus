# Round-2 Fix for `atlas-lean` PR `#59233` (Addressing Peer Review `REVIEW_59233_R1.md`)

An independent adversarial peer review (`REVIEW_59233_R1.md`) verified that all 4 Lean modules compile with 0 warnings, pass `v4.36.0` `leanchecker -v`, use only standard axioms, and pass all repo checks — but raised **3 blocking documentation/bibliography findings** that we must fix cleanly before re-review.

## Required Reading
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/REVIEW_59233_R1.md` (read ALL 41 lines carefully!).
2. `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59233/docs/contributing/sources.md` (especially lines 45–59 on `docs/references.bib` and `[citation (locator)][key]` formatting, and any reference/bib verification scripts in `scripts/`!).
3. `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59233/docs/references.bib` (check existing formatting, sorting, and key conventions).

## Fix ALL 3 Blocking Findings Exactly
1. **Coprimality in prose** (`FermatCatalanBealFromAbc.lean:40–44` and `PR_59233_BODY.md:3,12`):
   - Restrict the prose cleanly to positive solutions with `gcd(A, B) = 1` (since `2^3 + 2^3 = 2^4` gives `(8, 8, 16) ∉ fermatCatalanTriples`), matching lines 152–155.
2. **Accurate Granville–Tucker attribution** (`FermatCatalanBealFromAbc.lean:38,49` and `PR_59233_BODY.md:18`):
   - Credit Granville–Tucker (p. 1227, eq. (10)) accurately for the conditional finiteness argument for equal exponents; note honestly that they leave eq. (10) as an exercise and require an explicit bound plus further computation to conclude FLT by this route.
3. **Required bibliography format (`docs/references.bib` + `[citation (locator)][key]`)**:
   - Follow `docs/contributing/sources.md:45–59` to the letter!
   - Add the Chan (JIS Vol. 26) and Granville–Tucker (Notices AMS 2002) entries to `docs/references.bib` in the exact style/order of `docs/references.bib`.
   - Use `[citation (locator)][key]` in both module references and `Source` paragraphs of `AbcConjecture.lean` and `FermatCatalanBealFromAbc.lean` (verify with `scripts/check_quoted_passages.py` and any bib/reference check scripts in `scripts/`!).
   - **Re-freeze `SHARED_ABC_BRIDGE.lean` and update `SHARED_CONTRACT.md` + `SHARED_CONTRACT_FULL.md`** with the new `sha256sum` AND the exact verbatim BibTeX entry for Chan (so sibling PRs `#59231` and `#59229` can sync `AbcConjecture.lean` + the identical Chan BibTeX entry cleanly!).

## Verification & Clean Commit (DO NOT PUSH!)
1. Recompile modified modules into `/tmp/atlas_59233_olean` with `v4.36.0` `$LEAN` (using `BASE="$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo"`, `PKG_PATHS=$(printf "%s:" "$BASE"/.lake/packages/*/.lake/build/lib/lean)`, `LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"`, `LEAN_PATH="/tmp/atlas_59233_olean:$BASE/.lake/build/lib/lean:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"`).
2. Run `"$LEAN_SYSROOT/bin/leanchecker" -v` on all 4 modules (`MathlibExt.NumberTheory.AbcConjecture`, `MathlibExt.NumberTheory.FermatCatalanBealFromAbc`, and both test modules) -> confirm EXIT 0.
3. Run `#print axioms` on all 10 public declarations -> confirm only `[propext, Classical.choice, Quot.sound]`.
4. Run ALL repo checks (`import_policy.py`, `check_copyright.py --all`, `check_quoted_passages.py`, `check_health.sh`, `check_public_references.py`, plus any bib/citation checker in `scripts/`).
5. Verify ZERO leaks (zero `[REDACTED_SECRET:unix_home_path]`, zero internal tracking IDs, zero AI model/CLI/vendor names in code, commit message — NO co-author trailer! — or `PR_59233_BODY.md`).
6. Commit cleanly on `feat/fermat-catalan-beal-from-abc` (you may amend `438a269` OR add a clean commit on top; do NOT push!).
7. Update `PR_59233_BODY.md` (`apros`-compliant) and `FIX_59233_SUMMARY.md` (`<=35` lines, including the new commit SHA and new `SHARED_ABC_BRIDGE.lean` `sha256sum`).
