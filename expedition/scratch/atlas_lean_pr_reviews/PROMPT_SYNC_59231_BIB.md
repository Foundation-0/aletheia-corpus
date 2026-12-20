# Bridge & Bibliography Sync + Summary Finish for `atlas-lean` PR `#59231`

Your previous commit `ffeb4b6713` on `feat/erdos-367-935-393-from-abc` in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59231` already passed `leanchecker -v` across all 7 modules and 42 axiom checks, and wrote `PR_59231_BODY.md`.
Meanwhile, the frozen shared `abc` bridge in PR `#59233` was updated to conform strictly to `docs/contributing/sources.md:45–59` (`docs/references.bib` citation keys `[citation (locator)][key]`).

## Required Reading
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/SHARED_CONTRACT.md` (read ALL 70 lines, especially the new sha256 `d7dc2b8d84904e29e6a541e2b49e7bf8187402e494a8db8d14b1ccdaf0def599` and **Rule 6: Bibliography**!).
2. `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59231/docs/contributing/sources.md` (lines 45–59 on `docs/references.bib` and `[citation (locator)][key]`).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/PR_59231_CONTEXT.md`.

## Steps (Fast & Complete)
1. **Sync the shared bridge verbatim:** Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/SHARED_ABC_BRIDGE.lean` to `library/MathlibExt/NumberTheory/AbcConjecture.lean` and verify `sha256sum` equals `d7dc2b8d84904e29e6a541e2b49e7bf8187402e494a8db8d14b1ccdaf0def599`.
2. **Sync `docs/references.bib` per Rule 6:** Insert the exact verbatim `chan2023powerful` and `granville2002abc` entries at the exact sorted positions specified in `SHARED_CONTRACT.md`. Also audit `library/MathlibExt/NumberTheory/ErdosPowerfulBlocksFromAbc.lean` (and any other new/modified Lean files in this PR) for bibliography compliance per `docs/contributing/sources.md:45–59` — if any paper cited in `References` or `Source` paragraphs is missing from `docs/references.bib` or lacks `[citation (locator)][key]`, add the entry cleanly in sorted order and use `[citation (locator)][key]`.
3. **Verify everything cleanly:**
   - Recompile changed modules into `/tmp/atlas_59231_olean` with `v4.36.0` `$LEAN` (`LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"`, `LEAN_PATH="/tmp/atlas_59231_olean:$BASE/.lake/build/lib/lean:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"`).
   - Run `"$LEAN_SYSROOT/bin/leanchecker" -v` on every changed/added module -> EXIT 0.
   - Run `#print axioms` on every public theorem -> `[propext, Classical.choice, Quot.sound]` only.
   - Run ALL repo checks (`import_policy.py`, `check_copyright.py --all`, `check_quoted_passages.py`, `check_health.sh`, `check_public_references.py`, plus any bib checker in `scripts/`).
   - Confirm zero leaks (no `[REDACTED_SECRET:unix_home_path]`, no internal IDs, no AI model/CLI/vendor names, NO AI co-author trailer in `git log`).
4. **Commit locally (DO NOT PUSH!)** on `feat/erdos-367-935-393-from-abc` (ensure `git status` is 100% clean).
5. **Update/Write Deliverables:**
   - Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/PR_59231_BODY.md` if needed (`apros`-compliant, includes `Graph:` + required `Place:` lines including Contract Rule 5, zero model/CLI/vendor names).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/FIX_59231_SUMMARY.md` (`<= 35` lines: commit SHA, files changed, bridge sha256 `d7dc2b8d8490...`, `leanchecker -v` & `#print axioms` & repo-check receipts, item-by-item mapping to `zibo-yang`'s comments).
