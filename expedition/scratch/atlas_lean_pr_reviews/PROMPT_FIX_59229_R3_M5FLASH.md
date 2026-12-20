# Round-3 Surgical Docstring/Citation Fix for PR `#59229` (`atlas-wt-59229`)

You are applying the final surgical docstring, citation, and PR-body fix in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59229` (branch `feat/erdos-936-977-364-from-abc`, currently at `d84b36cbb3`). **DO NOT push or interact with GitHub. DO NOT touch `library/MathlibExt/NumberTheory/AbcConjecture.lean` (must remain SHA-256 `d7dc2b8d84904e29e6a541e2b49e7bf8187402e494a8db8d14b1ccdaf0def599`).**

Read `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59229/docs/contributing/sources.md`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/REVIEW_59229_R1.md`, and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/REVIEW_59229_R2.md` first.

Apply ALL four exact fixes cleanly:
1. **#977 Murty–Wong attribution (`Source` + `docs/references.bib`):**
   - Inspect the local Formal Conjectures file `FormalConjectures/ErdosProblems/977.lean` (find it via `find "$HOME/Projects" -path "*ErdosProblems/977.lean" 2>/dev/null | head -n 3`) and `docs/references.bib` (check whether Murty–Wong 2002 is already in `docs/references.bib`).
   - Follow `docs/contributing/sources.md` strictly: add the BibTeX entry (e.g., `murty2002abc` or exact repo convention key) in alphabetical order in `docs/references.bib` WITHOUT altering `chan2023powerful` or `granville2002abc`!
   - Update the `#977` docstring `Source` paragraph (and module References) to cite Murty & Wong in exact `[citation (locator)][key]` format: credit `erdosproblems.com/977` and `erdos_977.variants.factorial_of_abc` for the problem statement, credit Murty & Wong `[...][key]` (with exact verified locator from the paper/FC) for the conditional implication from `abc`, and note that the Lean proof here is derived independently.
2. **#936 & #364 prior-attribution check:**
   - Inspect local `FormalConjectures/ErdosProblems/936.lean` and `364.lean` (and check if any prior "abc implies finiteness" paper is credited there or in `docs/references.bib`). If a specific paper is credited for the `abc` implication, cite it in the same `[citation (locator)][key]` style; otherwise keep the clean `"derived here"` attribution.
3. **#364 gap reference + fully qualified declaration name:**
   - Remove the unkeyed `[Er76d]` shorthand from `ErdosPowerfulFromAbc.lean` (module references + `#364` docstring) and `PR_59229_BODY.md`; credit Erdős's stronger `n_{k+2} - n_k > n_k^c` gap conjecture cleanly through Bloom's Erdős Problems `#364` and the pinned Formal Conjectures declaration `erdos_364.variants.strong`.
   - Use the fully qualified Lean name `MathlibExt.NumberTheory.ErdosProblem364StrongWanted.powerful_second_successor_gap_lower_bound` in the `#364` docstring so doc-gen links resolve cleanly.
   - Ensure ZERO lines exceed 100 chars in `ErdosPowerfulFromAbc.lean`.
4. **Clean `PR_59229_BODY.md` & Commit Message:**
   - Remove ALL internal review labels (`B1`, `B2`, `B3`, `R1`, `R2`, `A1`, `A2`, `A3`) from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/PR_59229_BODY.md` (lines 52–54 and anywhere else). Keep the description and maintainer reply in crisp, direct technical prose (no first-person hype, no internal IDs, no model/CLI/vendor names, no local paths). Mention the Murty–Wong attribution for `#977` cleanly in the body/reply.

## Verification (batch into 1–2 shell commands)
- Compile `KFull`, `AbcConjecture`, `ErdosPowerfulFromAbc` fresh into `/tmp/atlas_59229_r3_olean` with Lean `v4.36.0` + repo `leanOptions` -> confirm EXIT 0 and ZERO warnings.
- Run `"$LEAN_SYSROOT/bin/leanchecker" -v MathlibExt.NumberTheory.ErdosPowerfulFromAbc` -> EXIT 0.
- Run `#print axioms` on all 12 public theorems -> `[propext, Classical.choice, Quot.sound]` only.
- Confirm `sha256sum library/MathlibExt/NumberTheory/AbcConjecture.lean` is STILL `d7dc2b8d84904e29e6a541e2b49e7bf8187402e494a8db8d14b1ccdaf0def599`.
- Run repo checks: `check_copyright.py`, `checks/import_policy.py`, `checks/check_quoted_passages.py`, `checks/check_public_references.py --base 90a31f493077b2db5adb070acf5cc9507a269a68 --head HEAD` (after commit), and `git diff --check`.
- Remove `/tmp/atlas_59229_r3_olean`.
- Commit cleanly on `feat/erdos-936-977-364-from-abc` (author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, NO AI trailers, NO `B1`-`B3` labels!).
- Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/FIX_59229_SUMMARY.md` (`<=25` lines) with new commit SHA and all receipts. DO NOT push!
