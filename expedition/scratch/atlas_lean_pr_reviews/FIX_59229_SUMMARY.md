# #59229 final fix summary (local only; not pushed)

- Worktree `atlas-wt-59229`, branch `feat/erdos-936-977-364-from-abc`
- New head commit `c91688eb47a7bd80dc3ef6ac96bfe4ee5dbbf7f5` (single clean squashed review-fix commit directly on top of pushed PR head `229d79fd83`)
- Both commits authored and committed by `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`; zero AI trailers; zero internal review labels; NOT pushed
- Changed vs base `90a31f493077b2db5adb070acf5cc9507a269a68`: 3 files (`docs/references.bib`, `library/MathlibExt/NumberTheory/AbcConjecture.lean`, `library/MathlibExt/NumberTheory/ErdosPowerfulFromAbc.lean`)

## Fixes included
- Reuse `Nat.IsKFull 2` (excluding `0`, including `1`) and index #364 as `n, n+1, n+2`
- Shared `MathlibExt.NumberTheory.AbcConjecture` bridge (sha256 `d7dc2b8d84904e29e6a541e2b49e7bf8187402e494a8db8d14b1ccdaf0def599`, byte-identical to `SHARED_ABC_BRIDGE.lean`) + matching `chan2023powerful` and `granville2002abc` entries in `docs/references.bib`
- #977 Murty–Wong attribution: added `murty2002abc` entry in alphabetical order in `docs/references.bib` and cited `[M. Ram Murty and Siman Wong, ... (2002, pp. 43–54)][murty2002abc]` in module References and `#977` `Source` paragraph (matching Formal Conjectures `erdos_977.variants.factorial_of_abc`), noting the Lean proof here is derived independently
- #364 gap attribution: removed unkeyed `[Er76d]` shorthand, credited Erdős's stronger `n_{k+2} - n_k > n_k^c` gap conjecture via Bloom #364 and Formal Conjectures `erdos_364.variants.strong`, and used the fully qualified Lean name `MathlibExt.NumberTheory.ErdosProblem364StrongWanted.powerful_second_successor_gap_lower_bound`
- Formal Conjectures commit `052e41081fc7cd924311c33dbde51b56b2d6dd40` credited to `ErdosProblems/{936,977,364}.lean` in `ErdosPowerfulFromAbc.lean` and `Wikipedia/ABC.lean` in `AbcConjecture.lean`
- `PR_59229_BODY.md` cleaned of all internal review labels and aligned with all citations

## Receipts (Lean v4.36.0, repo leanOptions)
- `lean` KFull / AbcConjecture / ErdosPowerfulFromAbc: EXIT 0 each, ZERO warnings, ZERO lines >100 chars
- `leanchecker -v` MathlibExt.NumberTheory.AbcConjecture & ErdosPowerfulFromAbc: EXIT 0 each
- `scripts/check_copyright.py --all`: ok (61735 files); `scripts/checks/import_policy.py`: ok (61730 files); `scripts/checks/check_quoted_passages.py`: ok; `scripts/checks/check_public_references.py --base 90a31f493077b2db5adb070acf5cc9507a269a68 --head c91688eb47a7bd80dc3ef6ac96bfe4ee5dbbf7f5`: `findings: []` exit 0
- `git status` clean; NOT pushed
