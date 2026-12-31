# Rigidity bundle repair receipt

| Finding | Fix and evidence |
| --- | --- |
| P1-1 | All 39 primary mutants, including nine in `classify(9)` probes, and all ten oracle mutants produced semantic mismatches. The gate requires complete results for both programs and the classifier. |
| P1-2 | 49 source mutants detected, 10 certificate edits refused separately, 0 source mutant crashes, and 9 injected exceptions classified as crashes. `crash_as_kill=0`. |
| P1-3 | The gate refuses unlisted files and directories at the root and below it. Probes cover links to a file and a directory, plus a nested dangling link. |
| P1-4 | The README and study report attribute the question to Jung and Lew, credit the stress, coning, matroid and subspace literature, and identify the classification and three-part proof contributed here. |
| P2-1 | The large-graph proof bounds the merged pair's Maxwell cost by convexity. The primary checks the merge threshold and the minimum ambient dimension needed for that bound. |
| P2-2 | The study report defines `N` as vertex count before first use and specifies the reduced meanings of `N` and `d`. |
| P2-3 | The boundary check requires `deficiency == max(tv, excess, 0)` for all five examples. |
| P2-4 | The primary uses `lstat` to require a regular certificate. Probes refuse a linked certificate, a dangling link and a directory. |
| P2-5 | The sealed names are `verify_bundle.py` and `RECEIPT.json`. The bundle is free of tracking terms. The host-path filter covers Unix host roots, drive paths and UNC paths. |
| P2-6 | The gate scans every Python AST. A nested file exercises refusal of bare assert, float literals and conversion, true division and negative powers. |
| P2-7 | `refuse()` counts each successful probe after checking the input tree. The run recorded 48 refusals. |

Fresh seal exited 0. Checks under `-I -B`, `-I -O -B` and `-I -B -W error` exited 0 with empty stderr and identical stdout. File inventory, mtimes and hashes stayed unchanged.
Common stdout SHA-256 `2dba3fa868e9aea5364e051a470d2755e03064d79c06afaec1d2a324a9e40fb2`.

The `0444` files and `0555` directories in the read-only copy passed with the same stdout and empty stderr. The copy was removed after restoring owner write access.
`SHA256SUMS.txt` verified 8/8 entries and covers every other regular file. apros reported 0 failures and 0 warnings. `PYCACHE=0`.
