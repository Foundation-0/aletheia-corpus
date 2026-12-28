# Blinded Independent Verification Audit — Verdict: PASS

Target: `deliverable/` (banked-SRAM gather study). All builds/tests ran inside a
disposable SSD copy; the source directory was never modified. CPU-only audit; no
device kernels were re-executed (hardware CSV/JSON consistency and the exact
integer bank-conflict oracle were verified from scratch instead).

| # | Check | Result | Exact counts |
|---|---|---|---|
| 1 | Manifest & hygiene | PASS | 29/29 sums OK in source and copy; manifest complete (29 listed = 29 present); 0 forbidden artifacts (build caches, bytecode, objects, outputs, html, weights), 0 host paths, 0 em-dashes, 0 tracking IDs |
| 2 | Proof build + fresh kernel replay + axiom sweep | PASS | pinned toolchain replayed; build 0 warnings/errors; independent fresh re-checker rc=0; 27 theorems, 5 axiom-free, 22 standard-axioms-only, 0 sorry/admit/axiom/unsafe/extern/native_decide; per-theorem axiom lines match the sealed log exactly |
| 3 | 3-mode determinism + assert scan | PASS | 3/3 interpreter modes rc=0, byte-identical outputs matching the sealed mode file and CSVs; 0 bare asserts across all 4 scripts (AST scan) |
| 4 | Independent zero-shared-code oracle | PASS | From raw timings: 2352/2352 paired rows, 1680/1680 latency rows, crossover table, 4704-hypothesis Holm family, all win/tie/loss tallies reproduced field-exact. From address formulas: 1680/1680 bank rows reproduced (naive column scan 32 passes/instruction; every other layout 0 extra passes). From power logs: 10/10 windows integrated exactly (2051 samples), all energy metrics match |
| 5 | Claim-to-artifact reconciliation | PASS | 0 mismatches across every checked number in the three documents: 7-row outcome table, crossover cells, threshold medians/ratios, paired swings 7.679/-17.867 µs with p 1/524288 -> 147/16384, occupancy 5/3/1 blocks, bank figures 10240/126976/48758784, energy table, error maxima 2.097492073582785e-6 and 15.52555934559582, 8670412800 matched words, 27 theorems, 178 width pairs |
| 6 | External writing gate | PASS | 0 failure(s), 0 warning(s) on all 3 documents (dupes + strict mode) |
| 7 | Cross-references & removal | PASS | 0 broken relative links; temp workspace removed and absence confirmed; source sums re-verified afterwards |

Defects found: 0

Notes: claims that reference runs outside the sealed artifact set (prior pruning
counts, the extrema re-run, device occupancy provenance) are not contradicted by
any artifact but are not independently reproducible from it.

Removal: the temporary workspace was removed with `chmod -R u+w` + `rm -rf` and
its absence re-verified; the source `SHA256SUMS` was re-checked afterwards:
29/29 OK, byte-unchanged. No file inside `deliverable/` was created, modified,
or deleted at any point.
