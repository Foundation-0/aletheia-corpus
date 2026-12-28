# Eight mixed van der Waerden lower bounds

Both bounds are inclusive. The comparison uses [Wagner, Table 3](https://hexagonmath.org/pdf/2612.09340v1#page=4), fetched on 27 December 2026.
Three rows report searches and five follow from earlier results. Exact values and priority beyond the checked sources remain open.

| Tuple | Published | Certified | Gain | AP tests |
| :--- | ---: | ---: | ---: | ---: |
| (4,4,5) | 294 | 313 | 19 | 44,148 |
| (4,5,5) | 295 | 410 | 115 | 69,088 |
| (3,3,4,4) | 167 | 202 | 35 | 33,266 |
| (3,4,4,4) | 295 | 331 | 36 | 81,015 |
| (3,3,3,3,4) | 197 | 198 | 1 | 44,786 |
| (3,3,3,4,4) | 253 | 312 | 59 | 104,005 |
| (3,3,4,4,4) | 297 | 428 | 131 | 181,263 |
| (3,4,4,4,4) | 1,051 | 1,087 | 36 | 1,078,398 |

Lean 4.37.1 used only Init. Both `lake build --wfail` and `leanchecker --fresh -v Bounds` passed in 59.94 seconds combined.
Peak memory was 635,804 KiB. All eight `#print axioms` reports showed zero dependencies.

Two C++17 replays per witness matched byte for byte. The direct scans covered 1,635,969 colour-specific progressions.
Each Python oracle produced identical output in three modes. The second tested 78,901 eligible pairs.
Each rejected 34 forced progressions, eight truncated files and eight invalid digits.

The strict apros gate with duplicate checks passed all four public documents with zero failures and warnings.

All 24 entries in SHA256SUMS passed. The extracted tree matched byte for byte and passed the audit again.
SHA256SUMS has SHA-256 `42cc72e6a5c78ef4f035b6e4d1b3cdf76f1e9745dced4251429103af5b16222c`.
The archive has SHA-256 `4b7956cbb2235833152b20e31798d97fe710fb6c5e55992a015efeec9371bbcd`.
