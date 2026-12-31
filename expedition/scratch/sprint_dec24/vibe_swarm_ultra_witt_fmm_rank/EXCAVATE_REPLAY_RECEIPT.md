# Excavator replay receipt

Review date: 2026-12-31. This receipt separates clean local replays from peer-reported evidence. No full-bundle PASS is claimed unless stated below.

## Current revised result


- The revised nine-file seal supports the computer-assisted bound `14 <= L_3* <= 32`. Promotion rests on the report's catalog-completeness argument, the sealed counts, and the replays below, not on interpreter parity alone.

- The complete shortest-minimal length-14 wall is `(3,5,5)` with pair ranks `(9,9,10)` or `(9,9,11)`, `(4,4,4)` with `(10,10,10)`, and `(4,5,5)` with `(9,9,10)`. An independent read-only review confirmed this enumeration.

- The binary length-16 wall remains `(4,5,5)` with ranks `(11,11,11)` or `(11,11,12)`, and `(5,5,5)` with `(11,11,11)`. Multiplication lengths 22 and 62 remain open.

- The revised prime results are `L_p*` diverges, `L_p* <= (5+o(1)) log p/log log p`, and leading constant 4 when `p = 1 mod 3`. The exact divergence rate and numerical cutoffs remain open.

## Revised archive and clean replays


- Archive SHA-256 `b891871e7b46af22430d26585681c5df1674ec026acb410a85f546bbc8111c4b`. The archive passed its integrity check, contains exactly nine files, and every archived file matches the workspace copy.

- Report SHA-256 `fa9ba74fca99e98c99787717e41efcd13c40d5906a4eb0599d22060b2f94dccd`. Main verifier SHA-256 `3435f6a2eeb786d1572afb5b39d011ad7c43850757633a0a45579101b77e76a8`. Revised flat source SHA-256 `eddde5b3c39e3a63a5ff59ea3e1f929f23464f6f7ad1e934fa1789f75111682e`.

- The current main verifier passed `-I -B`, `-I -O -B`, and `-I -B -W error` with exit 0, 0 B stderr, byte-identical stdout, and no `__pycache__`. Stdout SHA-256 is `cff043d5a7d61bcdab8715eac4c751d30f25bae1de64e57b5d6a6bebadd66bfe`, matching the revised receipt.

- The changed `grow` stream also passed all three modes with exit 0, 0 B stderr, and byte-identical stdout: 1,132 rank-8 entries and 50,679 final systems. Its stdout SHA-256 is `96d802383c353ef74ea0de51049930f8348c5654e67e5412c4bcdb946706954f`.

- The default attachment replay was started but stopped by a runtime restart before producing output. No independent PASS is claimed for that run. The sealed seven-command receipt covers it.

- The `hyper`, `three`, and `span` final streams were not independently rerun for this receipt. Their counts are covered by the sealed receipt: 392,602, 46,091, and 163,938 systems. Together with `grow`, the revised total is 653,310 including overlap.

## Binary provenance


- The earlier binary verifier SHA-256 `f1de4a729f00f0c20080b7e31adbaf24c5f00854ef0cf867dfaf670c1ed3a7cd` matches its sealed receipt. Both sealed bundle manifests passed their hash checks.

- A clean targeted replay of `(4,5;10)` exited 0 with 0 B stderr: 251 left lists, 583,615,980 list pairs, zero removals, 79,400 fixed lifts, and 19,215 adjusted lifts.

- The preliminary four-row local sieve is not the final wall. The unverified binary draft proof is excluded. The verifier later retracted its earlier statement that no sealed provenance existed.

## Rank-8 enumerator timings

Standard isolated mode, with 0 B stderr and exit 0 in every row:

| Computation | Elapsed | Result |
|---|---:|---|
| Flat E1 through `(3,5)` | 18.732 s | Prior counts reproduced |
| Flat E1 at `(4,4)` | 4.069 s | 137 templates, 8,575 hyperplanes |
| Flat E2 through `(3,4)` | 10.975 s | Prior counts reproduced |
| Pure-basis rank-8 rows `(3,4)` and `(4,4)` | 88.523 s | 27,179 and 27,871 systems reproduced |

The workloads differ. The flat enumerator was the compatible base for the rank-9 extension and is the natural base for the length-14 rank-10 attack.

## Ternary replay history and review


- The three smaller attachment commands each passed all three interpreter modes with exit 0, 0 B stderr, and byte-identical stdout.

- E1 stdout SHA-256 values are `7f4b7b110209d7f0c9e03843597d5c0fb38d8c0d5b410cd2beec6a1ef35b2fdc` through `(3,5)` and `121a7f1578ac319ca60030a0734dd232d901396a83a062892ab3b32dbafbcfde` at `(4,4)`.

- E2 stdout SHA-256 is `d3b18ef1d173ed7525dc42b01baf585b2b7c95f7c248d966008030b7772de52f`. It reports 28 and 182 catalogs, with 307 and 10,442 hyperplane tests. The revised report adopts these corrected counts. The four-point count remains 612.

- The earlier rank-9 stdout SHA-256 `40c5e489ca90da6f0b1b0741d67cfa3c946daaf61e5341c01bee21c014868276` and its 646,208 tests are superseded by the corrected seal and its 653,310 tests.

- Independent review confirmed the length-14 assignments and found one prose omission in the revised length-13 summary: `(4,4,5)` should be listed but is excluded at rank 8. The bound is unaffected.
