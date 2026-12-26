# Sign determinant frontier · 11 December 2026
Local repo `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3x-maxdet-frontier` at `17ad7c8d358072b9f9a24006463624129ff90d5e`.
All values use |det X| / 2^(n−1). H counts square, divisible Gram records failing at one or more places, with isomorphic encodings possible.

| n | Local universal upper | H | C11 witness | Benchmark |
|---:|---:|---:|---:|---|
| 15 | 25,515 | 4 | 25,515 | exact |
| 19 | 3,411,968 | 16 | 3,411,968 | exact |
| 22 | 198,828,124 | 11 | 195,312,500 | published exact, local gap |
| 23 | 698,900,000 | 64 | 662,671,875 | reference matched |
| 27 | 202,300,000,000 | 145 | 198,087,192,576 | reference matched |
| 34 | 9,165,528,929,140,735 | 10 | 9,007,199,254,740,992 | reference matched |

One-Gram maxima under rational congruence and divisibility are 199,218,750 at 22 and 9,222,703,533,785,088 at 34. Dual support excludes five cases.
Two traversals agreed on 12,703 high nonblock determinants. The full eight-order catalogue has 24,423 records, 273 H. Row scores exclude both surviving nonblock levels at 23.
N0 throughout. No N1/N2 priority claim. The 23 upper is below an unaudited 699,323,635 report. All six reference determinants matched, none surpassed.
SOP-27 stops at the exact Hamming identity, within-class mod-four congruence, local classification over Q and the remaining simultaneous binary moments.
R5 rejected 268/268 inputs in Python and 268/268 in C11 in each mode, with 28 positive controls and 10 paired guard faults. ASan/UBSan clean.
Three identical transcripts `705b727b3b84f2cc89cc46823b3ec00e36f24f6af07abde067ac9d140d78c3f6`. Two search budgets recorded 13,352 factored samples including repeats.
CPU only, peak process RSS 124732 KiB. No remote, pushes, PRs or Lean/Lake builds.
`sha256sum -c SHA256SUMS` passed. Manifest SHA-256 `d676c3b924a93df75726dae50edf2fc302de79984bec34fb3ea41286cb2aed73`.
