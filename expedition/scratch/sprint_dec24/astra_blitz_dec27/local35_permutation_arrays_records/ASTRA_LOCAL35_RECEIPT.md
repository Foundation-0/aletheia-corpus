# Permutation arrays, 27 December 2026

Each array uses an explicit list. The identity group gives one row per coset. Each block uses a grid of side p with r added letters.

| (n, d) | Prior | Certified | Gain | (p, r) | Upper |
|---|---:|---:|---:|---|---:|
| (52, 51) | 260 | 288 | 28 | (7, 3) | 2652 |
| (123, 122) | 792 | 1200 | 408 | (11, 2) | 15006 |
| (124, 123) | 792 | 1200 | 408 | (11, 3) | 15252 |
| (171, 170) | 1368 | 2016 | 648 | (13, 2) | 29070 |
| (172, 171) | 1368 | 2016 | 648 | (13, 3) | 29412 |
| (175, 174) | 1225 | 2016 | 791 | (13, 6) | 30450 |
| (291, 290) | 3570 | 4608 | 1038 | (17, 2) | 84390 |
| (292, 291) | 3570 | 4608 | 1038 | (17, 3) | 84972 |
| (295, 294) | 3570 | 4608 | 1038 | (17, 6) | 86730 |
| (296, 295) | 3570 | 4608 | 1038 | (17, 7) | 87320 |
| (297, 296) | 3570 | 4608 | 1038 | (17, 8) | 87907 |

Prior takes the better of the December 4 table and the December 13 finite construction. See deliverable/sources.json.
Optimality and priority beyond the sources checked on 27 December 2026 remain open.

Lean 4.37.1, Init only. Both lake build --wfail and leanchecker --fresh -v Records returned 0.
All 31 `#print axioms` checks reported zero axioms, including 11 bounds and the coset theorem. Peak resident memory was 679,472 KiB.

C++17 replay matched all 11 arrays byte for byte. Both Python checks matched counts.txt in all three modes.
Each pass tested 60,646,128 pairs across 31,776 rows. All 264 tamper runs rejected the input.
The strict apros gate with duplicate checks gave 0 failures and 0 warnings across four files.

SHA256SUMS covers 31 files. Both checksum runs returned 0. The clean extraction matched byte for byte.
Manifest SHA-256 `c24539d693e7c0d196410cafbe458bd3937ae98cabdd3e116bfb0d841ba2da6c`

Archive SHA-256 `2f995d62b82007127f0b5301a7cd089fe9848832b31a6ed0235286dbe8aa8bfa`
