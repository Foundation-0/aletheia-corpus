# Covering designs checked on 27 December 2026

All 14 cells improve on [LJCR 1.2.1](https://doi.org/10.5281/zenodo.24119701) with zero overlap with the earlier nine. Savings use the archive. Later reports are partial and n/a means no later count located.

| Cell | LJCR | Certified | Saved | Subsets | Later report |
|---|---:|---:|---:|---:|---:|
| C(19,9,6) | 574 | 550 | 24 | 27132 | 550 |
| C(31,8,4) | 615 | 614 | 1 | 31465 | 613 |
| C(35,10,4) | 441 | 438 | 3 | 52360 | 392 |
| C(35,6,4) | 4413 | 4390 | 23 | 52360 | 4404 |
| C(38,10,4) | 590 | 588 | 2 | 73815 | 535 |
| C(38,6,4) | 6011 | 6009 | 2 | 73815 | 6000 |
| C(38,7,4) | 3047 | 3046 | 1 | 73815 | 3030 |
| C(45,14,3) | 59 | 58 | 1 | 14190 | n/a |
| C(47,8,3) | 345 | 344 | 1 | 16215 | 344 |
| C(53,15,3) | 77 | 76 | 1 | 23426 | n/a |
| C(55,10,3) | 311 | 310 | 1 | 26235 | n/a |
| C(55,9,3) | 374 | 368 | 6 | 26235 | n/a |
| C(62,14,3) | 149 | 148 | 1 | 37820 | 138 |
| C(63,8,3) | 911 | 909 | 2 | 39711 | 829 |
| Total | 17917 | 17848 | 69 | 568594 | |

One orbit search gave C(19,9,6). Thirteen repairs improved archived covers. No t = 5 improvement survived. Two counts tie later reports and seven exceed smaller reports. Priority remains open.

Lean 4.37.1 with Init alone passed lake build --wfail and leanchecker --fresh -v on eight modules. Each build took at most 25.79 s and each fresh replay at most 69.43 s. The full suite exceeded two minutes. Peak process RSS was 1,036,752 KiB. All 28 design declarations printed zero axioms with `#print axioms`.

C++17 replay matched every byte. The standalone verifier and both Python oracles agreed across three modes. All 392 tamper attempts failed as expected.

The strict apros gate with duplicate checks passed both public Markdown files with zero failures and zero warnings.

All 48 sorted SHA256SUMS entries passed before and after extraction. The extracted tree matched byte for byte.

SHA256SUMS digest `a7e9f0c5b0c29c1344d8c0ea05d41bc91a4a75068d81d186e42f4f086ec6435f`

Archive SHA-256 `441a10a0bedf7b1ea4b2afa2f9b50a53c47c73c762dc6ac245f45a0c95d64d9d`
