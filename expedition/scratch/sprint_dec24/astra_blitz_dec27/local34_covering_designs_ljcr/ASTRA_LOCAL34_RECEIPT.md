# Covering designs verified on 27 December 2026

Gordon froze LJCR after 1 March 2026. The final release is [version 1.2.1](https://doi.org/10.5281/zenodo.24119701). Direct access to Acerbi's full current table was blocked. The comparisons use the archive and the later results found. World priority remains open.

| (v,k,t) | LJCR | Best checked | Certified | Gain vs LJCR | Gain vs checked | Schönheim | Subsets |
|---|---:|---:|---:|---:|---:|---:|---:|
| (19,7,5) | 703 | 660 | 654 | 49 | 6 | 554 | 11628 |
| (20,7,5) | 977 | 977 | 972 | 5 | 5 | 852 | 15504 |
| (20,8,6) | 1979 | 1979 | 1644 | 335 | 335 | 1385 | 38760 |
| (21,8,6) | 2888 | 2888 | 2614 | 274 | 274 | 2237 | 54264 |
| (43,5,3) | 1390 | 1390 | 1330 | 60 | 60 | 1265 | 12341 |
| (44,5,3) | 1469 | 1468 | 1368 | 101 | 100 | 1329 | 13244 |
| (45,5,3) | 1582 | 1582 | 1501 | 81 | 81 | 1485 | 14190 |
| (46,5,3) | 1688 | 1688 | 1674 | 14 | 14 | 1555 | 15180 |
| (47,5,3) | 1820 | 1820 | 1808 | 12 | 12 | 1627 | 16215 |

Two direct searches on 20 points give a 19 point link and a 21 point extension improved by annealing. A shared construction gives the five larger designs. All nine exact values remain open here.
The files contain 13,565 blocks covering 191,326 required subsets. The gains total 931 against LJCR and 887 against the comparisons in sources.json.

Lean 4.37.1 with Init alone passed lake build --wfail in 90.66 s and leanchecker --fresh -v Coverings in 168.43 s. Total time exceeded the two minute target. Peak RSS was 1,308,700 KiB.

All 18 design declarations and three shared theorems reported zero axioms with `#print axioms`.

C++17 replay matched every byte. Both Python oracles agreed across three modes and rejected 216 damaged inputs.

All four public Markdown files passed the strict apros gate with duplicate checks, zero failures and zero warnings.

All 23 SHA256SUMS entries passed locally and after extraction in a temporary directory.

SHA256SUMS digest `ac897843d2f25c3d82bde57a41de73df4c1759ffcf16b286deaa9a3a21ca2930`

ZIP SHA-256 `bd50842806d8b3c091de6695a0b2832a2527714ba032827479a11e2138d0c9eb`
