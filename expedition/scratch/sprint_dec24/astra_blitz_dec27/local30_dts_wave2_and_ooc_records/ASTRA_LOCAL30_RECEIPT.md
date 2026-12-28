# Fourteen shorter difference triangle sets

On 27 December 2026, 14 families improved the best public scopes located in the [review](deliverable/FINDINGS.md). Eleven cells are new to the two studies. Three improve the earlier local results by another unit.

| Gaps k | Rulers n in order | Earlier public scopes | Certified scopes |
|---:|---|---|---|
| 6 | 11, 13 | 273, 322 | 270, 319 |
| 7 | 6, 8, 12, 14 | 208, 281, 422, 498 | 207, 280, 421, 496 |
| 8 | 8, 9, 10, 12, 13, 15 | 395, 447, 497, 589, 604, 735 | 392, 446, 496, 586, 603, 734 |
| 9 | 11, 12 | 672, 746 | 671, 745 |

The overlapping cells are (11,6) at 271 to 270, (13,6) at 320 to 319 and (14,7) at 497 to 496. The public comparisons use the journal, Shearer's 2008 report and the verified list. The [snapshot](deliverable/sources.json) covers all 70 requested pairs. Optimality and publication priority remain open.

Twenty further families extend the tables. Their scopes follow in increasing order of n.

* Five gaps, n from 16 to 25, give 267, 284, 303, 320, 337, 354, 371, 388, 404, 421.
* Six gaps, n from 16 to 20, give 406, 431, 456, 482, 507.
* Seven gaps, n from 16 to 20, give 582, 619, 655, 692, 728.

The extensions and 34 derived optical codes add no record claims.

* Lean 4.37.1 with Init alone proved 34 bounds. All 40 axiom reports were empty. The build with warnings as errors and fresh replay of Rulers both exited 0.

* C++17 replay reproduced all 539 rulers. Two independent Python checks in three modes agreed with the C++ verifier on all 12,556 distances. All seven runs rejected all 680 damaged inputs, giving 4,760 rejections.

* The strict prose gate with duplicate checks reported zero failures and zero warnings on all three study documents. All 87 checksums passed in place and after extraction.

[Archive](difference-triangle-bounds.zip) · [Proofs](deliverable/lean/Rulers.lean) · [Mechanism](deliverable/WHY_PEEL.md) · [Checks](deliverable/verification.txt)

SHA-256 of [SHA256SUMS](deliverable/SHA256SUMS) is `9c901a92e47a795b73bc57d7973550bf525550d7013382dc64fd11701f453aa0`.

Archive SHA-256 is `2c9dabfbe8b8b16b31e845b4f4d723a23bfb94287c897b68aeb44f73ac7a1c6e`.
