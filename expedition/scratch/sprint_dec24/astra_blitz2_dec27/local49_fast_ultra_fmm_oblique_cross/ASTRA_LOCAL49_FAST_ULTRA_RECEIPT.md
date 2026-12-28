# Exact matrix products and lifting tests

The [collection](deliverable/README.md) gives ten circuits, a 702-product formula with smaller fractions and two reader patches. All candidates are staged for review. Nothing was submitted upstream.

- Two symmetric 4×4 inputs at rank 32 fell from 152 to 126 integer sums and from 121 to 118 binary sums. Rank 30 fell from 186 to 157 sums with sixteen divisions by four.

- Two skew 4×4 inputs at rank 22 went from 214 direct sums to 90 with sharing and then 69. The largest absolute coefficient fell from 2 to 1. Rank 20 went from 341 to 130 to 96 sums with sixteen halvings.

- Binary 4×4 at rank 47 went from 177 to 172 with changed factors. The earlier 169 and 166 remain better. Binary 4×4×5 at rank 60 went from 817 direct sums to 232 with sharing and then 206.

- Integer 2×6×8 at rank 75 went from 307 to 301 sums. Integer 3×8×8 at rank 146 went from 487 to 485. Report 37 lists 295 and 482 among 31 claims. Its archive was unavailable.

- At 9×11×11 and rank 702 the largest denominator fell from 256 to 16 and the largest absolute numerator from 176 to 16. Fractional entries rose from 9,478 to 9,540. Both formats passed independent checks.

- The processor ran 144,000 proposals including 44,761 flips. At 2×3×3 coordinate deletion kept 109 terms. Oblique deletion kept 24, then flips gave 20. Sums fell from 102 to 97 and coefficient height from 7 to 4 at divisor eight. The known bound is 15 products and 43 sums.

- No improvement on the nine small general integer schedules. The 48-product square search used 228 sums against 200 in the starting schedule.

- All 58 fixed oblique formulas have a term whose even denominator survives factor rescaling. This rules out direct binary reduction. Seven binary maps fail modulo four, including both 60-product rectangles. The original square certificate shrank from 305 to 118 rows.

- Twelve integer controls lifted exactly. Both symmetric binary maps passed modulo four. Higher lifts remain open. No general rank lower bound follows.

- [Both catalogues](deliverable/PORTAL_EXCAVATION.md) had one branch each and no open pull requests. The audit covered 25 and 157 public repositories, 680 rank rows, 117 reduced schedules and all 58 oblique identities. Two later files reduce ranks 949 to 948 and 1,270 to 1,265.

- Reports 43 and 44 passed all five ternary checks. The submitted ranks fell from 362 to 356, 1,640 to 1,638, 906 to 905, 125 to 124 and 98 to 97. These are the submitters' results.

- Both [reader patches](deliverable/peer_contributions/) passed. Invalid sparse input and missing bounds caused eight failures before the fix. Rational conversion caused five. Neither issue invalidated the checked records.

- Offline arithmetic replay passed for 27 inputs, 33 intermediate schedules and ten final circuits. Independent checks covered 62,852 small coefficients and 1,185,921 at rank 702. All tested factor, sign and wire changes were detected.

- Lean 4.37.1 built 90 theorems with --wfail. All four modules passed --fresh. Only Init was imported. No proof gaps or custom axioms.

- Strict apros with duplicate checks passed all three documents with zero failures and zero warnings.

- All 166 entries in [SHA256SUMS](deliverable/SHA256SUMS) passed. The manifest digest is `b0c89fd41a7f76f27979951e284f9487fb72b31255ad009b9e4a2baf5350953d`.
