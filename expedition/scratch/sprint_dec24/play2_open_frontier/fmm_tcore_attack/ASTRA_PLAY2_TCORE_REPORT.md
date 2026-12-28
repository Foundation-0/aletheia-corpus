# Exact rank of the fixed 4×4 multiplication remainder

**The binary and integer ranks are both 17.** Holding the 32 integral products fixed, the least possible integer length is 49. This excludes every 16-product replacement of the remainder, including replacements outside the original orbit. The unrestricted integer rank of 4×4 multiplication remains open here.

## Proof and products

The binary proof tests all 255 nonzero contractions in each mode. A hypothetical 16-product decomposition gives a linear word whose weight dominates each slice rank. No such word has minimum weight at least five. At weight four the search covers 68,040 matrix factorisations in 357 symmetry orbits. All 30 remaining cases fail the exact support test.

A binary search found 17 products. Lifting through moduli four and eight gave `deliverable/data/integer17.txt`. All 512 core entries and all 4,096 ambient entries agree. The largest factor magnitude is two in both coordinate systems.

Ternary rank in the given core coordinates is 17 or 18. The binary witness has inconsistent sign equations modulo four. A separate search found 18 ternary products. Unimodular changes make the 17 integer products ternary in other core coordinates.

## Structure

The three ambient Smith forms have eight ones and eight zeros. Integer projection and embedding preserve minimum length. The rational and three-element field ranks lie between 14 and 16. The dyadic formula supplies the upper bound.

Each slice determinant is an absolutely irreducible octic over ℚ and irreducible modulo two and three. The first coordinate slice has rank four in every mode. This corrects the earlier nonsingularity claim. The centroid and pair nuclei are scalar. The element nuclei and derivation algebra vanish.

Among fractional terms alone, the three input formulas have 1, 1 and 1,023 nonempty integral subsets in shape order 444, 245, 347. Only the original remainder has all three ranks half the term count. Two integral 32-term examples in shape 444 have ranks (16,16,16).

## Verification

The independent exact verifier passed all three requested Python modes. Both seeded searches and the integer lift reproduced their witnesses. The package includes the proof, the complete determinant polynomials and the checksum manifest. The strict prose check used the repository copy of the checker because the skill script path was absent.
