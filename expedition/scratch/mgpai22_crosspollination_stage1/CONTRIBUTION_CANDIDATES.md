# Contribution candidates — Stage-1 cross-pollination assessment

Scope: independent exact verifier over hexagon-forms, gori-six, groemer-disks
(24 checks, 0 failures, pure stdlib). Checked against the sprint progress log
and each result's review notes to avoid duplicating anything already solved.

## Findings

1. Dickson sweep: all 557 admissible D <= 2000 (D = 0,3 mod 4, 9 !| D,
   D != 2 mod 3) are represented by x^2+3y^2+3z^2; zero counterexamples.
   Obstructions are sharp: D = 2 mod 3 never represented; 9 | D represented
   iff D/9 is (exact 3-adic descent). Every admissible D <= 2000 admits a
   primitive diagonal seed (imprimitive-only count = 0).
2. Quaternion bridge: Plucker 6-minor relation, weighted Lagrange identity,
   norm multiplicativity, and gcd preservation all hold exactly for all
   admissible D <= 200 in the <1, eta, i, i*eta> algebra.
3. Hurwitz mass identity weight(D)*|All(D)| = 6*H(D) (weight = 1 if 3|D else
   1/2) verified exactly for all 34 admissible D <= 120.
4. Pfaffian: det = Pf^2 and the permutation sign law Pf(P Q P^T) =
   det(P) Pf(Q) verified over 1209 skew families incl. all 720 permutations;
   skew-breaking and sign mutants correctly detected.
5. Algebraic: R = (1+sqrt3)/2 has minpoly 4R^2-4R-2, 1366/1000 < R <
   1367/1000; G = sqrt3/(2(1+sqrt3-sqrt7)) = 5/2 + (3/2)sqrt3 + sqrt7 +
   (1/2)sqrt21 with integer minpoly 16x^4 - 160x^3 - 8x^2 + 24x - 3;
   H(6) = 127 = 121 + 6 confirms the n=121 corner removal.

## Assessment

- The Pfaffian and mass-identity bridges are redundant: both are already
  formalized in the respective Lean files and checked by bundled scripts.
- The groemer constants R and G are already proposals under review in the
  sprint; re-deriving their minpolys adds no new claim.
- The genuinely non-redundant, verifiable, high-value contribution is the
  constructive Dickson-seed certificate: hexagon-forms currently *cites*
  Dickson/Sun for the diagonal representation and proves no seed existence in
  Lean; our sweep shows primitive seeds exist for every admissible D <= 2000
  and pinpoints the exact local obstructions at p = 2, 3.

## Best target

PR target: an exact, zero-dependency primitive-seed existence certificate
for all admissible D <= 2000 attached to hexagon-forms, closing the gap
between the cited Dickson theorem and the formally verified seed step.
