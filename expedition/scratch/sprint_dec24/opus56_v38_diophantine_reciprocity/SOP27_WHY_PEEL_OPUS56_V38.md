# SOP-27 Recursive Why-Peel (T1-T4 False-Bedrock Sieve)

Scope: four key mechanisms, peeled to bare operators. Labels stripped; each
layer tagged CERTIFIED (proved + reproduced) or OPEN_BOUNDARY (not proved).

## 1. Why d = 34 (2 * 17) evades both congruence obstructions yet has no negative-Pell solution

- T1: 4 does not divide 34, and no prime q = 3 (mod 4) divides 34 (odd factor
  17 = 1 (mod 4)). Both local obstructions are silent.
- T2: the obstructions are only necessary conditions from local residue
  symbols (-1/d); they test whether -1 is a square modulo each prime power
  dividing d. They say nothing about global class-group structure.
- T3 (exact structural gap): solvability of x^2 - d y^2 = -1 is equivalent to
  the narrow class group of Q(sqrt(d)) having trivial 2-torsion (ordinary and
  narrow class numbers coincide). For d = 34 the period of sqrt(34) is 4
  (even), so the fundamental unit has norm +1 and the negative equation is
  insoluble. Genus theory / the Redei matrix on class-group 2-torsion decides
  this; local residue conditions cannot see it.
- T4 (false bedrock sieved): "passes all local tests => negative Pell solvable"
  is FALSE. Certified counterexamples below 200: 34, 146, 178, 194.
- Verdict: CERTIFIED (no_negative_pell_34, proved by comparing a supposed least
  negative solution with the least positive (35, 6)); the general genus-theoretic
  characterization is OPEN_BOUNDARY.

## 2. Why d = 61 positive minimality is certified by scanning only 3,804 values

- T1: least negative (29718, 3805); least positive (1766319049, 226153980).
- T2 (operator): Brahmagupta-Bhaskara composition; squaring a norm -1 solution
  gives norm +1: (x + y*sqrt(d))^2 = (x^2 + d y^2) + 2xy*sqrt(d).
- T3 (why the scan suffices): every positive solution is a power of the least
  one (solutions_are_powers); every negative solution is an odd power of the
  least negative one (negative_solutions_are_odd_powers). Hence the least
  positive solution is exactly the square of the least negative one
  (fundamental_of_negative). Scanning y = 1..3804 excludes any smaller
  negative solution; squaring certifies positive minimality with no search up
  to y = 226,153,980.
- T4 (compression): search cost drops from ~2.26e8 candidate y values to 3,804
  (a factor of 59,436x).
- Verdict: CERTIFIED (pos_61, neg_61; kernel-checked 29718^2 - 61*3805^2 = -1
  plus the 3,804-value scan; independently reproduced).

## 3. Why Euclidean division in Z[i] and Z[omega] plus reciprocity determine prime splitting, and where it fails

- T1: rounded division leaves 2 N(r) <= N(b) in Z[i] (gaussian_division) and
  4 N(r) <= 3 N(b) in Z[omega] (eisenstein_division).
- T2 (operator): a Euclidean norm implies UFD; in a UFD, prime splitting is
  read off from whether the defining polynomial has a root mod p.
- T3 (why reciprocity enters): -1 is a square mod p iff p = 1 (mod 4), and
  -3 is a square mod p iff p = 1 (mod 3), the supplementary laws plus
  quadratic reciprocity. So p splits in Z[i] iff p = 1 (mod 4), stays
  irreducible iff p = 3 (mod 4); p splits in Z[omega] iff p = 1 (mod 3),
  stays irreducible iff p = 2 (mod 3).
- T4 (the wall): at d = -5, Z[sqrt(-5)] is not a UFD
  (6 = 2*3 = (1+sqrt(-5))(1-sqrt(-5))), the norm is not Euclidean, and
  splitting is governed by the class group (class number 2), not by residue
  symbols alone. The reciprocity criterion cannot be extrapolated past the
  UFD wall.
- Verdict: CERTIFIED for Z[i], Z[omega] (gaussian_irreducible_iff,
  eisenstein_irreducible_iff, sum_two_squares_iff, loeschian_iff); the d = -5
  failure is OPEN_BOUNDARY (not formalized here).
## 4. Why naive continued-fraction inequalities fail; the exact 2s > q_{n+1} barrier

- T1: the naive claims "denominators grow strictly" and "a closer fraction has
  s > q_n" are false.
- T2 (counterexamples): q_0 = q_1 = 1 when a_1 = 1; and 1/1 is closer to
  x = 2/3 than 0/1 is, yet s = 1 is not > q_0 = 1.
- T3 (exact barrier): if r/s is strictly closer to x than p_n/q_n, then
  2 s > q_{n+1} (closer_needs_larger_denominator), and 2 s = q_{n+1} + 1 is
  attained (barrier_sharp), so the constant 2 is optimal. Correct monotonicity:
  denominators never decrease, and grow strictly from q_1 on.
- T4 (false bedrock sieved): "closer => s > q_n" is FALSE; the true threshold
  is q_{n+1}/2, not q_n.
- Verdict: CERTIFIED (best_approximation, closer_needs_larger_denominator,
  barrier_sharp, semiconvergent_barrier proved; reproduced over 81,728 comparisons).

## Next-wave formalizations (2 concrete proposals)

1. Universal Pell existence for every nonsquare d via Dirichlet pigeonhole
   (|x^2 - d y^2| < 1 + 2*sqrt(d) infinitely often, then a box principle
   extracts a norm-1 unit), plus the narrow class group / Redei-matrix
   characterization of negative-Pell solvability, closing the d = 34 gap.
2. The general palindrome theorem for the period of sqrt(d) (assumed, proved
   only for d < 200) and the converse of the three-square theorem (every n not
   of the form 4^a(8b+7) is a sum of three squares; checked only up to 2000).
