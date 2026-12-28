# SOP-27 Recursive Why-Peel: Laver Tables Tower

Blinded audit. Labels stripped to bare mathematical operators. Each surprise peeled
through the T1-T4 false-bedrock sieve. Tag: CERTIFIED (proved in the deliverable) or
OPEN_BOUNDARY (stated but not proved, or beyond current scope).

## Peel 1: Why cyclic left-distributive tables exist iff N = 2^m

- Observation: a cyclic table on N elements with a*1 = a+1 (mod N) and left
  distributivity exists only when N is a power of two.
- T1 (Is the "surprise" just a definition?): No. The condition a*1 = a+1 forces a
  specific row structure; left distributivity then constrains N arithmetically.
- T2 (Does a trivial counter-example exist?): For N=3, the forced table fails the law
  on an explicit triple. No small non-power-of-two works.
- T3 (Is a stronger claim hiding?): The "only if" direction is the surprising one.
  The period of 1 must divide N and be a power of two; chaining periods across the
  tower forces N itself to be a power of two.
- T4 (What is the false bedrock?): Assuming any cyclic group order works. The
  bedrock is: left distributivity + cyclic successor forces 2-adic structure.
- Tag: CERTIFIED (cyclicLD_exists_iff, proved for every N > 0).

## Peel 2: Why codes are 2^m - 2^k (not 2^k) and composition needs the shift

- Observation: the idempotents of the composition monoid are 2^m - 2^k, and
  composition is a o b = a*(b+1) - 1, not a*b.
- T1: Not definitional. The naive guess 2^k fails: in A_3 the elements 1, 2, 4 all
  have period 4, not the predicted 2^(m-k).
- T2: Direct computation confirms 2^k does not have the expected period.
- T3: The stronger truth: the code e_k = 2^m - 2^k has period exactly 2^k, and
  rows act on codes by shifting the index. The shift in composition falls out of
  requiring c*x = a*(b*x) for all x.
- T4: False bedrock = "positions are numbered by 2^k." The real bedrock: positions
  are numbered by complement masks (negated powers of two), because the row action
  moves the zero-bit boundary, not the one-bit boundary.
- Tag: CERTIFIED (per_code, idem_iff, isComp_iff, succ_comp; ZSC spot check
  confirms periods [1,2,4,8] for codes vs [4,4,4] for raw 1,2,4 in A_3).

## Peel 3: Why the unit as successor unifies finite A_m and the limit

- Observation: a digit formula looking only at nonidentity idempotents is vacuous at
  position m-1 of A_m. Allowing the unit (0 = 2^m) as the next position fixes it.
- T1: Not definitional; the vacuity is a genuine gap in the naive formula.
- T2: In A_m, position m-1 has no larger nonidentity idempotent, so "next" is
  undefined without the unit.
- T3: The stronger claim: one single set of constant-free formulas (order,
  successor, divisibility, digits, 2^k, addition) works uniformly in every A_m and
  in the inverse limit, because both are instances of one structure.
- T4: False bedrock = "finite and infinite need separate formulas." The bedrock is:
  the unit is the top idempotent in finite tables and the limit's successor chain
  never terminates, so admitting it as a successor candidate unifies both.
- Tag: CERTIFIED (A.next_iff, Lim.next_iff, A.digitNum_top exposes the vacuity,
  Reading.* provides the uniform instance).

## Peel 4: Why maximal-mask period product hits equality iff both are maximal

- Observation: for a + b = 2^m - 1 (complementary masks), p(a)*p(b) divides 2^m,
  with equality iff both a and b are maximal.
- T1: Not definitional; maximality is defined via the composition action reaching
  all supersets, and the period condition is a separate characterization.
- T2: Python confirms the product law and the equality condition on all tables to
  A_8; counts of maximal masks match the certified sequence.
- T3: The stronger claim: maximal iff period = 2^(zeros of a). This ties a
  combinatorial property (mask coverage) to an arithmetic one (period length).
- T4: False bedrock = "period product is always tight." The bedrock: complementary
  masks partition the m bit-positions; the period of each side is bounded by 2 to
  its zero-count, and the product bound 2^m is tight exactly when both sides
  saturate their individual bounds.
- Boundary (OPEN_BOUNDARY): the exact line between what is proved here (Init-only
  first-order addition and definability in finite A_m and the limit) and full
  second-order arithmetic (N, P(N)) with unbounded-period independence / rank-into-
  rank I3. Proved: first-order addition of positions via maximal-mask splits, the
  bijection with 2-adic integers, and an exact equivalence for unbounded periods
  (Lim.period_one_unbounded_iff) with neither side proved. Not proved: unbounded
  growth of the period of 1 (needs a large cardinal), multiplication of positions,
  and the full second-order interpretation. The boundary is precisely: first-order
  addition over positions is CERTIFIED; second-order comprehension over arbitrary
  position sets is CERTIFIED in the limit (Lim.comprehension); but multiplication
  of positions and the independence of unbounded periods from primitive recursive
  arithmetic are OPEN_BOUNDARY.
- Tag: CERTIFIED for the product law and maximality criterion (A.maximal_iff_per,
  A.per_mul_per, A.partition). OPEN_BOUNDARY for the second-order gap.

## Peel 5: Why A_1 breaks single-entry rigidity (2 survivors) while A_2, A_3 are rigid

- Observation: changing one entry of A_1 can preserve left distributivity (exactly
  two survivors, both in the column of 1); A_2 and A_3 admit zero survivors.
- T1: Not definitional; rigidity is a genuine combinatorial property.
- T2: Exhaustive check confirms 2 survivors in A_1, 0 in A_2, A_3, A_4.
- T3: The stronger claim: for every m, changing any entry outside the column of 1
  breaks the law (A.mutate_not_LD). The column of 1 is special because a*1 = a+1
  already pins it down only up to the recurrence, leaving slack in A_1 (which has
  only 2 elements).
- T4: False bedrock = "rigidity is uniform across all tables." The bedrock: A_1 is
  too small for the distributive law to constrain the column of 1 uniquely; from
  A_2 onward the law propagates enough constraints to lock every entry.
- Tag: CERTIFIED for A_2, A_3 (Lean: A.mutate_two, A.mutate_three) and for the
  non-unit-column claim for all m (A.mutate_not_LD). CERTIFIED for A_1 (A.mutate_one,
  ZSC confirms 2 survivors). OPEN_BOUNDARY for the column of 1 in A_m for m >= 4
  (Python covers A_4; Lean does not).

## Cross-domain bridges

- The action of rows on position codes (a * e_k = e_(act a k)) is the finite
  counterpart of an elementary embedding moving its critical points. CERTIFIED as a
  finite combinatorial shadow; the large-cardinal original is OPEN_BOUNDARY.
- The bijection of the limit with 2-adic integers (Lim.digits_bijective) bridges
  self-distributive algebra and p-adic number theory. CERTIFIED as a set bijection
  compatible with residues and successor; no ring structure claimed.
- Maximal-mask splits encoding addition of positions bridge mask combinatorics and
  first-order arithmetic. CERTIFIED for addition; multiplication is OPEN_BOUNDARY.

## Two falsifiable next-wave formalizations

1. Full first-order multiplication of positions in the limit: define i*j = k by a
   constant-free formula in the same Reading structure, prove it total in the limit
   and partial in A_m with an explicit overflow condition, and verify against the
   Python model for m <= 4. Falsifiable: if no such formula exists, the addition
   formula's success is isolated and the second-order interpretation fails.
2. Elementary rigidity in the limit (L): prove that every endomorphism of the
   inverse limit fixing 1 is the identity, using only the certified finite rigidity
   plus the universal property, without any large-cardinal assumption. Falsifiable:
   a nontrivial endomorphism constructed in Python on a finite truncation that
   lifts would refute it.
