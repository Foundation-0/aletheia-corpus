# Which objects survive compression?

The [entry](https://oeis.org/A380592) defines the count as “Number of ways that a European soccer league tournament with n teams can complete with all teams having the same number of points.” The two saved views agree on terms and indexing. See `evidence/record.txt` for revision 35, offset 1,2, the scoring rules and linked paper. A053764 counts all assignments and A007080 counts the tied assignments without draws.

## Fixture labels

T1. A prototype that collapses the two fixtures to an unordered result gives two successes for two teams. The two ways to split the wins and the single pair of draws give three. The test at `check.py:35` visits all nine assignments.

T2. In the polynomial basis each match contributes three monomials. The square for a pair gives six exponents whose coefficients sum to nine. Evaluating all variables at one recovers the full assignment mass.

T3. Invert a pair contribution by placing its two outcomes back into the two fixture slots. Mixed outcomes have two preimages. The quota of wins alone loses information. A team with one win and one loss earns three points, while one win and one draw gives four.

T4. The certificate is the partition by the six ordered point pairs, with multiplicities 1, 2, 1, 2, 2, 1 in pivot order. The ground truth at four teams visits 531441 assignments. Joining two independent single rounds at `check.py:49` tests the same interpretation on five teams.

## Label symmetry

T1. A state count is a tooling artifact. Prefixes with different fixture histories can have the same sorted requests. An equally common error multiplies by the number of choices of a pivot, overcounting the same complete assignment.

T2. Change coordinates from points needed to points earned. In `count.cpp:206` one state counts continuations for one labelled request. In `forward.cpp:79` each histogram carries the weight of all prefixes that reached it. These sums traverse the same counting problem in opposite directions.

T3. Given a permutation between equal request multisets, relabel every remaining directed fixture and keep its result. The inverse permutation restores each fixture. Equal requests let us sort a row within a tied group only after charging its multinomial. Compare `count.cpp:135` with the direct two-game expansion at `forward.cpp:38`.

T4. The quotient preserves completion counts by bijection. Its certificate requires a complete remaining league. Drop the completeness constraint and a score alone can lose information about future opponents. On three teams, a sole remaining match between the two teams needing one point can finish requests (1,1,0). Moving one endpoint to the third team makes completion impossible.

## Cost and trust boundary

T1. Scanning all ternary strings is a prototype cost. Repeated lookups dominate even after sorting. At 11 teams the scalar run made over 2.2 billion hits at seven teams remaining (`evidence/table11.txt`). The first 12-team scalar trial was stopped after four common scores.

T2. A different basis indexes strictly increasing positions obtained by adding the coordinate index to each sorted request. The combinatorial rank makes a dense array possible. `count.cpp:156` reuses each pattern of ties and pivot sum across many arrays of actual scores.

T3. A future-back inversion asks which partial states can have any predecessor. Every deletion costs at most six points per survivor. The lower limit used in the rank follows. To bypass more lookups, one could precompute common partial rows, but a partial row must remember which opponents have already played the pivot. Losing that distinction breaks the bijection.

T4. A missing coefficient could survive small prime checks. The certificate through ten uses a product larger than the entire sample space (`check.py:72`). Above ten, the independent evidence is weaker. The exact counts rely on the recursion, bounds and implementation. The hardware measurements give no lower bound on other algorithms.

## Recursive checks

Q1. The universal rule is multiplication of independent fixture polynomials followed by coefficient extraction. The minimal axiom needed for the permutation step is that relabelling preserves the remaining fixtures and their point rules.

Q2. The erasure boundary is the first irregular set of remaining opponents. A cross-domain transfer to a partial schedule must keep the graph or its symmetries. Score histograms alone fail the three-team test.

Q3. A collision of requests is harmless for future counts. It is harmful for history counts if one erases multiplicity. The inverse in the fixture argument and the independent forward sum test both sides. A Stage 1 kill gate for a stronger theorem about arbitrary schedules is the single-edge example above.
