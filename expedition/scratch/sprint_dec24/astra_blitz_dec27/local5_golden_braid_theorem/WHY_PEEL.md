# Why two readings can lose a periodic point

## Local sources and the exact operators

The starting point in `coordinator_crystal.md:6` is the rational grid. The proof at `ASTRA_STAGE1B_BEYOND_CORPUS.md:117` gives the negative norm formula and the half-power argument. The unequal-cost result at `PROOFS_AND_BOUNDS.md:242` compares coding rates. That comparison alone cannot determine a return subgroup.

The digit sum in `eim1_bare_chip_sim.py:448` uses shifts and reduction modulo 32. Its coefficients appear at `eim1_bare_chip_sim.py:510`. Fixing the low digit leaves a linear form on the other two digits. Taking those as independent coordinates and reading twice is a new observation experiment. The scheduling count in `ASTRA_STAGE1B_BEYOND_CORPUS.md:421` answers a different question.

`PiBase.lean:143` preserves an inequality under positive rescaling. `AdelicAlignment.lean:231` tests descent under an involution. Here the equivalence classes come from a kernel. A positive change of units preserves an inequality, while reducing a linear measurement modulo one can identify distinct states.

The recurrence at `ChebyshevObstruction.lean:88` specialises to the positive sign at unit denominator. `torus.py:49` iterates the Fibonacci pair. `MATHEMATICS.md:53` proves uniqueness for ordinary finite Fibonacci words. Closing the word into a cycle changes the boundary condition.

`BrocotUnimodularLattices.lean:1128` gives determinant multiplicativity. `HeritageExactOperators.lean:325` factors a difference of squares. Their roles here are integral changes of basis and an exact nonnegative square. The conic in `lean/Golden.lean:730` follows by direct expansion.

## Q1. Which part of the grid is universal?

T1. The prototype gives 144 at time 24. The full fixed set has 103,680 points. Squaring 144 would miss most of them.

T2. Strip the basis by the two invertible matrices in `lean/Golden.lean:120`. The first factor comes from the coefficients. The higher-order information is the signed determinant divided by their gcd.

T3. The sign flip replaces the previous coefficient by its negative. A falsifiable check is trace four, positive determinant and time two. Using the negative norm rule predicts first factor four. The actual first factor is two.

T4. The certificate is `smith_alg` and `torus_count` in `lean/Golden.lean:489`. Drop the nonsingularity hypothesis and each zero diagonal entry frees a circle. The trust boundary is the explicit cover at `lean/Golden.lean:369`. Ordinary real lifts give a non-vacuous interpretation.

## Q2. Where does erasure begin?

T1. Testing the denominator 32 grid alone would predict perfect recovery. The first counterexample has denominator five and appears at time four.

T2. A primitive row extends to an integer basis. In that basis the next reading on the first kernel is multiplication by the norm. Changing the complementary vector preserves the scalar action modulo the norm.

T3. In the quotient, any two states differ by a hidden point exactly when their readings agree. Taking further readings cannot bypass this obstruction. Replacing the row by $(1,0)$ restores recovery for the golden map.

T4. The theorem `Probe.loss_count` at `lean/Golden.lean:604` and the divisibility theorem `Probe.interlace` at `lean/Golden.lean:654` give an independent kill gate. A loss outside the Smith bounds would falsify the reduction. `oracles/matrix.py:27` uses minors and `oracles/quadratic.py:39` uses powers.

## Q3. How close can a collision be?

T1. Count alone leaves the metric open. The theorem `bronze_cycle` at `lean/Golden.lean:711` allows three nontrivial counts.

T2. A change of integer basis preserves area but may change Euclidean length. Return to the original coordinates before measuring. A vector one squared unit shorter than any listed minimum would violate the square identity.

T3. The inverse check is exact cancellation. Remove the nonzero trace assumption and $(1,1)$ gives a zero norm at trace zero. This kills the step from divisibility to a positive lower bound. The cross-domain transfer needs anisotropy, meaning only the zero vector has zero norm.

T4. The theorem `bronze_shortest` at `lean/Golden.lean:837` includes witnesses. The independent disk search at `oracles/quadratic.py:65` checks their lengths. For a different metric, the carry theorem `Carry.minimum` at `lean/Golden.lean:1026` gives a Hamming bound and `Carry.attain` gives equality.

The recursive check on the carry argument is to remove the digit adjacency bound. Constant digits of difference one and constant carry one then satisfy the recurrence at odd lengths. The adjacency bound rules them out. The finite orbit theorem `pisano` at `lean/Golden.lean:1179` instead needs invertibility to rewind a repeated pair.
