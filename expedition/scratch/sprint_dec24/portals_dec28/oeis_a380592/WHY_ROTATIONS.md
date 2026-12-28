# Why rotation can check scores

## From phases to fixed fixtures

T1. A tempting shortcut treats a fixed result as a fixed final table. Every permutation already fixes the tied table. This prototype counts everything. With two teams, swapping labels exchanges the two directed fixtures. Three of the nine assignments are fixed, all tied. With three teams a rotation fixes nine assignments but 27 are tied.

T2. Choose independent cyclic rotations on disjoint blocks whose sizes are powers of the prime p. The group has order a power of p. Orbit sizes divide that order. For one specified score, all nonsingleton orbits disappear modulo p. The implementation picks a partition in the base p coordinate system at `rotations.py:9`.

T3. Invert the compression. A fixed assignment gives one result at each nonzero internal distance and one result per ordered pair of blocks. Independent rotations reach every pair of endpoints in distinct blocks. Inside a block, distance is preserved and determines the orbit. Repeating the recorded result on each orbit is the unique inverse. A simultaneous rotation alone would retain relative phase across equal blocks.

T4. The certificate for each residue is an exact count of the fixed assignments. `rotations.py:21` and `rotations.py:38` implement the cross fixtures and within-block multiplicities. The trust boundary is the stated orbit argument, Python integer arithmetic and the connection between the program and the formula. Agreement modulo several small primes cannot imply equality above their product.

## Same internal gain

T1. The first tooling check is too weak. Summing the possible internal patterns once instead of independently for each block accidentally agrees in several small moduli. For four blocks of size five the incorrect factor gives 81, or 1 modulo 5. The correct sum of fourth powers is 0 modulo 5. This is a non-vacuous check since a(4) is 3 modulo 5.

T2. Change basis to gain above the all-draw score. For k blocks of size p, block i has gain h_i + p j_i, where h_i counts decisive internal distances and j_i is the gain against the other blocks. Here j_i may be negative for an individual block. Only a common j is constrained to be nonnegative. `internal_score` at `Blocks.lean:24` bounds h_i, and `equal_scores_iff` at `Blocks.lean:35` proves the equality criterion in terms of total external points.

T3. Invert a common gain by division by p. The unique remainder h must be shared, but the internal words with that h can differ across blocks. Keeping their k independent choices yields the coefficient theorem in `RESULTS.md`. A Stage 1 kill gate is the four-block factor above. Dropping the bound h < p causes the collision (p,0) and (0,1).

T4. The proved Lean lemma covers this arithmetic for lists of outcomes. The group action and counting theorem still need a proof in Lean. The next useful theorem is the equivalence between fixed assignments and orbit words. A Stage 1 kill gate is a two-block example with independent rotations and opposite venues. If one can vary a relative phase while fixing both rotations, the equivalence fails.

## From sparse evidence to growth

T1. An implementation bottleneck gives no upper bound sharper than the sample space. Fitting a growth curve through twelve counts is a false-bedrock risk. The upper bound uses assignment mass. The lower bound in `BOUND.md` constructs actual tied assignments.

T2. Change coordinates again. Balanced rectangles impose equal symbol counts along both axes, enough to fix the total points of every participant in that rectangle. A recursive split covers every fixture outside the small groups except those involving at most eleven remaining teams.

T3. The dual check is to undo the shifts of the three strips. This recovers each input triple, proving injectivity. The higher-order issue is simultaneous balance for leftover teams. Check every residue with `remainders.py:4`. When the remainder is 11 the internal degree is two and the marked cycle deletion fails. The separate unmarked cycle repairs this case.

T4. The theorem fixes the leading logarithmic rate. It does not give a relative error estimate for the probability of a tie. A kill gate for any claimed polynomial correction is a matching upper bound on the probability, which the rectangle construction does not supply.

## Self-peel

Q1. The universal attractor here is equality of scores. Relabelling preserves that event, but does not force identical assignments. Rotations keep precisely the histories that are constant on fixture orbits.

Q2. The erasure boundary is the choice of group. Changing independent rotations to simultaneous ones changes the internal coordinates needed for reconstruction. Counting only whole blocks without the distance data fails even on a single prime block.

Q3. The same collision can expose different errors. `endpoints.py:7` counts weighted cycles, while `endpoints.py:19` uses cancellation of opposite win vectors. Neither depends on a choice of pivot. A disagreement at either endpoint defeats a stronger interpretation of the modular evidence. Only the separate large-prime reconstruction certifies all the digits independently through ten.
