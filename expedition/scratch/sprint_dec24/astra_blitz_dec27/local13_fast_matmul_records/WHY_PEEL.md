# Why the fixed rank allows a cheaper circuit

## Why is this a strict gain?

The target is the full ordered product of two independent alternating matrices of order four. All three integer decompositions have 22 terms. The new program uses 54 binary sums. Counting relations among the required forms forces at least 65 and 59 sums for the two published choices of maps. The reduction is at least five even against the earlier ternary witness.

The upper bound and the comparison answer different questions. The Lean proof constructs a program for all integer inputs. The reference lower bounds follow from the proof in REPORT.md and the finite pair counts that both oracles verify. No global lower bound of 54 is known from this work.

## Why did a new decomposition help more than rescheduling?

One gate creates at most one new linear form up to sign. For the new inputs, each of the 12 distinct nontrivial forms on each side can be computed from previously available forms. The correction terms that let the algorithm use fewer products also serve as partial sums. Both input circuits therefore attain their individual fixed-map lower bounds.

The separate costs are 18, 27 and 35. Sharing brings them to 12, 12 and 30. The right input alone accounts for 15 of the 26 saved gates. For example, its wire 8 is the sum of the first input coordinate and the negative of wire 7. Wire 8 feeds three later gates and the first product. Removing its repeated evaluation matters more than the number of minus signs.

## Why can the old maps not catch up by sharing?

Look at the transpose of the output circuit. Its inputs are the 16 standard output coordinates. Its requested forms are the weight vectors for the 22 products. This exposes a constraint that a count of nonzero coefficients misses. A target has to be the signed sum of two already available vectors.

The first reference has 37 terminal vectors including the coordinate axes. Only five triples of terminals give signed sums. In the second, six triples occur among 34 terminals. Count how many triples could involve one, two or three extra vectors. The first case is bounded by the frequency of the same sum among terminal pairs. The second uses parity. The third uses the number of gates that create extra vectors.

In both cases all terminal residues are different and nonzero modulo two. For two helpers, their sum and difference have identical residues. Hence at most one terminal up to sign can occur with that pair. This rules out four helpers or fewer for the first reference and three or fewer for the second. Reversing a circuit adds six gates here, since 22 product wires feed 16 outputs.

## Why does the walk preserve the tensor?

The flip adds two copies of the same rank-one tensor in characteristic two. Their sum is zero. Splitting one factor creates the shared factor required for a flip. Merging terms with two matching factors returns the walk to a smaller decomposition. These operations change which forms can be built from existing wires.

Congruence by an elementary matrix preserves alternation. Applying the inverse transpose congruence to the other input cancels the two inner factors. Conjugating each output weight back preserves the ordered product. Testing all 24 signed elementary shears of the original formula alone never reached height one. The combined walk did.

## Why does the binary result need another check?

Parity loses the signs and the coefficients of magnitude two. A coordinate with three contributions could equal three when the target is one. Attach one sign bit to every occupied factor coefficient. Modulo four the products of two sign corrections vanish, so the first correction is a binary linear system. Solving it is necessary for the chosen support.

A full integer residual check removes false lifts differing by multiples of four.

The seed sequence 94, 38, 19 represents selected successful runs from a wider local search. The included replay starts from the published formula and needs no saved intermediate states. Its 370,000 proposals reproduce 147, 143 and 140 nonzeros at the three endpoints. The search does not estimate discovery probability.

## What is the compute multiplier?

Counting only multiplications, skipping structural zeros gives 36 occurrences. Reusing the six diagonal products leaves 30 distinct multiplications. Relative to this stronger direct method, 22 products is a reduction of 8/30 and a product-count ratio of 15/11. Relative to the published decompositions, the product count is unchanged.

Let one ordinary sum cost one and one product cost p. The direct calculation with reuse costs 30p + 20. The new calculation costs 22p + 54. The cost ratio in favour of the new method is (30p + 20)/(22p + 54), which crosses one at p = 17/4. At p = 10 the ratio is 160/137. At p = 1 the direct method wins, 50 operations to 76.

The model leaves memory traffic, instruction scheduling and parallel execution unpriced. A skew-symmetric matrix of blocks usually has negative transposes below the diagonal. This formula assumes opposite blocks without internal transposition. It gives no automatic recursive exponent or measured hardware speedup.
