# Scope, proof audit and checks

**11 December 2026.** This is an author’s audit of a proposed written solution. It has no independent review or external refereeing. The shared Lean package does not cover this result. The [external Lean proof](README.md#external-lean-proof-of-the-mission-goal) is recorded separately. The [owner’s temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies. The [source comparison](SOURCES.md) records earlier results and access limits.

## Does the answer cover the stated question?

[The last bullet of §5](https://arxiv.org/pdf/2509.02561v1#page=17) concerns a random subset of the prime cyclic group. Each input is independently included. The sumset permits repeated summands. Only distinct terms count toward progression length. A proposed deterministic ratio for all probabilities would fail already at the four-term threshold. The fixed-length theorem distinguishes each adjacent pair of possible lengths. The crossover to growing length is checked in [the main statement](README.md) using both upper and lower bounds for a single sum’s coverage. Passing to subsequences handles arbitrary oscillations. We make no all-density claim for the interval model.

## Delicate proof steps

* **Ordering a witness.** Ordered pairs and progressions are auxiliary. Generic paired supports have exactly two index orders and independent swaps. In the four-term case the two further types have different coefficient multisets. Their ordered representation counts cannot simply be added without accounting for their stabilizers and possible intersections. A nonzero short linear relation modulo a large prime imposes a full rank loss of at least one.
* **Overlapping supports.** The proper projection ranks are strictly greater than the critical density exponent times the number of shared coordinates. Exposing the smaller support first is essential for inclusions between the two sizes at length four.
* **Relative error.** The occupancy expansion divides out the true one-point probability before summing signed terms. Merely multiplying a pair-correlation error by a large inclusion–exclusion sum would lose relative control. Bounded polynomial degree permits an exact signed sum for each monomial. For $b$ tending to zero we use $1/b=N^{o(1)}$ only in the growing-length range.
* **Counting long runs.** Each run starts after an actual missing point. A repeated anchor contributes no additional factor $\delta$, and the number of such choices is counted separately. Compatible strong overlaps cost a fixed fraction of a run even though adding a third run may cost nothing.
* **A uniform random set of holes.** The short-relation cutoff is subpolynomial even when $m$ grows slowly, since $-\log s=O(\log N/m)$. Relations from the basis minors need not be as short as the cutoff. The Fourier comparison only uses the implication from a short relation to a multiple of the primitive one, and the converse for multiples within the cutoff. The subtraction of the anchor point is accounted for on all $t$ anchor rows before conditioning the remaining points. The correction for collisions is relative on the generic tuples. The exceptional tuples require only upper bounds.
* **Vanishing arc lengths.** A fixed exponential saving in $m$ alone would not always pay for the number of short relations. Summing by primitive height gives a convergent tail up to $1/s$ and a factor $(3s)^{m-r}$ thereafter. The height-one relation with one nonzero coefficient repeats a direction and forces disjoint forbidden intervals. With two or more nonzero coefficients the triangular-density estimate applies.
* **Changing the hole count.** Total variation transfers joint limits. Conditional statements for a particular count of vanishing probability are not deduced by division. For a growing mean the uniform conditional law is first proved in the independent comparison experiment. For a fixed count under a positive finite limiting mean the conditioning probability stays positive.
* **Fixed-count lattice law.** The deficit counts occupied slots including endpoints, hence the shortest norm equals the deficit minus one. The preimage of a line has index $N^{m-2}$. After normalization the orbit degree is the number of projective lines in the sense of one-dimensional vector subspaces, tending to infinity in each fixed dimension $m-1\ge2$.

## Finite checks

From this directory run

```sh
python3 -I -B check_witnesses.py
```

The [script](check_witnesses.py) enumerates all four-element supports in the fields of orders 13, 17 and 19. It independently checks for the two graph patterns and the two corresponding equations. Their support counts, allowing overlap between types, were as follows.

| Field order | Four-cycle | Both loops and an isolated edge |
| --- | ---: | ---: |
| 13 | 598 | 208 |
| 17 | 1,496 | 544 |
| 19 | 2,223 | 798 |

It also checks all triples in those fields for the excluded six-term pattern, tests pair signatures, index permutations and projection dimensions for lengths four through eight, and verifies the anchor and shortest-span identities on all 10,400 subsets of the groups of orders 5, 7, 11 and 13. The checks are independent of the asymptotic probability estimates. No limiting argument relies on a finite experiment.
