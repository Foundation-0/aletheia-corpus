Eight points realise the required multiplicities. Can one keep their distance equalities and add a ninth point anywhere in the plane? For the pattern here the ninth point needs at least two new distances, even if we release any one of the 28 edges first.

The Gram minors force the eight sites up to similarity. Intersecting the circles and bisectors then gives the exact minima 9, 10, 11, 13 and 14 distinct distances for extensions to 9 through 13 points. At 14 points the lower bound is 14.

There is a second obstruction without a fixed seed or a radius bound. If nine points in general position on the triangular lattice have exactly eight pairs at a squared distance represented by six lattice vectors, they determine at least nine distances. An example attains nine. Larger shells remain outside that argument.

[IheartTesla asked](https://www.erdosproblems.com/forum/thread/217#post-8735) whether the sum of collinear triples and concyclic quadruples can be reduced below three while keeping the nine-point multiplicities. Through squared diameter 81 on the triangular lattice the minimum is three, with one shape up to similarity.

**VERIFIED by finite computation.** I checked the [problem history](https://www.erdosproblems.com/217), the lattice searches and the recent [nine-point](https://arxiv.org/abs/2611.03688) and [asymptotic](https://hexagonmath.org/2612.02041v1) preprints. I have not reproduced the two preprints. Counting equations or checking a motion space alone left open the possibility of a second, distant realisation. That is why the global calculation uses mixed minors. I make no claim of priority or of resolving the general problem.

```sh
cd studies/erdos_217
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
```

All three modes produced the same `ERDOS_217_CERT.json`. The replay reports 25,006 checks, including 9,039 independent comparisons, and rejects all 17 algebraic mutations. I used AI assistance for the derivations, implementation and review.
