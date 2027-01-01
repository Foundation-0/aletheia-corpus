# Reproducing the Demazure verification

[Paper 04 (PDF)](../../papers/04-Demazure-Saturation.pdf) · [All computations](../README.md)

The only mathematical inputs to the two searches are the Cartan matrices specified in Section 4.1. Ranks 2, 4, 6, 7 and 8 select G2, F4, E6, E7 and E8. Each program constructs its own roots and coweight orbits. The five combined searches return 4,617 contradictions, with 4,467 in type E8.

On Linux the primary pass uses GCC 13.3.0 and C++17 with the standard library, `-O3` and assertions enabled. The independent pass uses Python 3.12.3, NumPy 2.4.4 and python-sat 1.9.dev28 with the CaDiCaL 1.9.5 solver. Python assertions must be enabled. The parallel solver uses the Unix fork start method.

```sh
sh verify.sh direct
SAT_JOBS=8 sh verify.sh all
```

The first command is sufficient for the primary verification. The second repeats it, runs the independent search, compares tuples and replays the 65 differences. For a shorter check, `sh verify.sh compare` reruns the primary search, uses the archived second search tables, then still solves the 65 extra instances. Each mode uses a fresh scratch directory. Solver scheduling does not enter the statement or the direct search counts.

## Primary search

- `uniform.cpp` implements the Cartan reflections in `data`, the integral chamber bound in `Chord::lower`, and the normal and interval enumeration in `Chord::go`. The code fields `r,m,s,l` implement the paper's numerators and denominators `p1,m1,p2,m2`. They need not be reduced.
- `Chord::verify` shares the transported positive system across the two vertices. It adds the facet and midpoint conditions by `span` and `midpoint`. A row is written only after closure or the two-way search proves a contradiction. An unresolved row stops the run.
- `uniform.txt` counts all roots, twice the positive-root count in the paper. The files `rowsN.tsv` give the first normal index, root coordinates, second normal labels, four interval integers, two upper bounds and number of search nodes. A zero node count means contradiction during initial closure.

### Search order and node counts

Positive roots are ordered lexicographically by their simple-root coefficients, followed by their negatives in the corresponding order. In each pass the program tries the signs of T first, then tangent inclusions at the two vertices in order, following the root list. For a T variable whose two signs both survive, let u+ and u− count the new facts in each trial, including the assumed sign. After a pass without changes the program branches on the first variable maximizing (1 + u+)(1 + u−).

A node is counted on reaching the trial stage after closure. The order affects these counts. The [direct search log](uniform.txt) and the [comparison](comparison.log) give the following values.

| Type | Refuted tuples | Nodes | Maximum per tuple |
|---|---:|---:|---:|
| G2 | 2 | 1 | 1 |
| F4 | 34 | 33 | 3 |
| E6 | 7 | 7 | 1 |
| E7 | 107 | 145 | 5 |
| E8 | 4,467 | 11,287 | 25 |

## Independent verification

- `crosscheck.py` constructs the two signs as separate variables, uses strict negativity at each vertex, and omits the common subsystem normalization and the additional sign comparison. It tests every coprime ratio with both entries between 1 and 6. Transport is batched independently of the endpoint numerators.
- `independentN.tsv` has the same first columns as the primary files. Its last column identifies the fundamental coweight orbit of the second normal. The row order is immaterial. The by-orbit counts are in `sat.log`.
- `compare.py` checks every normal and interval tuple in both directions. It verifies that each secondary bound is at most the corresponding primary bound. See `comparison.log` and `tighter8.tsv`. Exactly 65 E8 tuples have a strict improvement on at least one side.
- In `--replay` mode, `crosscheck.py` recomputes both bounds for each of those 65 tuples, then checks the SAT problem with the weaker primary bounds. The field `extra_ratio_and_margin` in `replay.log` lists entries of the form `p,q=g(p,q)` which improve a bound. All 65 give UNSAT.

The solver checks are independent implementations of the same necessary conditions. The geometric derivation remains a mathematical part of the paper. The optional appendix about meeting facets is unused in both computations.
