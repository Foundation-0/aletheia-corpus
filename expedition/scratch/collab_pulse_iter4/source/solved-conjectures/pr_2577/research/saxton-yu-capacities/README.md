# Saxton–Yu on unequal grids: missed points, surviving minors and mixed covers

*Joint work with Cinna Davis, building on [Saxton–Yu’s permanent conjecture and essential covers of the cube](../saxton-yu/README.md).*

The weighted Saxton–Yu theorem gives one surviving squarefree coefficient. With capacities $b_j$ in place of single columns and slack $c$ in the support condition, the same argument gives quantitative statements.

- Under the weighted support condition, a family of affine forms on $\prod_j X_j$, $\lvert X_j\rvert=b_j+1$, misses at least $\min\prod_j(b_j+1-e_j)$ points over integer $0\le e_j\le b_j$ summing to the total weight $D$, evaluated greedily by filling the largest capacities first.
- The labelled nonzero maximal permanents number at least $c+1$, the binomial quotient $\lceil\binom Bc/\binom{B-D}c\rceil$, and the Schönheim recursion on complements. For two rows of weight one the sharp bound is $\lfloor(c+2)^2/4\rfloor$.
- An inclusion-minimal cover of a mixed grid using every coordinate has at least $`\max(\lceil B/2\rceil+1,\,1+\max_j b_j)`$ members. The first bound is attained by $k+3$ members on $`\{0,1,2\}\times\{0,1\}^{2k+1}`$, and by exact level permutations on grids with $2^a$ or $3\cdot2^a$ levels, in any combination.

Read [the note](CAPACITIES.md) for the statements and proofs. Characteristic zero is assumed throughout, as in the original theorem.

## Reproduction

Run from the repository root with Python 3.10 or later:

```bash
python3 research/saxton-yu-capacities/check.py
```

The checker uses only the standard library and exact integer arithmetic. It prints `PASS` followed by the SHA-256 digest of its deterministic record and is byte-identical under `-I -B`, `-I -O -B` and `-I -B -W error`.

## Scope

Written proof with finite exact checks. It has had no independent review and no Lean verification. Nothing here changes the solved-conjecture count or any verification label.
