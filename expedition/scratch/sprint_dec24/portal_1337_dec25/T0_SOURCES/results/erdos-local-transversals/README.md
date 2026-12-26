# Sharp large-sample bounds for local transversals

**Partial answer to the [Erdős–Hajnal–Tuza problem](https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf).** Consider families of $`k`$-element sets in which every subfamily of at most $`p`$ members can be met by at most $`r`$ points. How many points might be needed to meet the whole family?

For every **fixed** positive integer $`r`$, the [general theorem](GROWING.md) determines the sharp leading term of the maximum transversal number,

```math
 f(k,p,r)=(1+o(1))\frac{k}{p^{1/r}}
 \qquad\text{as}\quad p\to\infty,\qquad k/p^{1/r}\to\infty.
```

There is no further growth restriction and no bound on the ground set. Complete families attain the leading term. Section 7 also treats tests on exactly $`p`$ members.

## How many members witness failure?

If no $`T`$ vertices meet every member, some subfamily of at most $`(1+o(1))(k/T)^r`$ members already needs more than $`r`$ points, provided $`T`$ and $`k/T`$ grow. Each selection can avoid $`T`$ specified vertices. The proof finds groups of vertices that become almost unavoidable after earlier groups have been excluded. It combines many such choices in one selection using polynomial interpolation and bounds the cost of repeated vertices and oversized selections.

* [General proof](GROWING.md) · [Sources, attribution and audit](GROWING-CHECKS.md) · [Finite checks](check_growing.py)
* [Quantitative two-point bound](PROOF.md) · [Two-point audit](AUDIT.md) · [Finite checks](check_large_sample.py)

## When the cover budget grows with the rank

The [partition construction](PARTITIONS.md) uses the notation of
Bucić, Korándi and Sudakov. Here $`r`$ is both the set size and the
local cover budget, and $`k`$ is the sample size. For $`r\lt k`$ and
$`x=r/\log k\to\infty`$, some families need

```math
 \Omega\!\left(r^2\log\log x/\log k\right)
```

points globally. Even the local covers can be chosen to be
pairwise-intersecting edges of an $`r`$-partite family. A
[matching argument](MATCHING.md) finds a large collection of
surviving classes of random partitions, using at most one class
per partition. The bound transfers to monochromatic tree covers
in random graphs with the order of limits in Section 4.

[Source comparison and checks](CHECKS.md) · [Finite examples](check_partitions.py) ·
[Issue 1883](https://github.com/1337isnot1337/solved-conjectures/issues/1883).
The upper bound still has $`\log x`$ in place of $`\log\log x`$.

## A fixed sample of seven

For $`r=2`$ and $`p=7`$, a [separate theorem](fixed-seven/README.md) proves the leading coefficient $`3/4`$ when containment of a member is determined by $`d`$ additive score thresholds on disjoint blocks and $`d^2`$ times the largest block size is $`o(k)`$. In particular a block can have its own arbitrary hereditary system of permitted subsets. The argument balances three disjoint choices across seven slots and reserves a few blocks for rounding. [Source comparison and checks](fixed-seven/audit.md)

## Remaining fixed-sample questions

Neither the proposed coefficient $`3/4`$ for **arbitrary** families at seven members nor convergence for each fixed sample size in [Erdős 644](https://www.erdosproblems.com/644) follows. See the [earlier restricted models](../../docs/research-results/erdos-fon-der-flaass-kostochka-tuza/README.md) and [tracking issue 786](https://github.com/1337isnot1337/solved-conjectures/issues/786).

**Lean status:** partial. Theorems 1 and 2 of the [general proof](GROWING.md) are formalized; the exactly-$`p`$ variant, the sharpness of Theorem 2, the two-point bound, the partition construction and the fixed-seven theorem are not. [Lean scope](FORMALIZATION.md)

The arguments are written proofs with author checks. There has been no independent mathematical review or external refereeing.
