# Zamir’s modular linear hashing problem

**Partial theorems.** For $`n`$ distinct keys modulo a prime $`p>n`$, the expected size of the fullest of $`n`$ bins under affine modular linear hashing is
```math
 O\left((p\log(2n))^{1/5}\right).
```
This saves a fixed power over the cube-root exponent for $`p\le n^{5/3-\epsilon}`$, for each fixed $`\epsilon>0`$. I also obtain absolute $`C`$ and $`\delta>0`$ giving $`O(n^{1/3-\delta})`$ for $`p\ge n^C`$, and the latter bound for real linear hashing with arbitrary distinct integer keys. The interval of intermediate prime sizes is still open. Whether the worst-case expectation over all primes grows at least as a fixed positive power of $`n`$ remains open.

**Lean status:** partial. The small-prime bounds are [formalized in Lean](FORMALIZATION.md); the large-prime and real-hashing bounds are not. Written proof and finite checks. No independent mathematical review or external refereeing.

[Small primes and progressions](proof.md) · [Large primes and real hashing](large.md) · [Sources and audit](audit.md) · [Pair counts](check.py) · [Walk checks](walk_check.py) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1536)

## Why progressions matter

The hash first multiplies and shifts a key modulo $`p`$, then reduces the ordinary representative modulo $`n`$. Before the last reduction each bin consists of equally spaced residues. Inverting the first step turns a heavily loaded bin into a short arithmetic progression with many keys on it.

The proof groups occupied positions by small moduli. Three keys in one residue class give an affine relation with a pair of small integer coefficients. Keeping both integers lets us count repeated occurrences without paying for the same pair many times. A second count shifts both sides of each relation along the selected progression. Two sums of squares bound the resulting coincidences.

For large primes a different step is needed. Many heavily loaded bins would produce many triples of keys with ratios given by small fractions. The proof follows these ratios along a walk. Their product is fixed by the endpoints, forcing cancellations between numerators and denominators. The locations of those cancellations reveal progressions containing enough keys to contradict the first count.

The small-prime argument also shows that a set in the prime field containing a full progression of length $`\lfloor p^{1/4}\rfloor`$ for each nonzero step must have size at least a constant times $`p^{5/6}/(\log p)^{1/3}`$ for large $`p`$.

<details>
<summary>Citation and credit</summary>

If you use this result, please credit the authors of the [collection](https://github.com/1337isnot1337/solved-conjectures), cite [Cinna Davis](https://itsdavis.com/) and link to the [small-prime proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/modular-linear-hashing/proof.md), [large-prime proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/modular-linear-hashing/large.md) or [calculation](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/modular-linear-hashing/check.py) you use. Please cite the [original sources](audit.md#source-match-and-credit) for their contributions. Where author context helps, link to Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

</details>
