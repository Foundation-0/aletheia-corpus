# Searles’ Fibonacci conjecture for comparative probability orders

[Proof](PROOF.md) · [Witness table](witnesses.csv) · [Source and review](PUBLICATION-REVIEW.md) · [Original contribution](https://github.com/1337isnot1337/solved-conjectures/pull/1312)

**Lean status:** full. Lean proves that the order has exactly 35 flippable pairs, all 35 flips representable, and a chamber with exactly 35 facets. [Lean source](../../lean/Conjectures/SearlesFacets.lean) · [Scope](FORMALIZATION.md) · [Certificate record and credit](../../docs/verification/shared-lean-20261218.md#searlescertificate)

**Counterexample by [@farilyaz](https://github.com/farilyaz).**
The eight positive weights

```math
(35,73,96,143,192,402,420,804)
```

order all 256 subsets by distinct sums. There are exactly **35 flippable
pairs**, and all 35 flips have positive representations. The corresponding
chamber in the probability simplex has exactly **35 facets**.

[Searles’ conjecture](https://doi.org/10.1007/s11083-012-9274-0) predicts
that both maxima on $n$ atoms equal the Fibonacci number $F_{n+1}$.
At eight atoms the prediction is $F_9=34$. This one order disproves
both Fibonacci formulas. It gives lower bounds on the maxima and does not
determine whether they agree.

## Verification

The [proof](PROOF.md) uses a finite integer certificate. The contributor's
[checker](verify.py) verifies every translated adjacency and all the
flipped orders. A [second checker](check_walls.py) tests every comparison
on an explicit point of each proposed facet. Both checks passed.
The [independent reading](PUBLICATION-REVIEW.md) was internal to this
project. There has been no external refereeing.
The contributor's [separate formal work](https://github.com/farilyaz/MathProofs/tree/61082fc8258430363ce9f41dd2bdd6e5c6b07da9/conjectures/searles-counterexample)
was outside this review.

## Citation

If you use this example, please credit [@farilyaz](https://github.com/farilyaz)
for the counterexample, proof and integer certificate. Please cite
[Cinna Davis](https://itsdavis.com/) and the [specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/searles-counterexample/PROOF.md)
or [witness data](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/searles-counterexample/witnesses.csv)
you use. When curator context helps, see Cinna Davis on
[GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
