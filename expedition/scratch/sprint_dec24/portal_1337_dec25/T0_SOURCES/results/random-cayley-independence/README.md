# Sparse random Cayley graphs and forbidden sums

**Partial results, 11 December 2026.** The [author’s audit](AUDIT.md) records the scope and checks.

**Prescribed number of generators.** [The construction](FORBIDDEN-SUMS.md) gives, for every finite abelian group of order $n$ and every $1\le t\le n$, a set of $t$ forbidden sums with independence at most

```math
 (n/t)\exp\big(O((\log n)^{2/3}(\log\log(3n))^{1/3})\big).
```

In particular the largest set that cannot be expressed as $A+A$ in an abelian group of odd order has size $n-n^{1/2+o(1)}$. This uses the lower bound of Chae and Lee for the number of omissions. The overhead above is larger than the conjectured power of a logarithm. The argument builds on Wang's interval construction for Erdős 788. It uses invariant factors and successive quotient groups to handle unbounded rank and arbitrary generator counts.

**Random generators.** [The proof](PROOF.md) gives a two-sided estimate on every rectangle of a properly edge-coloured bipartite graph when colours are sampled independently. This implies that, with high probability, a random Cayley graph on **any** group of order $n$ has independence number at most

```math
 C p^{-3/2}\log^2(2n).
```

The same bound holds in the more general random entangled graph model of Conlon, Fox, Pham and Yepremyan with bounded local colour degree. The implicit constant then depends on the degree bound. The customary case of polynomially small $p$ is where the exponent matters. For a complete bipartite Latin square, an empty rectangle must either have a short side of order at most $(\log n)/p$ or have area of order at most $p^{-3}\log^4(2n)$.

**Selection under resampling, 12 December 2026.** [Correlated colour samples](RESAMPLING.md) give a bound independent of $n$. Choose an independent set by any rule. After resampling a fraction $`\theta`$ of the colour bits independently, apply any rule to the new graph alone. For bounded local colour degree the expected overlap is at most $`O((\theta p)^{-1}\log^2(2/(\theta p)))`$. The proof also gives the conjectured $`p^{-1}`$ scale up to logarithms for normalized polynomial scores of polylogarithmic degree, even with unrestricted search among high scores. These selection results leave the maximum-size question open.

### Question and significance

[Alon–Pham, Conjecture 2](https://arxiv.org/pdf/2509.02561v1#page=2) asks for an upper bound of $1/p$ times a polylogarithm in the group order. Select each inverse pair independently with probability $p$, joining distinct vertices whose quotient belongs to a selected pair. The problem is to control all vertex sets despite the fact that selecting one generator can insert a linear number of edges at once. Here the probability parameter can depend on the group order. The result leaves a factor of $p^{-1/2}$ beyond the desired polynomial dependence.

The [original chromatic number question](https://web.math.princeton.edu/~nalon/PDFS/colcayley6.pdf#page=13) uses a fixed number of random draws with replacement. [Alon’s Conjecture 4.4](https://web.math.princeton.edu/~nalon/PDFS/sumset.pdf#page=8) instead asks for the existence of a set of $t$ forbidden sums in each odd-order abelian group with independence at most $n/t$ times a polylogarithm. Its case near the square-root scale would settle Conjecture 4.3 on Green’s non-sumsets. None of these full claims is asserted here.

### Method and checks

For a proposed rectangle, the number of times a colour occurs is a quadratic form in a normalized vector. A matrix prediction algorithm describes the large multiplicities using few signed colour indices. Independent thinning of the two vertex sets handles the others. Counting each surviving colour up to twice makes the residual increment quadratic at small multiplicities. This removes a logarithmic loss from summing over the levels and gives relative error with an additive term.

The proofs are written arguments. The first check below uses exact rational arithmetic for 384 binomial increments and 2,340 threshold sums, including predictions at both endpoints of the admissible interval. It checks finite examples of two identities used in the proof. No independent review or external refereeing is claimed.

**Lean status:** partial. The forbidden-sums theorem, the random-generator theorems and the resampling estimates are formalized, with inequality (5) conditional on the projection identity. The application to sets that are not sumsets and some side remarks are not. [Lean scope](FORMALIZATION.md)

```sh
python3 -I -B check_thinning.py
python3 -I -B check_layers.py
python3 -I -B check_sharing.py
```

The second script checks the arithmetic of 17,928 mixed-radix triples, 11,664 pairs of child lists with their translations, and 729 sums in a nonsplit extension. The third checks the resampling law, the lift of polynomial scores and the projection formula. The asymptotic estimates are proved in the text.

The [source and prior-work notes](SOURCES.md) give the novelty limits. Work is tracked in [issue 1378](https://github.com/1337isnot1337/solved-conjectures/issues/1378). The separate deterministic optimal covering problem is [issue 1376](https://github.com/1337isnot1337/solved-conjectures/issues/1376).
