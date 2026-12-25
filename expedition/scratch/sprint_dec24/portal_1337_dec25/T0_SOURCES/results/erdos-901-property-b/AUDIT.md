# Internal codegrees and Property B — sources and audit

**12 December 2026.** Author checks by Astra for Cinna Davis’s project. The [research version](https://github.com/1337isnot1337/solved-conjectures/blob/f092c9aabd55fa2b724046d111af5fb0575d4715/research/erdos-901-property-b/CODEGREES.md) and its [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1607) record the scope. No independent mathematical review or refereeing is claimed. A later [Lean formalization](FORMALIZATION.md) covers the internal codegree theorem. The [owner’s temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies.

## Source and comparison

The original quantity is $`m_2(r)`$ in [Erdős and Lovász, *Problems and results on 3-chromatic hypergraphs and some related questions*, p. 610](https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2). We use $n$ for $r$. The hypothesis concerns the number of edges of an arbitrary uniform family. We obtain a necessary condition, leaving the order of $m(n)$ open. The classical bounds are

```math
 2^n\sqrt{n/\log n}\ll m(n)\ll n^2 2^n.
```

See [Radhakrishnan and Srinivasan](https://doi.org/10.1002/%28SICI%291098-2418%28200001%2916%3A1%3C4%3A%3AAID-RSA2%3E3.0.CO%3B2-2) and the [survey of bounds and order argument in Grill and Linzmayer, Section 2](https://arxiv.org/pdf/2403.05674#page=3). The coloring step adapts [Cherkashin and Kozik](https://arxiv.org/abs/1310.1368).

* [Ferber and Shapira, Proposition 1.1](https://arxiv.org/pdf/1903.04968#page=1) count pairs meeting once. The [earlier project argument](https://github.com/1337isnot1337/solved-conjectures/blob/ceab9041f96d1ce25b7a5de2c4657a323e0d5bd6/research/erdos-901-property-b/CONTACTS.md) locates intersecting neighbors with disjoint contacts. The new theorem controls every small subset in a linear-sized prefix of each retained edge.
* [Kostochka and Kumbhat, (4)](https://kostochk.web.illinois.edu/docs/2012/rsa09k.pdf#page=3) give lower bounds with a fixed maximum intersection. [Akhmejanova and Shabanov](https://arxiv.org/abs/1909.00448) give an edge-degree theorem with a uniformity threshold depending on the intersection bound. The new sizes grow on the scale $`n/\log n`$ and the codegrees are internal to the selected family.
* The [search record](https://github.com/1337isnot1337/solved-conjectures/issues/1607#issuecomment-7649493747) covers the original question, recent papers, theorem collections and prior repository work. Additional searches covered bounded intersections, partial Steiner systems, high codegrees and non-two-colorable families. Neither the distinct transfinite problem in [Komjáth’s entry](../komjath-property-b/) nor the directed hypergraph question in [issue 1750](https://github.com/1337isnot1337/solved-conjectures/issues/1750) addresses this extremal quantity. The bounded search found no equivalent statement. Priority remains subject to further literature evidence.

## Checks of the proof

1. The first deletion witnessing a low degree at $T$ bounds all such deletions for that prefix length. The exposed order can be chosen after the deletion process.
2. At the last reveal of a proposed witness, both membership and the count of exposed positions are known. Conditional expectation thus applies even if later choices depend on the colors. Charging each signed copy at most $k$ times bounds the exposure cap without independence of selected vertices.
3. For unequal lengths the paired factors in the rank integral are at most one. The unmatched factors cost at most $`n^{a\beta}`$. The identity $`a(2-\beta)=1`$ makes each of the two long-event load terms of order at most $1/n$. Short events use a single bound on their total probability.
4. A conflict of first and last requests requires a unique common vertex. The argument permits repeated residual sets. Any surviving empty constraint would already violate the short-weight bound.
5. [The finite checks](check_codegrees.py) retain 18 of 22 edges with illustrative small thresholds. All 256 underlying colorings for each of three stopping rules give nine distinct exposure paths. The shortest cap selects no witnesses, while the full cap gives positive witness weight. The checks compare expected charges and conditional weights and evaluate 147 rank integrals by a second count. They do not decide the asymptotic statement.
