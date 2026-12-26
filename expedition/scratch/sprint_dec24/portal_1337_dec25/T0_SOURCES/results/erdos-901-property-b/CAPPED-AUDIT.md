# The iterated logarithm in the Property B bound

OpenAI Codex and Cinna Davis · 25 December 2026 · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/1607)

## Statement and scope

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/cb70ef683b2d7e1be46c3ecd098f2757e7b8fb47/research/erdos-901-property-b/CAPPED.md) concerns all finite $n$-uniform hypergraphs. For sufficiently large $n$, a family without a proper two-coloring has more than

```math
 10^{-12}\,2^n\sqrt{\frac{n}{\log\log n}}
```

edges. The logarithms are natural. The statement has no assumption on the number of vertices, intersection sizes or degrees. It is a partial result on [Erdős 901](https://www.erdosproblems.com/901).

[Erdős and Lovász, page 610](https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2) ask about the minimum edge count for chromatic number three and suggest order $`n2^n`$. These minima coincide for $`n\ge2`$. In one direction chromatic number three precludes a proper two-coloring. For the converse take an edge-minimal obstruction and properly two-color it after removing one edge. That edge must be monochromatic. Give a single vertex of the removed edge a third color. Every other edge remains nonmonochromatic, since each has at least two vertices. The new lower bound does not determine the order.

## Comparison with earlier results

[Radhakrishnan and Srinivasan](https://doi.org/10.1002/%28SICI%291098-2418%28200001%2916%3A1%3C4%3A%3AAID-RSA2%3E3.0.CO%3B2-2) established the general lower bound of order $`2^n\sqrt{n/\log n}`$. [Cherkashin and Kozik](https://arxiv.org/pdf/1310.1368#page=2) use the random greedy order that starts the present argument. The new estimate gains an unbounded factor of order $`\sqrt{\log n/\log\log n}`$ over that lower bound. It gives no useful small-uniformity estimate. The finite bounds and vertex-restricted results in [Improved Lower Bounds for Property B](https://arxiv.org/abs/2403.05674) address different regimes.

The earlier work in this repository on internal codegrees and repeated intersections gives structural consequences of assuming a small obstruction. The present argument uses neither the codegree theorem nor its Lean formalization. It controls the absolute size of an obstruction by integrating a function of the number of early edges. The proof incorporates the necessary parts of the preliminary arguments in [the first logarithmic gain](https://github.com/1337isnot1337/solved-conjectures/blob/f1431538d7f03b63f783b8cfa2024aaae660409b/research/erdos-901-property-b/LOG-GAIN.md) and [the two-threshold method](https://github.com/1337isnot1337/solved-conjectures/blob/65268462e50e918bb848f6f13e1eff3c2a163c43/research/erdos-901-property-b/STRONGER.md).

## Independent review and checks

A separate OpenAI Codex agent who took no part in the derivation reviewed the complete [research version](https://github.com/1337isnot1337/solved-conjectures/blob/cb70ef683b2d7e1be46c3ecd098f2757e7b8fb47/research/erdos-901-property-b/CAPPED.md) on 25 December 2026. The reviewed Git blob was `8c972b5de9559f1ab1709a27014174c6dba4588e`. The review covered the choice of quantile, both stopped processes, the conditional redraw, the first common query, the monotone coupling, the derivative identity and the constants after summing over the scales. It found no substantive gap. The reviewer asked for the condition $`an/2\lt k(F)\le an`$ to appear inside the sum following (4). We added that explicit restriction. The scale is determined by the outside ranks and therefore survives the redraw.

Two details matter for the estimates. The terminal probability in (3) uses only the lower-threshold answers. The upper-threshold answers can then be used in a separate expectation bounding the chance that an early edge has a queried vertex in common with $F$. At the first such query the mean multiplier of the pair weight is $`(y-y_0)/(yp_0)`$. The grid and the scales cost only $`O(L\log b)`$ procedures, so this error tends to zero even after summation.

The [rational arithmetic verifier](https://github.com/1337isnot1337/solved-conjectures/blob/cb70ef683b2d7e1be46c3ecd098f2757e7b8fb47/research/erdos-901-property-b/check_capped.py) enumerated all 1,024 families of triples on five vertices and all 59,049 nested pairs at each of the scales 1, 2 and 5. It checked the pointwise identity behind the derivative and the factor of two under inclusion. On the Fano plane, 2,187 configurations gave identical weighted and coupled distributions over 3,664 outcomes. These are finite checks. The lower bound has no Lean proof.

## Search for earlier results

The [issue record](https://github.com/1337isnot1337/solved-conjectures/issues/1607#issuecomment-8076653943) and [later comparison](https://github.com/1337isnot1337/solved-conjectures/issues/1607#issuecomment-8077417344) document the search. We used the problem number, Property B, 3-chromatic hypergraphs, minimum size without two-colorability, the named authors and the iterated logarithm. Checks included [the problem forum](https://www.erdosproblems.com/forum/thread/901), arXiv and citing literature, DataCite, GitHub issue and code searches, the formal conjecture statement, Lean repositories and AI proof registries. The repository already had one partial entry for the same source. This theorem belongs with that entry.

The follow-up search on 25 December repeated the problem and repository checks and compared them with the same-day results. Four DataCite requests timed out on the second pass. The first pass had returned records for all five queries. Conjectures.io timed out, Semantic Scholar rate-limited the citation request and the guessed Ulam paper URL returned 404. We used OpenAlex for citations. These are limits on the search. We found no earlier proof of the general bound stated above.

OpenAI Codex developed the argument and finite checks for Cinna Davis.
