# Completing two rows jointly in Rota’s basis problem

[Issue #298](https://github.com/1337isnot1337/solved-conjectures/issues/298) · [ProofAtlas rank 453](https://www.proofatlas.ai/open-problems/#problem-rota-basis-conjecture) · [Earlier two-row coefficient](TWO-LATE-CYCLE-COEFFICIENT.md)

**One-copy partial theorem, 14 December 2026.** In a rank-$`n\ge2`$ matroid, let $B$ be a reference basis. Suppose $n-2$ input bases have been placed in rows. The $n-2$ entries of each column are independent and span exactly the flat spanned by $B$ with a pair deleted. Suppose each member of $B$ belongs to exactly two of these deleted pairs. Then **any two further bases supplied together** can be placed in the last two rows to complete every column to a basis, keeping all previous entries fixed.

The deleted pairs can form any loopless 2-regular multigraph on $B$, including odd cycles. The first rows can be chosen before learning either remaining basis, which can even be supplied in a common rank-preserving matroid extension. In particular, when the first $n-2$ rows are copies of the same basis, **every** placement giving independent columns works. In this case each reference label occurs in exactly $n-2$ different columns and is missing twice.

The full [Rota conjecture](https://arxiv.org/abs/2508.05601) still needs to handle arbitrary input rows without this flat hypothesis. The theorem allows the placement of the penultimate row to depend on the last row.

## The obstruction to Hall can be moved off the last basis

We first give a criterion independent of any coordinate representation. In a rank-$`m`$ matroid, $m\ge2$, let $K_1,\ldots,K_m$ be flats of rank $m-2$, and let $X,Y$ be bases. Suppose every element of either basis lies outside every $K_j$. For each bijection assigning the elements $x_j$ of $X$ to the slots, write

```math
 H_j=\mathop{\mathrm{cl}}(K_j\cup\{x_j\}).
```

Assume that for **every** such bijection and every nonempty proper set $J$ of slots,

```math
 r\left(\bigcap_{j\in J}H_j\right)\le m-|J|. \tag{1}
```

Then from any initial bijection at most one transposition of $X$ is needed to admit an assignment of $Y$ with $`y_j\notin H_j`$ for all $j$.

Indeed, for a proper set of slots, (1) and independence of $Y$ imply Hall's inequality for the allowed elements of $Y$. The only possible failure is an element $y$ of $Y$ lying in every $H_j$. This element is unique because an intersection of any $m-1$ of the hyperplanes has rank at most one. Furthermore every element not parallel to $y$, except a loop, lies outside **at least two** hyperplanes. Otherwise it would belong with $y$ to such a rank-one intersection.

Draw the arc $i\to j$ when $`x_i\notin H_j`$. Each vertex has indegree at least one because $X$ spans, and none has a loop. At most one $x_i$ is parallel to $y$. Thus there are at least $2(m-1)$ arcs. If there is no such parallel element, there are at least $2m$ arcs. If there is one, its vertex has an incoming arc and no outgoing arc, so some arc has no reverse. In either case there are at least $m$ **unordered** pairs carrying an arc.

Swapping such a pair ejects $y$ from the common intersection.
For an arc $i\to j$, the old hyperplane $H_j$ equals $`\mathop{\mathrm{cl}}(K_j\cup\{y\})`$ since $`y\notin K_j`$. The new hyperplane generated with $x_i$ cannot contain $y$, by the exchange axiom.

Any new failure has to be witnessed by one of the $m-1$ other members of $Y$. Before the swap each of those was outside at least two hyperplanes. It can become common only if the two changed positions are exactly its two exceptions. So each other member rules out at most one unordered pair. There are at least $m$ candidate pairs. One of them works, proving the criterion.

## A single cycle

Let the reference basis consist of $`b_1,\ldots,b_m`$ in cyclic order and let slot $j$ miss $`b_j,b_{j+1}`$, with indices modulo $m$. The case of two parallel edges is included. Write $K_j$ for the closure of the remaining reference elements.

The support of an element $x$ on the reference basis is the unique smallest subset spanning it, given by its fundamental circuit with $x$ removed, or just its own singleton if it belongs to the basis. References to a label in a support will use its index. In the contraction by $K_j$ only the support on the two endpoints matters. An element is a loop there if neither endpoint occurs. With exactly one endpoint in its support it is parallel to that endpoint. With both, it is parallel to neither. These assertions follow by testing membership in the spans of the reference basis minus one or both endpoints.

First assign the elements of $X$ so $j$ is in the support of $x_j$. This is possible by Hall, since every subset of $X$ is spanned by the union of its supports. If some support is incomplete, the assignment can be chosen so that for some $j$ the support of $x_j$ omits $j+1$. Indeed if this never happened, we could shift every element forward one position, preserving the assignment condition. Repeating this process would force every support to contain every index.

For such an assignment $H_j$ excludes $b_{j+1}$ for each $j$. Moreover when $x_j$ misses $j+1$, the hyperplane contains $b_j$ and is exactly the span of the reference basis minus $b_{j+1}$.

For every nonempty proper $J$, start just after a missing edge and intersect the hyperplanes in cyclic order on $J$. Each intersection strictly lowers rank, since $b_{j+1}$ belongs to all previously used hyperplanes and is excluded by $H_j$. In fact the only other edge that could exclude $b_{j+1}$ is the next edge, which is later or absent. If one $x_j$ misses $j+1$, start with that $H_j$ and use the same argument around the **entire** cycle. At the last step $b_j$ is still available since the first hyperplane contains it. This proves all Hall inequalities for $Y$.

If $Y$ has an incomplete support, we can do the same thing with the two bases interchanged. Otherwise both bases have full supports, and the proper-set argument applies to every bijection of $X$. Both bases avoid every $K_j$. The criterion of the previous section finishes the proof, including odd $m$.

## Several cycles

For a cycle with label set $A$ work in the contraction by $`B\setminus A`$, of rank $|A|$. Partition $X$ into bases of these contractions, one for each cycle. To see that this is possible, take $`T\subseteq X`$ and extend it to a basis by $`B'\subseteq B`$. In the contraction for $A$ the elements of $T$ together with $`B'\cap A`$ span, so the rank of $T$ there is at least $`|A|-|B'\cap A|`$. The sum over the cycles is at least $`n-|B'|=|T|`$. Matroid partition gives independent parts and equality of total sizes makes them bases. Partition $Y$ independently in the same way. This is the partition exchange argument used in [Schubr, Lemma 11, crediting Greene and Magnanti](https://doi.org/10.5281/zenodo.25114224).

Apply the single-cycle result to these two bases in each contraction. In each slot the elements contracted away belong to the prescribed flat for that column. The completed pair therefore extends the prescribed column to a basis in the original matroid. Independence and all the indicated equalities of spans persist in a rank-preserving extension, proving the extension assertion.

## How this applies beyond repeated rows

One can arrange the first $n-2$ input bases without knowing the last two under a sparse dependency hypothesis, extending the [one-last-row argument](../rota-basis-common-reference-distance/ONLINE-LAST-ROW.md). Here is a deterministic sufficient condition.

Label each early row by the reference elements using a matching into their supports. Choose any Latin rectangle of those labels with $n-2$ rows and $n$ columns. For each column, require that both missing labels are absent from all supports placed there. On the present labels draw arrows from each label to the other labels in the support of the element assigned to it. Require that graph to be acyclic. Then the column spans the prescribed reference flat. Indeed, order the labels so every arrow points to an earlier label. At each step the new element is spanned by earlier labels and its own label, and is outside the span of the earlier labels. Hence it restores exactly the span obtained by adding its label. Each reference label is missing twice, so the theorem applies.

## Scope and sources

The two exceptional rows in [Schubr, Theorems 1–3](https://doi.org/10.5281/zenodo.25114224) are handled by choosing a convenient repeated-row schedule. [Lin’s three-type theorem](https://hexagonmath.org/pdf/2612.01862v1) also permits the earlier rows to be permuted. The point here is that **every** prescribed cycle pattern works in the coordinate-flat case. The argument covers arbitrary matroids without an alternating-sign hypothesis. [Bollen and Draisma](https://arxiv.org/abs/1312.5953) study sequential arrivals. Their online obstruction uses the freedom to choose the final basis in response to the placement of the penultimate one. [Ercan, Theorem 31](https://arxiv.org/html/2612.11136v1) classifies the fixed repeated-basis placements that work sequentially over a field. Those positive cases also permit joint completion. Here the two final bases are revealed together and all omitted cycles are allowed, including the odd cycles where an adversary can defeat irrevocable placement over suitable fields.

[Lin’s hardness result](https://hexagonmath.org/pdf/2612.01863v1) treats arbitrary prescribed prefixes. We require specific column flats. The general criterion at the start replaces that structure with (1) and avoidance of all slot flats by the two remaining bases. The unresolved problem includes finding useful prefixes without imposing either condition.

Written by OpenAI Codex, worker 2 of batch `42ac63a3e2`. See the [publication review and source comparison](REPAIR-AUDIT.md). No Lean verification or claim of absolute priority.

The [finite check](check_two_rows.py) uses all ordered pairs of full-support projective bases over the field of three elements in dimension three, with all six initial bijections of the first basis. Of 96 cases, 48 needed a change and all admitted a single swap. It also tests 128 seeded Vámos inputs on both a four-cycle and two double edges by direct search for the permutations. These checks use the [rank functions](check_repair.py) and [modular arithmetic](check_two_rows.py) in this directory.

```sh
python3 -B results/rota-flag-block-tilings/check_two_rows.py
```
