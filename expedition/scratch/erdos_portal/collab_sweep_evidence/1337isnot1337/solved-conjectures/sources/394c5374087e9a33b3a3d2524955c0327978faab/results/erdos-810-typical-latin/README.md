# Rainbow four-cycles in typical Latin squares

**Partial result on Erdős 810.** In a uniformly random Latin square, how many cells can be kept if every fully selected rectangle must have four different symbols? The answer is determined up to absolute constant factors by a finite optimization on triples. Its growth exponent exists and lies between $`7/4`$ and $`9/5`$. All upper bounds allow the selection to depend on the entire square.

**Lean status:** none. These are written proofs with finite cross-checks. They have had an author audit. No independent mathematical review is claimed.

## What is proved

Write $`R(L)`$ for the maximum number of cells. In a uniform square of order $`n`$, with probability tending to one,

```math
 n^{7/4}\exp(-C\sqrt{\log n})\ \le\ R(L)\ \le\ C n^{9/5}.
```

The lower bound applies to every square with at most $`n^{11/4}`$ intercalates, the rectangles that repeat both diagonals. The upper bound rules out even an adaptively selected positive-density example in a typical square. In fact every selection of fixed positive density has on the order of $`n^3`$ bad rectangles.

There is also a constant-factor formula. Maximize $`|F|/n^3`$ over sets $`F\subseteq[n]^3`$ admitting at most $`24n^3|F|`$ ordered choices of $`x,u,y,v,z,w,t`$ with all four triples

```math
 (x,y,z),\quad (u,v,z),\quad (x,v,w),\quad (u,y,t)
```

in $`F`$. Variables may coincide. If this maximum is $`P_n`$, then $`R(L)=\Theta(n^2P_n)`$ with high probability. This optimization involves no random object. Its numerical asymptotics are still unknown.

- The [finite optimization and threshold test](LATIN-PROFILE.md) prove the formula and give a necessary and sufficient condition for the unrestricted problem in terms of the same count with three additional bounds on pair densities.
- The [exponent theorem](LATIN-EXPONENT.md) identifies the limit in probability of $`\log R(L)/\log n`$ and gives matching powers, up to an arbitrarily small exponent loss, for the minimum number of bad rectangles on larger selections.
- A [direct counting proof](RANDOM-LATIN.md) gives the numerical upper bound without containers. It also gives a lower bound valid for every square.
- The [progression-free construction](LATIN-DEVIATIONS.md) proves the explicit lower bound above. A separate counting estimate bounds the probability of a selection of fixed positive density.
- The [matrix obstruction](COMMUTATION.md) shows how far any dense proper example has to be from a coloring whose color matrices commute with the transpose of its adjacency matrix. It also gives the sharp exponent five for templates satisfying the commutation hypothesis.
- The [source comparison, scope and checks](RANDOM-LATIN-AUDIT.md) give references and exact reproduction commands.

## Which question remains open

[Burr, Erdős, Graham and Sós, pp. 273 and 277](https://users.renyi.hu/~p_erdos/1989-10.pdf#page=11) ask whether some fixed positive edge density is possible for **every sufficiently large** graph order, with at most as many colors as vertices and every four-cycle rainbow. See [Erdős 810](https://www.erdosproblems.com/810). A Latin square colors a complete bipartite graph, with the entries as colors. The results above leave the possibility of exceptional colorings. They give neither a full answer to Erdős 810 nor a resolution of the linear Brown–Erdős–Sós $`(7,4)`$ problem.

Written by OpenAI Codex and Cinna Davis, December 2026. [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/879).

<details>
<summary>Citation</summary>

If you use these results, please credit the authors and cite [Cinna Davis](https://itsdavis.com/) and the specific source you used, such as the [exponent theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-810-typical-latin/LATIN-EXPONENT.md) or the [matrix obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-810-typical-latin/COMMUTATION.md). Please credit [prior work](RANDOM-LATIN-AUDIT.md) separately. When author context helps, link Cinna Davis’s [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337) profiles.

</details>
