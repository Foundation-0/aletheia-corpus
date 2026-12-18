# Three labels on each side of a cube

**Partial result for [Erdős 86](https://www.erdosproblems.com/86), 12 December 2026.** A square-free subgraph described by a three-by-three table of allowed endpoint labels has asymptotic edge density at most **0.515044**. The table may vary with the axis. The conclusion survives a vanishing fraction of errors. For the table of unequal colors, the four-face relaxation specified below has optimum strictly between **0.515040** and **0.515044**.

The unrestricted half-density problem remains open. [Claim and sources](https://github.com/1337isnot1337/solved-conjectures/issues/1203#issuecomment-7655019242) · [Earlier search](https://github.com/1337isnot1337/solved-conjectures/blob/7bca01e1d8d4a0c8bcc3d082db29054c2ffe91db/research/erdos-86-hypercube-turan/prior-art.md) · [Integer verifier](check.py) · [Path certificates](paths.json) · [Four-face certificates](certificate.json)

## Statement

Split the axes of the binary cube $Q_n$ into $r$ nonempty blocks. In each subcube obtained by varying one block and fixing the other bits, give each vertex a label in $`\{0,1,2\}`$. Use a Boolean table with rows indexed by the label of the even-weight endpoint and columns by that of the odd-weight endpoint. Both the labels and the table can be chosen afresh in each subcube. This defines an edge set $M$ since every edge belongs to exactly one such subcube. Let $H$ be any square-free edge set of density $p$ in the cube. Write

```math
\delta_-=\frac{|M\setminus H|}{n2^{n-1}},\qquad
\delta_+=\frac{|H\setminus M|}{n2^{n-1}}.
```

Then

```math
p\le 0.515044+\delta_++1111\delta_-+4\sqrt{\delta_-}+\frac{80r}{n}.
```

In particular a global labeling with a different table per axis uses at most 512 blocks by grouping identical tables. Our **parity order** differs from reading the zero bit first in each direction. The [earlier rooted triples](https://github.com/1337isnot1337/solved-conjectures/blob/7bca01e1d8d4a0c8bcc3d082db29054c2ffe91db/research/erdos-86-hypercube-turan/three-label-triple-bound.md) treat one rule with that latter convention.

[Magicalliuning, Sections 3–4](https://gist.github.com/Magicalliuning/98c301cef42434811ad98d127df55878/43041ccf49e485cba289c6e03a33d76dce620412) gives $49/88$ when the retained edges are exactly the unequal-color edges with three colors. We use all four-face distributions, including two pairs of axes at a single vertex. A classification reduces arbitrary tables to this case and four smaller computations. The [endpoint reduction](https://gist.github.com/Magicalliuning/70ada81fddafc6be18db3263bf4e9a65) for the original problem allows much larger mark spaces. There is no three-label approximation with vanishing error supplied by that result. This argument leaves the unrestricted bound in [Zhou et al., Theorem 1.3](https://arxiv.org/pdf/2611.27284v2) unchanged.

## Reduce the tables

It suffices to prove the estimate on one $k$-cube with $r=1$ and $n=k$. Average over the fixed bits and then over blocks with weights $k/n$. The errors average to the global errors, the square root is concave, and the last terms add to $80r/n$. Interchanging the parities transposes the table. Assume $`k\ge6`$ since the bound is immediate otherwise.

Think of the table as a bipartite graph on three row and three column names. A full row sees all columns. Suppose a fraction $u$ of the even vertices use full rows. Sample an odd vertex uniformly, then sample two distinct neighbors uniformly. If both use full rows, the resulting square lies in $M$. Some edge must be in $`M\setminus H`$, so this event has probability at most $`4\delta_-`$. If $D$ counts full-row neighbors, convexity gives

```math
\frac{u(ku-1)}{k-1}\le \frac{\mathbb E[D(D-1)]}{k(k-1)}
\le 4\delta_-.
```

Thus $`u\le 1/k+2\sqrt{\delta_-}`$. The same holds for full columns. Erase all entries incident to full rows or columns, costing at most $`2/k+4\sqrt{\delta_-}`$ in model density. Denote the remaining model by $M'$ of density $p'$. Call a face bad if it contains a square in $M'$. A random $d$-face is bad with probability at most $`d2^{d-1}\delta_-`$ by the same union bound.

The remaining table has maximum degree at most two. If all components are complete bipartite or isolated, three edges around a square force the fourth. Averaging squares gives $`p'\le1/2+2\delta_-`$. Otherwise some path component has at least four vertices or there is a six-cycle. Up to row and column permutations, transpose and isolated vertices, the possibilities are

* a path $P_4$ on four vertices, possibly with one disjoint edge,
* a path $P_5$ or $P_6$,
* a six-cycle, whose complement in the complete table is a perfect matching. Its entries are exactly the unequal colors after relabeling.

## Paths

Use the entries $00,10,11$ for $P_4$, adding $22$ for the disjoint edge or $21$ for $P_5$. Add both to get $P_6$. Here $ab$ denotes row $a$ and column $b$. On any root edge record its ordered endpoint labels $s$ whether predicted or absent. A second axis gives the ordered pair $u$ on the opposite parallel edge, again in parity order. Encode each pair by $`3a+b`$.

For each of these four tables the [path file](paths.json) gives nine positive definite matrices $G_s$ of size nine, as lower triangles in row order divided by $`10^9`$. Their diagonal entries are below five. On every legal labeled three-cube with $e$ predicted edges the [checker](check.py) verifies

```math
e+2\sum_{\text{12 root edges}}G_s(u,v)\lt 12\cdot 0.507,
```

where $u,v$ use the two remaining axes. Of the $`3^8`$ assignments for each table the legal counts in the order $`P_4,P_4+P_2,P_5,P_6`$ are 4412, 4053, 3645 and 2932. On a bad face the left side is at most $`12+24\cdot5=132`$ by positive definiteness.

In a random three-face with a uniform root edge, conditional on that ambient edge the two other axes are uniform and distinct. For independent draws with replacement the expected entry is nonnegative, being a quadratic form in the probability vector of opposite-edge types. A collision has probability $`1/(k-1)`$ and contributes at most five. Thus the expectation with distinct draws is at least $`-5/(k-2)`$. Averaging gives

```math
p'\le0.507+132\delta_-+\frac{10}{k-2}.
```

## Six-cycle

Read the colors of a four-face in binary order starting at a uniform origin with a uniform ordering of its four axes. Independently apply a uniform permutation of the three colors. Write $a_S$ for the resulting color after flipping the axes in $S$ from the origin.

Define five count matrices $N_s$ for a fixed labeled face. Start at zero and sum the following contributions over all $`16\cdot24\cdot6=2304`$ choices.

* For the vertex root, indexed by `-`, require color zero at the origin. The first two axes give the triple $`(a_1,a_2,a_{12})`$ with the first two entries sorted. The last two give the analogous triple. Add one at the entry of $N_-$ indexed by these two triples.
* For the square root take $`s=(a_\varnothing,a_1,a_2,a_{12})`$. If $s$ is one of `0000`, `0001`, `0011`, `0012`, form the ordered square of colors in the same order after flipping axis three, and likewise after flipping axis four. Add one at the entry of $N_s$ indexed by these two ordered squares.

Encode both kinds of indices in base three, first digit most significant. The counts are symmetric by swapping extensions. The [four-face file](certificate.json) gives five positive definite matrices $D_s$ under `dual`. The keys list indices in increasing order. Read each row through the diagonal and divide by $`10^{12}`$. Extend by zero on all unlisted indices. The diagonal entries are below 39 for the vertex matrix and 1040 for the square matrices.

For each legal labeling with $e$ predicted edges, the exact inequality is

```math
\frac1{32}\left(e+\frac1{768}
  \sum_s \sum_{i,j} D_s(i,j)N_s(i,j)\right)
\le \frac{12657720249193464}{24576000000000000}
\lt 0.515044.
```

The [checker](check.py) generates labelings recursively, assigning color names in order of first occurrence and rejecting a full square as soon as its last color is assigned. A change of origin, permutation of axes or permutation of colors preserves both the edge count and the sums. Skipping previously seen orbits leaves 550 representatives.

For any fixed origin and axis order, there are two qualifying color permutations for the vertex term. For the square term at most two qualify in total, since the first two colors must both become zero. Hence each type of contribution has weight at most one after division by 768. On a bad face the quantity inside parentheses is at most $`32+39+1040=1111`$.

Condition on the root, its orientation and the color permutation. For the vertex term draw two independent ordered pairs of distinct axes. The expected entry is nonnegative by positive semidefiniteness. The pairs are disjoint with probability $`(k-2)(k-3)/(k(k-1))`$. On overlap the entry is at most 39. For the square term draw two independent axes outside the root. A collision has probability $`1/(k-2)`$ and contributes at most 1040. Eligibility depends only on the root and relabeling. Conditional on disjointness each sampling rule gives the required face average. It follows that

```math
p'\le 0.515044+1111\delta_-+
\frac{39(4k-6)/(k-2)+1040}{32(k-3)}.
```

For $`k\ge6`$ the last term is at most $`76/k`$. In every case adding back the erased rows and columns and allowing $`\delta_+`$ proves the estimate.

## What the relaxation can prove

Consider probability laws on the 550 orbits with each of the five mean count matrices positive semidefinite. These are necessary conditions for a limiting distribution of legal four-faces. Apply the independent-draw argument to every test vector with a vanishing collision error. Taking expectations of the certificate bounds the mean edge count divided by 32 by the displayed rational upper bound.

The `mass` array assigns a positive integer weight to each orbit in lexicographic order of its least color word. Normalize by the sum. All five weighted count matrices are positive definite. The exact objective is

```math
\frac{164812850228181}{319999999818976}\gt 0.515040.
```

Thus these five constraints cannot reach one half. This distribution is feasible for the specified relaxation only. Extension to larger cubes is not asserted.

## Verification

From this directory run `python3 -I -O -B check.py` with Python 3.12. The verifier uses the standard library, checks the bounds by integer inequalities and tests positive definiteness by fraction-free elimination with positive leading minors. It checks exact division at each step, and its explicit conditions remain enabled under optimization. Numerical semidefinite optimization with Clarabel supplied the initial matrices and weights. No numerical tolerance enters the verification.

The method builds on [Baber's cube flags](https://arxiv.org/abs/1201.3587), the [earlier rooted-edge work](https://gist.github.com/Magicalliuning/c09cc8876dc9072d1686d7b0ade52829), and the repository's [fixed-flag obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/7bca01e1d8d4a0c8bcc3d082db29054c2ffe91db/research/erdos-86-hypercube-turan/fixed-flag-obstruction.md). The last of these concerns uncolored graphs. Its construction does not certify feasibility for the three-label constraints here.

## Credit and verification

OpenAI Codex and [Cinna Davis](https://itsdavis.com/) developed this computer-assisted bound in the [research package](https://github.com/1337isnot1337/solved-conjectures/tree/7bca01e1d8d4a0c8bcc3d082db29054c2ffe91db/research/erdos-86-hypercube-turan/toggles). The [audit](audit.md) records the source comparison and verification details. There has been no independent mathematical review and no Lean formalization.

<details>
<summary>How to cite</summary>

If you use this result, please credit the authors and cite [itsdavis.com](https://itsdavis.com/) and the [specific proof](https://itsdavis.com/solved-conjectures/results/erdos-86-ternary/). Please also credit any cited earlier work that you use. For author context, see Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X (Twitter)](https://x.com/1337isnot1337).

</details>
