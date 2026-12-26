# Switching for main eigenvalues

**Partial theorems.** For every finite simple graph, a single vertex switching makes all eigenvalues main except possibly some simple integer eigenvalues. If $s$ is the total number of those simple integer eigenvalues before switching, at most $`\lfloor s/2\rfloor`$ are missed. The [proof](KOSZUL.md) bounds the missing count by $`O(e^{1/3})`$ for $e$ edges. It proves the full assertion for $`s\le1`$.

**Lean status:** partial. The general bound and the rank criterion are [formalized in Lean](FORMALIZATION.md); the finite reductions and the tree theorem are not.

[General bound](KOSZUL.md) · [Finite reduction](FINITE.md) · [Tree theorem](SQUARES.md) · [Exact tree checks](check_squares.py) · [Research issue #306](https://github.com/1337isnot1337/solved-conjectures/issues/306)

The [conjecture of Akbari, França, Ghasemian, Javarsineh and de Lima](https://doi.org/10.1016/j.laa.2020.04.029) asks for zero misses in every connected graph other than $K_2$ and $`K_4-e`$. An eigenvalue is **main** if it has an eigenvector whose entries have nonzero sum. Switching multiplies each edge by the product of its endpoint signs. Equivalently, before switching, the vector of signs must have nonzero projection onto each eigenspace in question.

## Graphs of bounded degree

For rational sign vectors, the roots of each irreducible factor $f$ of the characteristic polynomial are hit together. The dimension of that condition is the degree of $f$ times its multiplicity. The [extension lemma](FINITE.md#adding-one-condition) allows a condition of dimension greater than $s$ to be dropped when deciding existence. The final signs can differ from the ones used for the smaller family.

This gives a decision algorithm for a given graph with running time $`g(\Delta)n^{O(1)}`$, where $n$ counts vertices and $`\Delta`$ bounds their degrees. There are also [finite tests](FINITE.md#a-finite-test-for-all-connected-graphs-at-a-given-degree-bound) to decide for any given $`\Delta\ge3`$ whether **all** connected graphs up to that maximum degree satisfy the conjecture. The tests may be very large. The proof uses principal minors to ensure that changing the graph outside the selected eigenvector supports does not create extra eigenvectors at the selected eigenvalues.

## Trees

For every finite tree except $K_2$, a single choice of signs makes every adjacency eigenvalue with rational square main. The [proof](SQUARES.md) applies without restrictions on diameter or on the rest of the spectrum. For instance the star with $a$ leaves and $`a\ge2`$ has distinct eigenvalues $`0,\sqrt a,-\sqrt a`$. The theorem covers all three simultaneously.

The extension lemma gives zero misses on any such tree where every factor containing a root of irrational square has dimension greater than $s$. This includes every integral tree. The [tree reduction](FINITE.md#a-finite-test-restricted-to-trees) gives a separate order bound for a smallest counterexample in terms of the number of conditions in a minimal obstruction.

## Scope and checks

The cube root estimate improves the dependence on graph order in [Theorem 1.4 of Akbari, Kumar, Mohar and Pragada](https://arxiv.org/pdf/2609.27046#page=4). It makes no uniform power saving claim in the number of distinct eigenvalues. The unrestricted conjecture, general trees and connected regular graphs remain open here. See also [Problem 1.6](https://arxiv.org/pdf/2609.27046#page=4), the [diameter-four tree theorem](https://github.com/Horace-Maxwell/ai4math-results/blob/main/papers/switching-diam4/note.pdf) and [families of diameter-five trees](https://github.com/claude-make-no-mistakes/diameter-five-switching).

The general bound and the two reductions have written proofs. The [small graph diagnostic](https://github.com/1337isnot1337/solved-conjectures/issues/306#issuecomment-7657118669) was a separate check on the bound and deletion rule. The tree theorem uses finite checks. Run `python3 -I -O -B results/switching-main-eigenvalues/check_squares.py` from the repository root. The script checks 985 small trees by integer row elimination and 28 grids by exact comparisons of linear forms. Both passed on homelab on December 12, 2026. A second calculation checked the small trees using characteristic polynomials and modular ranks of walk vectors.

The [earlier research record](https://github.com/1337isnot1337/solved-conjectures/tree/c4de2be0cd812830d22ab6d7217967eeafef4d06/research/switching-main-eigenvalues) credits the rational grouping argument. The [tree source screen](https://github.com/1337isnot1337/solved-conjectures/issues/306#issuecomment-7650859560), [general search](https://github.com/1337isnot1337/solved-conjectures/issues/306#issuecomment-7655785043) and [follow-up search](KOSZUL.md#scope-and-source-checks) document checks for earlier results. Searches are bounded. OpenAlex limited some citation queries, some code searches timed out and the direct MathDB link was unavailable. These AI-assisted results for Cinna Davis’s collection have author checks, no independent mathematical review and no external refereeing. Only the general bound has a Lean formalization.
