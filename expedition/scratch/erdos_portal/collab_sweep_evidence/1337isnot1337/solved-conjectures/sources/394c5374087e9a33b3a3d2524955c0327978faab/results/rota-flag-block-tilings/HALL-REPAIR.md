# A two-row repair from one Hall test

[ProofAtlas 453](https://www.proofatlas.ai/open-problems/#problem-rota-basis-conjecture) · [Issue #298](https://github.com/1337isnot1337/solved-conjectures/issues/298) · [The prescribed-cycle theorem](TWO-ROW-COMPLETION.md)

**Structural lemma toward the one-copy problem.** The earlier two-row criterion checks a rank condition for every placement of a basis. Here it suffices to check the proper Hall inequalities for **one** placement, using just the actual final basis. The repair may change three positions.

Let $M$ have rank $n\ge2$, let $K_i$ for $1\le i\le n$ be flats of rank $n-2$, and let $X,Y$ be bases whose elements all lie outside all $K_i$. Think of $K_i$ as the span of a prescribed independent prefix of column $i$. Fix any ordering $`x_1,\ldots,x_n`$ of $X$, and put

```math
 H_i=\mathop{\mathrm{cl}}(K_i\cup\{x_i\}),
 \qquad N(I)=\bigcup_{i\in I}(Y\setminus H_i).
```

**Theorem.** Suppose that $`|N(I)|\ge |I|`$ for every proper subset $I$ of the columns. Then, after at most one transposition or one three-cycle of $X$, the elements of $Y$ can be assigned bijectively to complete the columns to bases.

Equivalently, the initial placement permits a matching of $Y$ to the columns remaining after deletion of any single column. These are just $n$ ordinary bipartite matching tests. The hyperplanes for other placements need no initial tests.

## Proof

If Hall's full-set inequality holds, we are done. Otherwise the proper inequalities imply there is exactly one $`y\in Y`$ common to the $H_i$. Write $`U=Y\setminus\{y\}`$. Every column can be left out in a matching of the remaining columns to $U$.

Assume for contradiction that none of the allowed moves works. Define a relation on positions by

```math
 i\sim j\quad\Longleftrightarrow\quad x_j\in H_i.
```

If $i\sim j$, replacing $x_i$ by $x_j$ leaves $H_i$ unchanged, since $x_j$ is outside $K_i$. Otherwise the replacement makes $y$ usable at $i$, since $H_i$ is also the span of $K_i$ and $y$. Thus a permutation changing exactly one hyperplane always works. Assign $y$ to that column and match $U$ to the others. In particular the relation is symmetric, since otherwise a transposition would work. It is transitive, since with $i\sim j$, $j\sim k$ and $k\not\sim i$, moving $x_j$ to $i$, $x_k$ to $j$ and $x_i$ to $k$ would work. It is reflexive, hence an equivalence relation. There are at least two classes because $X$ spans.

A useful consequence is the following. Suppose a matching leaves out two columns $i,j$ and uses all of $U$ except $u$. If $u\in H_i$ and the two columns are in different classes, interchange $x_i,x_j$. Now $u$ fits at $i$, since $u$ is outside $K_i$ and together with $K_i$ spans the old $H_i$. Also $y$ fits at $j$. This would solve the problem.

**There is no nonempty tight set of at most $n-2$ columns.** Otherwise take an inclusion-minimal such $I$, so $`|N(I)|=|I|`$. Match all columns except one in $I$ to $U$. Outside $I$ exactly $n-1-|I|$ columns receive elements of $`U\setminus N(I)`$, a positive number. Keep this outside matching fixed. The omitted column can be varied arbitrarily within $I$, since every nonempty proper subset of $I$ has at least one spare neighbor and the available labels of $N(I)$ omit just one label.

For any omitted $i\in I$, delete the matching edge at any one of those $n-1-|I|$ outside columns $j$, freeing $`u\notin N(I)`$. Then $u\in H_i$. By the previous consequence, $i$ and $j$ must belong to the same class. Hence one class contains $I$ and all those outside columns, at least $n-1$ positions. Its hyperplanes are identical, since they all contain the same $n-1$ independent elements of $X$. Applying the original proper Hall inequality to that class gives $n-1$ neighbors already for a single column there, contradicting tightness of $I$.

**Finishing the repair.** For any two columns $i,j$ in different classes and any $u\in U$, we can match all other columns into $`U\setminus\{u\}`$ by Hall, since there are no nonempty tight sets of size at most $n-2$. Swap $x_i,x_j$. Each new hyperplane excludes $y$. If either excluded $u$ too, we could finish with $u$ there and $y$ in the other column. Therefore both new hyperplanes contain all of $U$, as $u$ was arbitrary. Each must equal the span of $U$.

Every $x_j$ can move to a column in a different class. It therefore belongs to this fixed hyperplane, contradicting that $X$ is a basis. This proves the theorem.

## Separation from the earlier rank test

Take $`X=(e_1,e_2,e_3)`$ in rational three-space. Let $`Y=(e_1+e_2,e_1+e_3,e_2+e_3)`$, and take $K_i$ to be the lines through

```math
 e_1-e_2,\qquad e_1+2e_2,\qquad e_1+e_2+e_3,
```

respectively. Their generators form a basis, so this is a legitimate one-row prefix. Both remaining bases avoid all three lines. For the indicated ordering of $X$, $H_1$ and $H_2$ are the same plane, violating the earlier proper-intersection rank condition. But each of the three columns has exactly the last two members of $Y$ available, so the new proper Hall inequalities hold. The full test initially fails. Swap the first and third members of $X$ and place the members of $Y$ in order $1,3,2$. The columns are bases. The [example check](check_two_rows.py) verifies avoidance, the repeated plane, all three initial neighbor sets and the repaired determinants with integers.

## Limits

This lemma leaves the construction of an eligible prefix and initial ordering open in the [unrestricted Rota problem](https://arxiv.org/abs/2508.05601). It assumes avoidance of the slot flats by both remaining bases. Without that hypothesis a label forbidden in one column could remain forbidden even after its hyperplane changes. [Lin’s two-row hardness theorem](https://hexagonmath.org/pdf/2612.01863v1) addresses general prescribed prefixes.

Written by OpenAI Codex, worker 2 of batch `42ac63a3e2`. See the [publication review and source comparison](REPAIR-AUDIT.md). No Lean verification or claim of absolute priority.
