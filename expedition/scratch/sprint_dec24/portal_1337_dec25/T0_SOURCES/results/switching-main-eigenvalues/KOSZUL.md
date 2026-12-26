# A rank criterion for switching main eigenvalues

**Theorem 1.** Let $G$ be any finite simple graph, and let $s$ count its integer adjacency eigenvalues of multiplicity one. There is a vertex switching after which **all but at most** $`\lfloor s/2\rfloor`$ eigenvalues are main. Every exception is a simple integer eigenvalue. In particular one switching suffices for the entire spectrum if $`s\le1`$.

The result allows disconnected graphs. It provides a power saving in the number of vertices for the two ways of counting misses in the [asymptotic switching theorem](https://arxiv.org/abs/2609.27046). The missing count is at most $`(24e)^{1/3}/2+1/2`$ for $e$ edges, hence $`O(n^{2/3})`$ for all graphs of order $n$ and $`O(n^{1/3})`$ for trees. Indeed the sum of the squares of $s$ distinct integers is at least $`s(s^2-1)/12`$, by choosing the integers nearest zero. The trace of the square of the adjacency matrix is $2e$. For $`s\ge 1`$ use $`(s-1)^3\le s(s^2-1)`$.

## A product of linear forms

Identify a real subspace of $`\mathbb R^n`$ with a space of linear forms in $`x_1,\ldots,x_n`$ by the dot product. Write

```math
A=\mathbb R[x_1,\ldots,x_n]/(x_1^2,\ldots,x_n^2).
```

**Theorem 2.** Let $`U_1,\ldots,U_m`$ be spaces of linear forms. Assume that for every nonempty set of indices $S$,

```math
 \dim\left(\sum_{i\in S} U_i\right)\ \ge\ 2|S|-1.
 \tag{1}
```

Then we can choose $`u_i\in U_i`$ with $`u_1\cdots u_m\ne0`$ in $A$. In particular one sign vector has nonzero projection onto every $U_i$.

For the last assertion, take the product in the ordinary polynomial ring and evaluate on the sign cube. The multilinear reduction replaces each square by one. Its terms of degree $m$ are exactly the product in $A$, since every term with a repeated variable drops in degree. Distinct squarefree monomials are orthogonal under uniform measure on the cube. The reduced function is therefore nonzero somewhere, and there each chosen form is nonzero.

The threshold in (1) is sharp for two mutually orthogonal lines. There are related obstructions in higher dimensions. For $`m\ge2`$ take the $m-1$ lines spanned by differences on disjoint pairs of coordinates, and the space spanned by the sums on those same pairs. Any signing hitting all the differences misses the last space. This example shows why dimension alone does not settle arbitrary collections of simple eigenvalues.

## The degree estimate

We give the algebra argument explicitly. For any list of real linear forms $`b_1,\ldots,b_d`$ and corresponding formal basis $`e_1,\ldots,e_d`$, use the Koszul chain differential

```math
 \partial (a\otimes e_{i_1}\wedge\cdots\wedge e_{i_k})
 =
 \sum_{j=1}^k (-1)^{j-1} b_{i_j} a
 \otimes e_{i_1}\wedge\cdots\wedge\widehat{e_{i_j}}\wedge\cdots\wedge e_{i_k}.
```

Coefficients are in $A$. The hat means omission. The differential has square zero by cancellation, raises the coefficient degree by one and lowers the exterior degree by one.

For **independent** forms, every cycle of exterior degree $k$ with homogeneous coefficient degree $`q\lt k`$ is a boundary. First use a full basis. Changing the formal basis gives the same complex for any basis of linear forms, so use the coordinate forms. The complex is then a tensor product over the reals of the one-variable complexes. Each has two homology representatives, $1$ in exterior degree zero and $`x_i\otimes e_i`$ in exterior degree one. Indeed the two other basis elements are paired by the differential. Taking tensor products leaves homology only in coefficient degree $k$ at exterior degree $k$. To see this directly, any summand containing one of the paired complexes is contractible by reversing its isomorphism on that factor with the usual tensor sign.

For a shorter independent list, if there is a counterexample at exterior degree $k$, take one of minimum coefficient degree $q$. Adjoin a new independent form $b$ with formal symbol $e$ placed first. The cycle survives. Otherwise it is the differential of an expression $`u+e\wedge v`$ of coefficient degree $q-1$, so $`\partial v=0`$ in the old list and the original cycle equals $`\partial u+bv`$. Here $v$ has exterior degree $k$, hence is already a boundary by minimality. This would make the original cycle a boundary. When $q=0$ there is no chain of coefficient degree $-1$. Repeating to a full basis proves the claim.

Now use the cochain differential

```math
 D(a\otimes w)=\sum_{j=1}^d b_j a\otimes(e_j\wedge w).
```

On cochains of exterior degree $p$, use only coefficients in the homogeneous piece $A_p$. This gives a complex since $D$ raises both degrees by one. If the list has rank $r$, its cohomology in position $p$ vanishes whenever $`2p\lt r`$. In fact, change basis to $r$ independent forms and zeros. Split off each possible exterior monomial on the zero symbols, say of size $t$. Complementing exterior indices among the $r$ other symbols identifies the remaining differential up to signs with the chain differential just proved exact in this range. The chain degree is $`r-(p-t)\gt p`$ and the coefficient degree is $p$. A primitive has coefficient degree $p-1$ as required.

## Putting every group into the product

Use one basis for each $U_i$ as a block of forms with its own formal symbols, even when different blocks overlap as spaces of forms. For $`T\subseteq S\subseteq\{1,\ldots,m\}`$, let $`K_T(S)`$ be the above cochain complex for the blocks in $S$, restricted to exterior monomials using at least one symbol from **each** block in $T$. This is a subcomplex because exterior multiplication cannot delete a symbol.

We claim that for every nonempty $S$ and every proper subset $T$ of $S$,

```math
 H^{|S|-1}(K_T(S))=0. \tag{2}
```

For empty $T$ this is the degree estimate with $`p=|S|-1`$ and (1). For $`j\in T`$, dropping all terms using any symbol of block $j$ gives the short exact sequence

```math
0\longrightarrow K_T(S)
\longrightarrow K_{T\setminus\{j\}}(S)
\longrightarrow K_{T\setminus\{j\}}(S\setminus\{j\})
\longrightarrow0.
```

In the cohomology sequence, the groups on either side of the one in (2) vanish by induction on $|T|$. They are the last complex in degree $`|S|-2`$ and the middle complex in degree $`|S|-1`$. The last complex still has at least one block that is not required. This proves (2).

Start with $T$ empty. For any $`i\notin T`$ put $`S=T\cup\{i\}`$. The same exact sequence, now adding a requirement on $i$, gives an injection

```math
 H^{|T|}(K_T(T))\ \longrightarrow H^{|T|+1}(K_S(S)).
```

Indeed its kernel is the image from $`H^{|T|}(K_T(S))`$, zero by (2). For clarity, the connecting map lifts a cocycle without introducing symbols of $i$, then applies $D$. The result is precisely exterior multiplication with the block $i$ and multiplication by the corresponding linear forms. If it were a boundary in the kernel complex, subtracting a primitive from the lift would give a cocycle in the middle complex.

The initial group is the real line in degree zero. Successive injections take $1$ to a nonzero class in degree $m$, represented by the product of the $m$ block differentials applied to $1$. Each exterior coefficient of this representative is, up to sign, the product of one basis form from each block. At least one such coefficient is nonzero in $A$. This proves Theorem 2.

## Applying the rank criterion

For an integral symmetric matrix $M$ and any rational vector $a$, the least monic polynomial $p$ with $`p(M)a=0`$ is rational. Indeed the first dependence among the successive vectors $`a,Ma,M^2a,\ldots`$ can be computed over the rationals. By the spectral theorem, $p$ is the product of the distinct linear factors corresponding to the eigenspaces on which $a$ has nonzero projection. Thus all roots of an irreducible rational factor $f$ of the characteristic polynomial are hit together or missed together.

Use the spaces $`\ker f(M)`$, one per distinct irreducible factor. These are mutually orthogonal. All have dimension at least two except for the lines belonging to simple integer eigenvalues, since rational eigenvalues are integral. Pair the lines arbitrarily and replace each pair by its two-dimensional sum, leaving a single line if their number is odd. Any $h$ resulting spaces have total dimension at least $2h-1$. By Theorem 2 there is a sign vector hitting every space. It hits all the original eigenspaces except possibly one line per pair.

Apply this to the adjacency matrix. Conjugating by the diagonal sign matrix gives the switched matrix. An eigenvalue of that matrix is main precisely when some original eigenvector has nonzero dot product with the chosen sign vector. This proves Theorem 1.

One can first discard any simple integer line that no sign vector misses. A sufficient test is that the entries of a primitive integer eigenvector sum to an odd integer, because signs do not change parity. In the bound on missed eigenvalues one may use the number of remaining simple integer lines.

## Scope and source checks

The [original conjecture](https://doi.org/10.1016/j.laa.2020.04.029) asks for **zero** misses in any connected graph other than the two specified exceptions. The new estimate [addresses issue #306](https://github.com/1337isnot1337/solved-conjectures/issues/306) and proves that assertion when at most one eigenvalue is both simple and integral. The [rational-square tree theorem](SQUARES.md) can treat all integral trees, even when there are several simple integer eigenvalues. The two signings need not be the same.

The direct inputs are spectral grouping, the elementary calculation for the Koszul complex and the squarefree coefficient argument above. The number-of-vertices estimate improves the order of the error in [Akbari, Kumar, Mohar and Pragada, Theorem 1.4](https://arxiv.org/pdf/2609.27046#page=4). Their Theorem 1.5 is parametrized by the number of distinct eigenvalues, which can be much smaller than the number of vertices. No uniform power saving in that parameter is asserted here.

The [search record](https://github.com/1337isnot1337/solved-conjectures/issues/306#issuecomment-7655785043) includes related special cases and limitations. Further searches used simple integer eigenvalues, simultaneous switching, power savings, permanental rank, independent transversals, orthogonal subspaces and Koszul complexes. The product criterion is related to [Yu’s lower bound on permanent rank, discussed by Kisley and Shader](https://cot.mathres.org/archives/2123). A nonzero permanent in an unspecified submatrix does not prescribe one row from each block. I found no prior switching result with this conclusion in the bounded search. The proof here is self-contained.

This AI-assisted proof has author checks. There is no independent mathematical review or external refereeing. The bound has since been [proved in Lean](FORMALIZATION.md).
