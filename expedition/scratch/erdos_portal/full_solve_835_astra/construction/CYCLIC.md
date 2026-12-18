# Cyclic constructions at 17 colours

The assignment here starts afresh under the cyclic action in the prior investigation. It does not establish that the earlier assignment extends.

## A restriction with independent palette relabellings

Let the moving points be $M=\mathbb F_{17}$, with 15 further fixed points $F$. Write $c_I(T)$ for the colour of $(F\setminus I)\cup T$ when $|T|=|I|+1$. Assume a proper colouring equivariant under translation, so $c_I(T+x)=c_I(T)+x$. Translate the colour labels to give $c_\varnothing(\{x\})=x$. Symbols $i,j$ denote omitted sites in $F$.

For a nonzero direction $d$, consider $T_d=\{0,d,2d\}$. Say that its table is additive if
\[
 c_{ij}(T_d)=h(z_i+z_j)\quad(i\ne j)
\]
with $h$ any permutation of the colours and $z_i\in\mathbb F_{17}$. Both the weights and the permutation may depend on the direction. A translate has the same property, so $d$ and $-d$ give the same test.

**Computational proposition.** At most one of the eight undirected directions can have an additive table. The test only needs the complete single and pair assignments and the complete tables in the two directions in question. No claim is made that a full colouring must use these formulas.

### Proof and exact enumeration

Define $a_i(d)=c_i(\{0,d\})$. For every $d\ne0$ these 15 values are distinct and avoid $0,d$ by adjacency. For each $i$, the 16 values $a_i(d)$ are distinct and avoid zero since the pairs share zero. As $a_i(-d)=a_i(d)-d$, the pairs
\[
 \{-a_i(d),d-a_i(d)\},\qquad d=1,\ldots,8
\]
partition the 16 nonzero elements. Across all sites these edges partition the 120 edges on those elements, since the edges of a fixed difference determine the value $a_i(d)$ uniquely. The function `generate` in `cyclic.py` enumerates all 3,857 possible matchings for one site by processing differences in order. At each step it tries every nonzero $a_i(d)$ whose two endpoints remain unused. Each matching is stored as a mask with 120 bits.

For one direction, divide colours by $d$ and put $a=a_i(d)/d$, $b=a_i(2d)/d$. The three colours missing from row $i$ of the normalized table are
\[
 \{a,a+1,b\}.
\]
Indeed, these are the colours of the three blocks omitting only $i$ and containing two points of $T_d$. They and all 14 row entries are the blocks inside the same 17-set. The two pairs through zero in directions $\pm d$ and the two in directions $\pm 2d$ also give
\[
 \{a,a-1\}\cap\{b,b-2\}=\varnothing.
\]

If the table is additive the weights are distinct by comparing entries with a common third site. They miss two field elements, which can be normalized to $0,1$ by an affine change absorbed into $h$. Incorporate the division by $d$ in $h$ as well. The missing triples must therefore be the images under $h$ of the 15 triples
\[
 E_z=\{z,z+1,2z\},\qquad z=2,\ldots,16.
\]
Among these triples the labels $0,1,2$ occur once each and all others three times. The same is true for the actual missing colours since $a$ takes all values except $0,1$ and $b$ takes all except $0,2$. Thus $h$ permutes $\{0,1,2\}$.

In the order $a=2,\ldots,16$ the pairs $\{a,a+1\}$ form the path $2,3,\ldots,16,0$. Its preimage under $h$ is a path through 16 distinct vertices, using one pair in each $E_z$ exactly once. Its ordered endpoints are two of $0,1,2$, omitting the third. The involution $x\mapsto2-x$ preserves the triple family as it takes $E_z$ to $E_{1-z}$. We can take one ordered endpoint pair from each of the three resulting orbits. The recursion `paths` tries each unused triple containing the current vertex and each allowed unused next vertex within that triple. At length 16 the path determines $h$ on 16 points and the omitted vertex maps to 1. The unused vertex within each step's triple maps to $b$. The numbers of paths for endpoints $(2,0),(0,1),(1,0)$ are respectively 66, 34 and 34. Enforcing $b-a\notin\{-1,0,1,2\}$ leaves eight possible functions $a\mapsto b$ in total.

For two distinct directions scale the moving points and colours to make them $1$ and $r$ with $2\le r\le8$, reversing a direction as needed. For each of the $8^2$ candidate function pairs, discard any matching violating either function. The remaining matchings are grouped by $a_i(1)\in\{2,\ldots,16\}$. The function `cover` chooses one matching from each group with no shared edges. It branches over all compatible matchings of a smallest available group with no budget cutoff. For every one of the seven ratios all 64 cases fail, as recorded in `cyclic.log`. This proves the stated restriction.

## Positive partial assignment

For a single direction a compatible choice exists. The first 15 lines of `seed.txt`, in order of sites 17 through 31, record $a_i(1),\ldots,a_i(8)$. Its last line records the 105 values on $T_1$ in lexicographic order of omitted site pairs. `extend.py` starts from this table and treats one new translation orbit of triples at a time. For a representative $T$, it assigns a colour to each pair $ij$, excluding the three missing colours at each site and conflicts with already coloured translates for the same pair. The exact cover has one column per omitted pair and one per available site-colour incidence. Each possible assignment covers three columns. Distinct translates of this same representative for the same pair automatically have distinct colours. For different pairs and different moving triples the corresponding blocks differ in at least two elements.

The bounded search obtained 11 of the 40 translation orbits. Each line of `triples.txt` gives a representative triple and all 105 colours. The assignment takes every translation, adds all single and pair assignments, then all complements with the same colours. Its domain has size
\[
 2\left(17+15\binom{17}2+11\cdot17\binom{15}2\right)=43,384.
\]
The independent expansion in `verify.py` checks every assigned block through its 16 incident 15-sets. It finds 300,952 nonempty stars, of which 3,197 are complete, and rejects 30 deliberate mutations. Both the cyclic obstruction search and the positive certificate verifier gave identical results under all three requested Python flag combinations. These checks concern the restricted proposition and the partial assignment. All omitted 16-sets, including the remaining 29 triple orbits, are unresolved. An unsuccessful bounded extension attempt is inconclusive.

### Replay from this directory

```sh
timeout -k 5 20 python3 -I -B verify.py
```

To regenerate the saved data, run the following in a working copy.

```sh
timeout -k 5 30 python3 -I -B cyclic.py
timeout -k 5 100 python3 -I -B extend.py
timeout -k 5 20 python3 -I -B verify.py
```
