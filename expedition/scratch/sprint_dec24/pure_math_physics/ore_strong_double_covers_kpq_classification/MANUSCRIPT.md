# When a double cover of a complete bipartite graph needs $pq$ strong edge colours

Let $G(S)$ be the double cover of $K_{p,q}$ with binary sign matrix $S$. We prove that $\chi'_s(G(S))=pq$ if and only if the switching-normalized matrix has binary rank at most one. A rank-two minor yields six lifted edges that can be recoloured with two colours. Each edge-disjoint repetition of this construction saves one more colour.

## Foundations and scope

Fouquet and Jolivet introduced strong edge colouring in 1983. [Fouquet and Jolivet (1983)](https://combinatorialpress.com/ars/vol16a/)

Erdős and Nešetřil posed the strong chromatic index problem at a Prague seminar in 1985. Erdős published it in 1988, and Faudree, Gyárfás, Schelp and Tuza recorded the seminar attribution in 1989. [Erdős (1988)](https://webmail.math-inst.hu/~p_erdos/1988-27.pdf) · [Faudree et al. (1989)](https://users.renyi.hu/~gyarfas/Cikkek/42_FaudreeGyarfasSchelpTuza_InducedMathingsInBipartiteGraphs.pdf)

Faudree, Gyárfás, Schelp and Tuza studied the bipartite case in 1990. Complete bipartite graphs give the example $\chi'_s(K_{p,q})=pq$. [Faudree et al. (1990)](https://combinatorialpress.com/ars/vol29b/)

The Brualdi–Quinn Massey conjecture, recorded by Mahdian, asks whether $\chi'_s(G)\le\Delta_A\Delta_B$ for every bipartite graph with partwise maximum degrees $\Delta_A,\Delta_B$. [Brualdi and Quinn Massey (1993)](https://doi.org/10.1016/0012-365X(93)90286-3) · [Mahdian (2000)](https://www.cs.toronto.edu/dcs/theses/MSc/1999-00/Mahdian.msc.pdf)

The sheet relabelling is standard signed-graph switching. The result here classifies attainment of the degree-product bound for all double covers of complete bipartite graphs. At higher rank it supplies upper bounds on the index. The general degree-product conjecture concerns a larger class of graphs. [Zaslavsky (1982)](https://doi.org/10.1016/0166-218X(82)90033-6)

## Covers, conflicts, and switching

Take disjoint index sets $A=\{0,\ldots,p-1\}$ and $B=\{0,\ldots,q-1\}$ with $p,q\ge 1$. Each base vertex has two copies, indexed by $\mathbb F_2$. For each $(i,j)\in A\times B$ and $x\in\mathbb F_2$, put an edge between the left vertex $(i,x)_A$ and the right vertex $(j,x\oplus S_{ij})_B$. Here $\oplus$ is addition in $\mathbb F_2$.

Each base edge lifts to a perfect matching between its two fibres, so this construction includes every double cover over the given base. There are $2pq$ edges. Each vertex over $A$ has degree $q$ and each vertex over $B$ has degree $p$.

Two edges conflict if they share an endpoint or if an edge joins their endpoints. An induced matching is a set of pairwise nonconflicting edges. The strong chromatic index $\chi'_s(G)$ is the minimum number of induced matchings partitioning $E(G)$, or equivalently the chromatic number of $L(G)^2$. Write $\alpha_{\rm ind}(G)$ for the largest induced matching size.

Relabel sheets over row $i$ by $r_i$ and over column $j$ by $c_j$. The new sign is $S_{ij}\oplus r_i\oplus c_j$. Taking $r_i=S_{i0}$ and $c_j=S_{0j}\oplus S_{00}$ yields
$$
N_{ij}=S_{ij}\oplus S_{i0}\oplus S_{0j}\oplus S_{00},
\qquad N_{0j}=N_{i0}=0.
$$

The four terms cancel every added row or column bit in pairs. Thus $N$ is unchanged by switching, and equal normalized matrices give switching-equivalent sign matrices. Each interior entry is the parity of the four signs around the base rectangle with corners $(0,0)$ and $(i,j)$. The full matrix and its interior $(p-1)\times(q-1)$ matrix have the same binary rank.

The rank is also independent of the choice of anchor row and column. Starting from $N$, reanchoring the rows replaces every row by its sum with the new anchor row. The original zero row then yields the new anchor row's old value, so the row span is preserved. The same argument on columns gives the claim for reanchoring both sides.

## The classification theorem

Let $r=\operatorname{rank}_{\mathbb F_2}N$. Every $G(S)$ admits a strong colouring with $pq$ colours. If $r\le 1$, then $\chi'_s(G(S))=pq$. If $r\ge 2$, then $G(S)$ admits a strong colouring with $pq-1$ colours.

### One colour for each base edge

For fixed $(i,j)$, among the four endpoints over $i$ and $j$ the only edges are the two lifts of $(i,j)$. Indeed, the lift rule sends each left sheet to a unique right sheet over $j$. Those two edges form an induced matching. Giving each base edge its own colour proves $\chi'_s(G(S))\le pq$.

### Rank zero

Rank zero is the balanced case. All four-cycle sign parities vanish, since switching to $N=0$ makes every sign zero. Conversely, vanishing parities on the anchored rectangles force $N=0$.

With $N=0$, the cover is the disjoint union of two copies of $K_{p,q}$. Within one copy, two edges either share a vertex or have a cross edge between their endpoints. The largest induced matching therefore has one edge from each copy. Partitioning the $2pq$ edges into classes of size at most two requires $pq$ colours.

### Rank one

Write $N=uv^{\mathsf T}$ over $\mathbb F_2$. Both bit values occur in each factor: the factors are nonzero, and the anchored zero row and column give $u_0=v_0=0$. Partition vertices by side, factor bit and sheet. For a left type $(a,x)$ and right type $(b,y)$, all edges between the two parts are present exactly when $y=x\oplus ab$.

The eight parts in cyclic order, with subscripts giving the factor bit and sheet, are
$$
A_{00},\ B_{10},\ A_{11},\ B_{01},\ A_{01},\ B_{11},\ A_{10},\ B_{00}.
$$
Each part is joined to its two neighbours in this order. The cover is a connected blow-up of $C_8$, with a nonempty part at each cycle vertex and a complete bipartite join at each cycle edge.

Edges projecting to the same cycle edge conflict by completeness of the join. When their projections meet at a cycle vertex, each endpoint in the common part also joins the opposite endpoint of the other edge. If disjoint projected edges have adjacent endpoints, the corresponding complete join gives a conflict. An induced matching thus projects to one of the same size in $C_8$.

Three induced matching edges in a cycle require their six endpoints and at least one unused vertex in each of the three cyclic gaps between successive edges. This would require at least nine vertices. Hence $\alpha_{\rm ind}(G(S))\le 2$, and a lift pair attains two. Counting the $2pq$ edges again gives $\chi'_s(G(S))\ge pq$.

### Rank at least two

There is a nonsingular $2\times2$ minor of $N$. Its rows and columns avoid the anchors. Adjoin row $0$ and column $0$ to obtain a $3\times3$ submatrix. Each column gives a vector in $\mathbb F_2^3$. Consider these vectors modulo the span of the constant vector $\mathbf 1=(1,1,1)^{\mathsf T}$.

The three column classes are distinct. They have representatives with first coordinate zero, and the two columns of the minor are independent. The quotient has four classes. Let $m$ be the missing class. Adding a representative of $m$ to every column, by switching rows, leaves the three nonzero classes. Each has a unique representative of weight two. Column switches choose those representatives.

The three resulting columns each have one zero, in distinct rows. Order the columns so that the zeros lie on the diagonal. Each diagonal base edge has a lift on each sheet with both endpoints on that sheet. For a fixed sheet, the three diagonal lifts are disjoint. Every off-diagonal sign is one, so none of the cross edges joins two endpoints on that sheet.

The two sheets therefore give two induced matchings of size three. Undo the switches to get the matchings in the original cover. Any joining edge would lie between the selected row and column fibres, so the submatrix suffices to check the matchings in the whole cover. Replacing the three diagonal lift-pair colours by two fresh colours leaves $pq-1$ colours.

## Packing witnessed triples

Call three base edges a witnessed diagonal triple when they use distinct rows and distinct columns, and their $3\times3$ submatrix can be switched to zero on those three cells and one elsewhere. This condition is relative to the specified diagonal. For each witness, the two induced matchings partition the six lifts of its three base edges.

Let $k$ witnessed triples be edge-disjoint in the base. Use two fresh colours per triple and one colour for each remaining lift pair. All classes are induced matchings, and the colour count is
$$
2k+(pq-3k)=pq-k.
$$
The triples may share base vertices, and their witnessing submatrices may overlap. Only the three diagonal base edges of each triple enter its palette.

## Exact finite verification

The **primary verifier** uses binary row reduction. It checks the rank-zero split, the rank-one cycle projection, and the absence of an induced triple at those ranks. At higher rank it finds a minor, translates the three column classes, assigns the two lifted classes, and checks each same-colour pair for conflict.

The **independent oracle** counts kernel vectors to obtain the rank. It constructs the graph from vertex adjacency, forms the line graph from incidence, and takes its square by expanding the line graph neighbourhoods. A maximum clique search in the complement gives the exact maximum induced matching size. The oracle checks every same-colour pair and obtains its own size-three witnesses from the graph.

Both engines enumerate every normalized matrix in each shape below. For $p+q\le 6$, they check every gauge modulo the simultaneous flip of all vertices. For the larger shapes, they check the zero gauge, three single-vertex flips, the all-ones gauge on the free bits, and two masks derived from the matrix index, with repeats removed. A gauge is a choice of sheet flip at each vertex.

| Shape | Matrices | Index equals $pq$ | Verified colouring with $pq-1$ colours |
| --- | ---: | ---: | ---: |
| $1\times 1$ | 1 | 1 | 0 |
| $1\times 4$ | 1 | 1 | 0 |
| $2\times 2$ | 2 | 2 | 0 |
| $2\times 3$ | 4 | 4 | 0 |
| $3\times 2$ | 4 | 4 | 0 |
| $3\times 3$ | 16 | 10 | 6 |
| $3\times 4$ | 64 | 22 | 42 |
| $4\times 1$ | 1 | 1 | 0 |
| $4\times 3$ | 64 | 22 | 42 |
| $4\times 4$ | 512 | 50 | 462 |
| Total | 669 | 117 | 552 |

The [certificate data](CERTIFICATES.json) also give six full sign matrices and strong colour tables, with the lift order $(i,j,x)$ and $x$ varying fastest. The three larger packings allow repeated base vertices. In the two-triple example, for instance, both triples use left vertex $2$, with distinct base edges.

| Shape | Normalized rank | Packed triples | Verified colour count |
| --- | ---: | ---: | ---: |
| $2\times 3$ | 0 | 0 | 6 |
| $3\times 4$ | 1 | 0 | 12 |
| $3\times 3$ | 2 | 1 | 8 |
| $5\times 6$ | 4 | 2 | 28 |
| $6\times 7$ | 5 | 3 | 39 |
| $8\times 8$ | 5 | 4 | 60 |

The finite checks use integer arithmetic. The bundled receipt records the gauge totals, the oracle's matching numbers, and the outcome of every paired source mutation, certificate alteration, and crash control.
