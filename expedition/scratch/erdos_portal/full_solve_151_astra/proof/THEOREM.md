# Triangle-supported degree at most eight

**Theorem.** Let $G$ be a finite $K_4$-free graph. Suppose that at each vertex at most eight incident edges belong to at least one triangle. The number of other incident edges is unrestricted. There is a red-blue edge colouring with no monochromatic triangle. Consequently $\tau(G)\le |V(G)|-H(|V(G)|)$.

This is a restricted all-orders result. The proof uses no finite enumeration. Its two-centre argument is related to the extension strategy in [21ybv, Sections 10–12](https://zenodo.org/records/24753679). The matching argument below handles the remaining bounded-degree cubic case directly.

## Minimal graph

Choose a counterexample to the colouring statement with fewest edges, and discard isolates. Write $M$ for it. All subgraphs inherit the hypothesis. Each edge is in at least two triangles, since an edge in at most one triangle can be coloured last. Thus $\Delta(M)\le8$. The graph whose vertices are the edges of $M$, joining two if they lie in a common triangle, is connected. Otherwise colour its components separately by minimality.

The link $L_u=M[N_M(u)]$ is triangle-free. If it becomes bipartite upon deletion of at most one edge, first colour $M-u$ by minimality. Colour the spokes from $u$ by the two classes. Swap the classes if necessary so a possible internal edge has colour opposite to its endpoint spokes. This extends the colouring, a contradiction.

## Edges lying in at least four triangles

Suppose $uv$ is such an edge. Put $C=N(u)\cap N(v)$, $X=N(u)\setminus(C\cup\{v\})$, $Y=N(v)\setminus(C\cup\{u\})$. The set $C$ is independent by $K_4$-freeness. In $L_u$ all edges except those internal to $X$ go between $C$ and $X\cup\{v\}$. Thus $X$ has at least two internal edges. Since $|X|\le3$ and its graph is triangle-free, it induces a three-vertex path, and $|C|=4$. Likewise $Y$ induces a three-vertex path.

Colour $M-\{u,v\}$ by minimality. In $L_u-v$, each member of $C$ sees a nonempty independent subset of $X$. Nonemptiness follows because $uc$, for $c\in C$, lies in at least two triangles. Such a subset consists of the middle vertex alone or of one or both ends. Hence $L_u-v$ is bipartite. Give the spokes from $u$ into $X\cup C$ the colours of this bipartition. We may swap them. Do the same independently at $v$ using $Y$.

These assignments avoid monochromatic triangles except possibly at $uv$. They partition $C$ into four cells according to the ordered pair of spoke colours. If a cell is empty, swap the two sides' colours independently to make the red-red cell empty, then give $uv$ red. If all four cells are nonempty, each has size one. The two colours on the $u$ side both occur on $C$, so some $c\in C$ sees just the middle vertex $x$ of $X$. Orient the colours at $u$ and $v$ to make $uc$ and $vc$ both the colour of the already coloured edge $cx$. Now flip $uc$. No monochromatic triangle at $u$ avoiding $v$ is created, since the only one using $uc$ is $ucx$, whose edges $uc$ and $cx$ now differ. The formerly unique cell containing $c$ is empty. Give $uv$ the colour of $cx$. This contradiction proves the codegree bound three.

## Matching triangles to edges

In the triangle-edge incidence bipartite graph, each triangle has degree three and every graph edge has degree at most three. By incidence counting, Hall's condition holds on the triangle side. Choose a matching assigning to every triangle one of its edges. Construct a digraph with the edges of $M$ as vertices. From each assigned edge point to both other edges of its triangle. It is weakly connected by incidence connectivity.

If some graph edge is unassigned, every vertex can reach an unassigned edge. Indeed the set of vertices unable to do so has no outgoing arc to its complement. Each vertex of this set has outdegree two and indegree at most two. Counting internal arcs shows there is no entering arc either. Weak connectivity then forces this set to be empty. Colour by parity of shortest directed distance to the unassigned edges. Each assigned edge has a differently coloured out-neighbour, solving all triangles.

Thus every edge must be assigned. Counting shows each edge lies in exactly three triangles. For any perfect matching the digraph is strongly connected by the same cut argument, since indegree and outdegree are both two. It now suffices to find a perfect matching giving a directed even cycle. Colour the cycle alternately, then give each remaining vertex a colour opposite to a chosen out-neighbour one step closer to the cycle. Again every triangle has both colours.

## Extending a four-cycle

Each link is now cubic and triangle-free with at most eight vertices, and nonbipartite. A shortest odd cycle is induced. Its length cannot be seven since each cycle vertex would need a neighbour outside it, exceeding the capacity of the one possible outside vertex. For a five-cycle the five required external incidences force three outside vertices, since the link has even order. Those three span two edges by cubicity, hence a path. The two path ends see two disjoint independent pairs on the cycle and the middle sees the remaining cycle vertex. Up to symmetry, numbering the cycle consecutively $0,1,2,3,4$, the middle sees $0$ and the ends see $\{1,3\}$ and $\{2,4\}$. This is the Wagner graph. Explicitly, writing the corresponding path as $a,b,c$, the cyclic order $0,1,2,c,b,a,3,4$ gives an eight-cycle with the four opposite chords. Thus the link has a four-cycle. After deletion of any vertex it stays connected and has no bridge. Indeed deleting position zero leaves the path through positions $1,\dots,7$ with chords $15,26,37$, whose cycles cover every edge.

Fix a vertex $x$ and a link four-cycle $a_1a_2a_3a_4a_1$. Prescribe the assignments of triangles $xa_i a_{i+1}$ to $xa_i$, indices modulo four. These give the directed even cycle sought. To extend, remove the four prescribed triangles and four spokes from the incidence graph.

Suppose Hall fails in the remainder. Let $U$ be a deficient family of remaining triangles and $W$ its remaining edge neighbours. Among the $3|U|$ incidences, let $r$ touch removed spokes. Each such spoke was in two prescribed triangles and has just one incidence left, so $r\le4$. The number of incidences of $W$ with triangles outside $U$ is
\[
  3|W|-(3|U|-r)\le r-3\le1.
\]
In particular $r\ge3$. Pick an incidence counted by $r$, say $xa_i z\in U$. Then $a_i z\in W$ and $z\ne x$.

In the link of $a_i$ with $x$ deleted, mark precisely the vertices $y$ with $a_i y\in W$. This marks at least $z$. A link edge between a marked and an unmarked vertex would correspond to a triangle outside $U$, since its unmarked spoke at $a_i$ remains available and is absent from $W$. Each such crossing uses a distinct incidence of $W$ with a triangle outside $U$. There can be at most one crossing. Connectedness and absence of bridges imply all vertices are marked. In particular the two cycle edges at $a_i$ are in $W$. They meet two distinct prescribed triangles, both outside $U$, a contradiction. Hall therefore extends the prescribed matching. This finishes the colouring proof.

## Application to the transversal

Colour all edges outside triangles red as well. The red graph is triangle-free. Every nontrivial maximal clique of $G$ is a lone edge or a triangle, and contains a red edge. Any independent set of size $H(|V(G)|)$ in the red graph therefore has a complement meeting all required cliques.

## A wider condition allowing unbounded degrees in triangles

Let $s(v)$ count neighbours joined to $v$ by edges lying in triangles of $G$. The same conclusion holds for a $K_4$-free graph under both of these assumptions.

* For every edge belonging to at least four triangles, either one endpoint has $s\le 7$ or both have $s\le8$.
* The vertices with $s\ge10$ induce a graph of maximum degree at most one.

Indeed, choose an edge-minimal noncolourable subgraph $M$ of the fixed host $G$, retaining the original $s$ values throughout. Each remaining vertex has degree in $M$ at most its original $s$. For an edge $uv$ with at least four common neighbours in $M$, the argument about $X,Y$ still requires each to span at least two edges and hence to have at least three vertices. This forces both endpoints to have degree at least eight. By the first assumption both then have degree exactly eight, and the two-centre proof applies unchanged.

In the cubic incidence case, every vertex with $s\le9$ has a Wagner link, since its link is cubic, nonbipartite, triangle-free, and of even order at most nine. A triangle of $M$ contains such a vertex $x$ by the second assumption. In its link, at most two vertices of a four-cycle can have $s\ge10$, since three would give a path of length two among them. In the Hall failure argument, the at least three incidences counted by $r$ use distinct removed spokes. One therefore has an endpoint $a_i$ with $s(a_i)\le9$, giving precisely the second Wagner link used in the proof.

## Limitation of the link argument

Without $K_4$-freeness, a failed extension can already occur on a link containing a triangle. On vertices $0,\ldots,7$ take the edges
\[
  R=\{04,16,27,37,56\},\qquad B=\{06,15,17,25,36,47\}.
\]
All other pairs are absent. The sole triangle is $156$ and it is mixed. To add a centre adjacent to all eight vertices while keeping red triangle-free and hitting every maximal clique through the centre, its red neighbours must be independent in $R$ and must meet each of $25,06,36,17,47$. If they include 6, they exclude 1 and 5, forcing both 2 and 7 despite the red edge 27. If they exclude 6 they include 0 and 3, excluding both 4 and 7. This shows failure for the prescribed boundary colouring only. It is no obstruction to the numerical conjecture.
