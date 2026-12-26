# Strike 12, Round 2 | Algebra, forest decomposition and Lean 4 handoff

## Conclusions and conventions

For every finite \(N\ge2\),
\[
 F_N=\overline{\operatorname{conv}(R_N^{>0})}
 =\overline{\operatorname{conv}(R_N)}=T_N\subseteq C_N .
\]
The last inclusion is equality for \(N=2,3\) and strict thereafter. Section 3 gives a constructive proof of integrality. The search at five vertices is an independent check.

Use Round 1's row-stochastic convention. \(P_{ij}=S_{ij}/d_i\), \(S\) is symmetric and entrywise nonnegative, \(d_i=\sum_j S_{ij}>0\). Superscript \(>0\) requires **every** entry positive. \(T_N\) imposes \(x(E(U))\le |U|-1\) for every nonempty \(U\), where \(x_{ij}=\max(P_{ij},P_{ji})\) for unordered distinct pairs. Equivalently impose all tournament scores on each \(U\), by independent choice on each pair. \(C_N\) uses only simple directed cycles of length at least three. \(F_N\) is the convex hull of deterministic row choices with no such cycles.

For a cycle shift use \(M_k(\alpha)\) as in the question, and write \(A_{k,m}\) for the **supremum** at at most \(m\) heads. Repetition allows exactly \(m\). The following entries for \(m>1\) are all **unattained** under the stated definition of \(R_N\).

| \(k\) | 1 | 2 | 3 | 4 | \(m\ge5\) |
|---|---|---|---|---|---|
| 3 | \(1/2\) | \((1+2\sqrt2)/7\) | \(2/3\) | \(2/3\) | \(2/3\) |
| 4 | \(1/2\) | \(4/7\) | \(2/3\) | \(3/4\) | \(3/4\) |
| 5 | \(1/2\) | \(1-1/(2+3t/4)\) | \(1-1/(3+G(s))\) | \(3/4\) | \(4/5\) |

Here \(3t^4+4t^3=1\), \(s^6+3s^3+3s=1\), each with a unique root in \((0,1)\), and
\(G(s)=(s^2-2s^3-s^5)/(1+s^3)\).
The two five-cycle values lie respectively in \((5868313645,5868313646)/10^{10}\) and \((6702621629,6702621630)/10^{10}\). The four-cycle rank-two primitive polynomial is \(7a-4\). The five-cycle one is
\(2021a^4-2964a^3+1374a^2-148a-27\).

## 1. RP-4 on every asymmetric slice

### Support and products

Delete zero-weight heads. Each surviving head vanishes on every zero of the target, including its diagonal. On the undirected cycle let \(e_i=S_{i,i+1}\), indices modulo \(k\). Forward and backward probabilities are \(p_i=e_i/(e_i+e_{i-1})\), \(u_i=1-p_i\). Thus \(\prod u_i=\prod(1-u_i)\), including zeros. Conversely any interior solution gives actual affinities by starting at \(e_{-1}=1\) and multiplying successively by \((1-u_i)/u_i\). The product closes the cycle. A boundary solution has both a zero and a one. A single unit failure and all other failures zero is impossible for a genuine head when \(k\ge3\), since the support must be reciprocal. One head gives \(\alpha^k=(1-\alpha)^k\), hence exactly \(1/2\).

Write \(a=\alpha>1/2,\ d=1-a\). We may assume \(a<1\) by reciprocity. Label the lighter head by \(w\le1/2\), with failures \(u\), and the other by \(1-w\), with failures \(v\). Then \(w u_i+(1-w)v_i=d\). Necessarily \(w\le d\). Otherwise \(u_i+v_i<1\) everywhere, both vectors are interior by the product equations, and multiplying \(u_i<1-v_i\) and \(v_i<1-u_i\) gives a contradiction. The second head is interior since \(1-w>d\).

### Five algebraic steps for three vertices

Use only the lighter head's three nonnegative edges \(e_0,e_1,e_2\). Clearing the other head's product equation gives
\[
 0=H=\prod_i((a-w)e_i+a e_{i-1})-\prod_i(d e_i+(d-w)e_{i-1}).
\]
This \(H\) is a polynomial residual, unrelated to the fixed plane of Round 1.

1. Put \(E=e_0e_1e_2,\ U=\sum_i e_i^2e_{i-1},\ V=\sum_i e_i^2e_{i+1}\). Collect coefficients to get
\[
 H=((2a-w)^3-(2d-w)^3)E+B(U-3E)+C(V-3E),
\quad B=a(a-w)^2-(d-w)d^2,\quad C=a^2(a-w)-(d-w)^2d .
\]
2. Both cyclic sums are at least \(3E\). For their three summands \(x,y,z\), \(xyz=E^3\), and
\[
 4((x+y+z)^3-27xyz)=(x+y-2z)^2(4x+4y+z)+27z(x-y)^2 .
\]
3. The entire irrational obstruction reduces to a rational square
\[
 \boxed{4a B=(2a(a-w)-d^2)^2+d^2(7a^2-2a-1)} .
\]
4. If \(7a^2-2a-1\ge0\), then \(B\ge0\) and \(C-B=w[a(a-w)+d(d-w)]>0\).
5. If \(E>0\) the first term is strictly positive. If \(E=0\), positive degrees require two positive edges, so \(V>0\). Either case contradicts \(H=0\).

Hence **every actual two-head mixture with \(a>1/2\) satisfies \(7a^2-2a-1<0\)**. This argument uses no symmetry of the probabilities, no optimization, and no square roots. Reflect the cycle for the lower endpoint. A blanket polynomial inequality on all \(a\) follows as well since the quadratic is negative on \([0,1/2]\).

### Sharpness and what the old plane missed

In the closure take first forward vector \((0,1,1)\), second \(((2+\sqrt2)/4,1-\sqrt2/2,1-\sqrt2/2)\), and \(w=(11-6\sqrt2)/7\). Substitution gives the root and both product equations. Section 2 constructs genuine exactly balanced approximants. The corner by itself would require \(P_{20}=1,\ P_{02}=1,\ P_{12}=1,\ P_{21}=0\). The last two entries contradict positive-degree detailed balance.

A single global plane \((4\sqrt2-4)x+y+z\le2\) on all reversible heads is false. Forward vector \((10/11,10/11,1/101)\) from edges \((10,100,1)\) violates it even using \(7/5<\sqrt2\). This does not contradict either restricted slice. For \(y,z\ge1/2\), put \(b=1-y,c=1-z\). Then \(x=bc/(1-b-c+2bc)\le(b+c)/2\), since at fixed \(b+c\le1\) the fraction increases with \(bc\), maximized at equality, and the resulting bound follows from \(b+c\le1\). On \(y=z\) the old square is valid with denominator \(D=y^2+(1-y)^2\). Neither slice is needed above.

## 2. Exact cycle laws

### Two heads for every \(k\ge3\)

Keep the preceding \(a,d,w,u\). In the heavy product equation expand by subsets of positions choosing \(u_i\) rather than \(1-u_i\). Set
\[
 E_j=\sum_{|I|=j}\prod_{i\in I}u_i\prod_{i\notin I}(1-u_i),\qquad
 B_j=a^j(a-w)^{k-j}-(d-w)^j d^{k-j}.
\]
Then \(\sum B_j E_j=0\), \(E_0=E_k\), and \(E_j\ge {k\choose j}E_0\). For interior entries this is AM–GM over all \(j\)-subsets, each coordinate appearing equally often. At the boundary the right side vanishes. The coefficients strictly increase since \(w>0,\ a>w,\ d\ge w\). Their binomial sum is \((2a-w)^k-(2d-w)^k>0\). If \(B_1\ge0\), the expansion is strictly positive in the interior. On the boundary, some \(E_j>0\) for \(j\ge2\), since the only exception would be a single unit failure with all other failures zero. Therefore \(B_1<0\).

Write \(1/d=2+g,\ t=(a-w)/d,\ n=k-1\). Dividing \(B_1\) by \(d^k\) yields \((1+g)t^n-(t-g)\), so
\[
 g<f_n(t)=\frac{t-t^n}{1+t^n},\qquad 0<t<1 .
\]
The derivative numerator \(1-nt^{n-1}-(n-1)t^n\) decreases through zero exactly once. At its root \(t_*\), \(f_n=(n-1)t_*/n\). This proves the upper bound in the table. The cases \(n=2,3\) give \(\sqrt2-1,1/2\). For \(n=4\), substitute \(t=4(2a-1)/(3(1-a))\) in the quartic and clear denominators. The reciprocal polynomial up to sign is \(z^4-4z-3\), which after \(z\mapsto z+1\) is Eisenstein at 2. The invertible rational change preserves degree. For a calculus-free four-cycle proof use \(1-3t+4t^3=(2t-1)^2(t+1)\), equivalent to \(f_3(t)\le1/3\).

### Balanced approximants, including the irrational endpoints

For \(2\le m<k\), put \(r=m-1,\ n=k-r\). For \(0<s<1\) set
\[
 t=s^r,\qquad b=(1+t)s^n/(1+s^n),\qquad
 G_{r,n}(s)=t-rb .
\]
Use \(r\) light heads each with its own distinct exceptional column among the first \(r\). Its failure there is \(M=K^{k-1}/(1+K^{k-1})\), elsewhere \(\epsilon=1/(1+K)\), \(K>1\). The last head has failures \(b/(1+t)\) in those \(r\) columns and \(1/(1+t)\) elsewhere. The odds products are one by \(s^{nr}=t^n\). Give each light head unnormalized weight \(c=(1-b)/(M-\epsilon)\) and the last weight \(1+t\). Every column has the same unnormalized failure \(1+rc\epsilon\), since \(c(M-\epsilon)=1-b\). Consequently
\[
 a_K=1-\frac{1+rc\epsilon}{1+t+rc}
 \longrightarrow 1-\frac1{m+G_{r,n}(s)} .
\]
All heads have positive degrees and every displayed finite mixture is exactly balanced. For \(r=1\) this gives \(G_{1,n}=f_n\). Rational \(s\) suffice by density. For \(r\ge n\) use \(s\downarrow0\) after \(K\to\infty\). For \(m\ge k\), average \(k\) rotations of the light head to obtain \(a=(1/(1+K^{k-1})+(k-1)K/(1+K))/k\to1-1/k\). The strict cycle bound below excludes equality.

The fewest heads approaching \(1-1/k\) is exactly \(k\) for **every** \(k\). In a converging sequence take a compact subsequence of weights and failures. In each surviving row \(\sum u_i\ge1\), with equality only for a unit coordinate vector. Indeed for an interior row the strict cycle inequality applies by realization, and any boundary row contains a one. The limiting average has sum one and all \(k\) columns positive, requiring \(k\) distinct unit vectors. This argument distinguishes closure of bounded rank from actual attainment.

### An elementary shortcut for \(k=4,m=3\) and \(k=5,m=4\)

Choose a set of \(k-1\) columns containing a maximum of each row. For an interior row let \(M\) be its maximum. If the selected sum is at most one, the \(k-2\) remaining selected entries have sum at most \(1-M\). For two entries of fixed sum \(h<1\), the product of their odds equals \(xy/(1-h+xy)\), maximized at equality. Hence for \(q=k-2\ge2\) these \(q\) odds have product at most \(((1-M)/(q-1+M))^q\). This follows by maximizing on the compact simplex and equalizing any unequal pair. The two other odds are at most \(M/(1-M)\) each. Their combined product with the first group is strictly less than one, a contradiction. A genuine boundary row has a one and at least one more positive entry. If equality on the chosen columns occurs there, the extra entry might be omitted. To rule out equality globally, at the balanced bound each such row must be supported on its chosen maximum and the omitted column. Then the chosen columns each require a distinct row contributing a one, forcing every weight to be \(1/(k-1)\) and the omitted entries to sum to one. In fact on a genuine cycle a unit failure at \(i\) implies \(e_i=0\), and **every** column except one has positive failure if this is the sole missing edge. With multiple missing edges the number of unit failures equals the number of missing edges. For \(k\ge5\), at least \(\lceil k/2\rceil\) entries are positive since the edges cover all vertices. For \(k=4\), support size two forces two disjoint edges and two unit failures. Every such row would put a one in the omitted column, contradicting balance. Equivalently the next argument excludes all boundary maximizers at once.

### The remaining case \(k=5,m=3\)

Here is a compact optimization proof. The only uses of analysis are compactness, implicit differentiation at positive entries and one-variable maximization. The derivative identities are polynomial after denominators are cleared.

Scale each failure row to \(x_{hi}=L_h u_{hi}\), where \(L_h=w_h/(1-a)\). Every column sums to one, and \(S=\sum_h L_h=1/(1-a)\) is to be maximized. Use the relaxed compact domain \(L_h\ge0,\ 0\le x_{hi}\le L_h,\ \prod_i x_{hi}=\prod_i(L_h-x_{hi})\). Each \(L_h\le2\) since some failure is at least \(1/2\) for a nonzero row. Conversely for any nonnegative row \(x\) there is a unique \(L\ge\max x_i\) solving this equation. If a coordinate vanishes take \(L=\max x_i\), otherwise the right product increases strictly from zero to infinity. For a positive row, \(L(x)\) strictly increases in each coordinate.

The construction with \(s=1/4\) gives \(S>3\) in the limit. Thus a maximizer has a positive interior row since each boundary row has \(L\le1\). At any boundary row keep just one maximum entry and transfer all others to that interior row. Any positive transfer would strictly improve \(S\), so all nonzero boundary rows are singletons. Two singletons in the same column can be merged. Write \(r\) for the number of distinct such columns and \(h\) for the number of interior rows. In particular \(h+r\le3\).

At a maximizing point, transfer a small amount in either direction within a column between two interior rows. All interior gradients are therefore the same vector \(p\). In a singleton column \(p_i=1\), by the same variation against the singleton. For each interior row, suppress its index and put
\[
 D=\sum_i\frac1{1-u_i},\qquad
 p_i=\frac1{D u_i(1-u_i)},\qquad
 \sum_i p_i u_i=1,\qquad
 S=\sum_i p_i=1+\frac{\sum_i1/u_i}{D}.
\]
The derivative formula follows by differentiating the product equation. The equality \(\sum p_i=S\) follows by dotting each row with \(p\), including singleton rows, then summing columns. These are necessary conditions, without a sufficiency assumption.

**No singleton columns.** Take an index maximizing \(p_i\). In each interior row this is an index of maximum absolute log odds, equivalently one of largest \(\max(z_i,1/z_i)\) for \(z_i=u_i/(1-u_i)\). If this coordinate is on the high side, write \(R=z_i\ge1\). All five odds lie in \([1/R,R]\) with product one. Then \(\sum 1/z_i\le2R+1+2/R\). To see it, move any two interior reciprocals apart at fixed product until one is at a box endpoint, increasing their sum. With at most one interior variable left the maximizing list has two of each endpoint and one 1, or \(R=1\). Consequently
\[
 \sum 1/u_i\le5+2R+1+2/R < 2(5+R)\le2D,
\]
contradicting \(S>3\). Hence the same selected index is a minimum of every row. Its column sum is one, and every other column sum is also one. All rows would be constant, forcing \(S=2\).

**One singleton column and two interior rows.** In its column 0, \(p_0=1\) gives \(1/u_0=\sum_{i\ne0}1/(1-u_i)>4\) in each interior row. Hence the other four odds have product greater than one. Their column sums are one and the two interior weights total \(S-L_{\rm single}>2\). In at least one interior row the four failures sum to less than two. Fix that row. Divide the four odds by their geometric mean, making their product one and decreasing their failure sum further. For the new probabilities let \(P_j\) be the sum of products for exactly \(j\) failures, as in \(E_j\) above. Then \(P_0=P_4\), and the mean below two gives \(P_1>P_3\) by subtracting twice the total mass. Thus the new odds sum exceeds the reciprocal odds sum, by dividing by \(P_0=P_4\). Restoring the old odds increases the difference. This proves
\[
 \sum_{i\ne0}1/u_i <\sum_{i\ne0}1/(1-u_i)=1/u_0,
\]
again implying \(S<3\).

**One interior row.** There must be two singleton columns because \(L_{\rm interior}\le2\) and \(S>3\). Write \(L_{\rm interior}=1+t,\ 0<t\le1\). Its unscaled entries \(x_i\) in the three free columns are 1, and in the singleton columns write them \(b_1,b_2\). Then \(b_1+b_2<t\) and
\[
 \frac{b_1b_2}{(1+t-b_1)(1+t-b_2)}=t^3 .
\]
At fixed sum the fraction increases with the product \(b_1b_2\). Thus the average is at least \((1+t)t^{3/2}/(1+t^{3/2})\). Setting \(t=s^2\) yields \(S\le3+G(s)\), attained in the relaxed domain by equality. The derivative numerator is \(2s(1-3s-3s^3-s^6)\), giving the root stated above. The two singleton rows exclude exact attainment by genuine heads. This completes the table. The construction for other intermediate ranks at \(k>5\) is a lower bound only, except where an upper bound was proved here.

## 3. RP-AllN by tight-set contraction

### Why an arbitrary orientation split fails

A deterministic choice has an undirected forest exactly when it has no directed cycle of length at least three. A simple undirected cycle would require every vertex on it to spend its one outgoing choice on that cycle, forcing consistent orientation. Conversely every long directed cycle projects to an undirected cycle.

The exact forest decomposition of \(x=\max(P,P^\top)\) need not lift. Put \(1/2\) on each off-diagonal entry of a three-vertex triangle and zero on the diagonal. This lies in \(T_3\). Preserving both \(x\) and all marginals would make every selected edge reciprocal almost surely, forcing a perfect matching of three vertices. Even choosing the forest decomposition freely cannot repair this. The same obstruction occurs on the symmetric half-weight pentagon. A decomposition in \(F_N\) may increase the probability of using an edge above the maximum of its two marginal probabilities. This slack is essential.

### Lemma A. Labeled spanning instances

Work on a nonempty finite set \(V\) with **labeled** items. Each item has endpoint set \(E\) and occupied set \(\varnothing\ne A\subseteq E\), with \(|E|=1\) or 2. The types are a loop token, a single arrow occupying its tail, and a pair occupying both endpoints. Parallel items are allowed, including parallel arrows of opposite direction. Give items masses \(q_e\ge0\) satisfying
\[
 \sum_{e:i\in A_e}q_e=1,\qquad
 X(U)=\sum_{e:|E_e|=2,\ E_e\subseteq U}q_e\le |U|-1
 \quad(\varnothing\ne U\subseteq V),\qquad X(V)=|V|-1 .
\]
Then \(q\) is a convex combination of integral feasible labeled instances. At each integral outcome there is a spanning tree of two-endpoint items and exactly one root item (a loop or a pair).

**Proof.** Call \(E=A\) a root item. Summing occupancies and subtracting \(X(V)\) gives total root mass one. The same subtraction on a tight subset gives total mass one of the following labels, its **ports**.

* Internal roots, including loops.
* Crossing items occupying an endpoint in the subset, including crossing pairs.

Ignore zero masses. Induct on vertex count. For a proper tight \(U\) with \(|U|\ge2\), form two smaller instances.

* Inside \(U\), keep internal items and turn each crossing port into a loop token at its occupied endpoint in \(U\). Discard other crossing items and all outside items.
* Outside, replace \(U\) by one vertex \(z\). Project both \(E,A\) on crossing items, keep outside items, discard internal singles, and replace each internal root by a loop token at \(z\). Retain distinct labels throughout.

Inside constraints are inherited. The new occupancy at \(z\) is the port mass one. For an outside test set containing \(z\), expand \(z\) to all of \(U\) and subtract \(X(U)=|U|-1\). This proves its inequality and full tightness. Other sets are unchanged. Each smaller integral outcome selects exactly one shared port, the inside root and the outside occupier of \(z\), respectively. Their port distributions agree label by label. For each port of mass \(p>0\), join inside and outside terms of weights \(a,b\) using weight \(ab/p\). Restore each label once. This preserves every marginal and every occupancy. The outside tree expands at \(z\) by the inside tree. Equivalently for a test set meeting \(U\), bound the internal edges by \(|W\cap U|-1\) and its other edges by \(|W\setminus U|\) using the contracted test set. This also handles crossing pairs and parallel labels.

If there is no proper nonsingleton tight set, drop the slack inequalities momentarily. Choose one positive root, then for every unoccupied vertex choose a positive single arrow with that tail. Such arrows exist because the mass of other roots occupying that vertex is strictly below one. This 0–1 vector \(y\) respects the occupancies, support and full edge count. It may violate a slack subset inequality. If \(q\ne y\), move on the line \(q+\lambda(y-q)\) in both directions up to the first constraints. A small interval around zero is feasible, and boundedness follows from occupancies. Each endpoint loses a positive item or gains a tight proper subset. Interpolate back to \(q\). This recursion terminates by vertex count and then number of positive items in the no-proper-tight case, since any new proper tight set allows immediate contraction. At \(q=y\) feasibility already holds. The argument includes a singleton set. An integral feasible graph with \(|V|-1\) edges and no cycle is a tree. This proves Lemma A.

### Lemma B. Projected constraints and slack between blocks

For \(P\in T_N\), use all tight nonempty sets of its **fixed** vector \(x\). Intersecting tight sets have tight union and intersection. Indeed
\[
 x(E(U\cup W))+x(E(U\cap W))-x(E(U))-x(E(W))
 =x(U\setminus W,W\setminus U)\ge0 ,
\]
and the two right-hand side budgets add to the same value for nonempty intersection. The maximal tight sets partition \(V\), including singleton blocks when needed.

In each block use a paired item of mass \(\min(P_{ij},P_{ji})\) internally, plus the excess as a single in the larger direction. Thus internal edge mass is exactly \(x_{ij}\). Turn every diagonal and every outgoing choice leaving the block into a separate loop token labeled by its original destination. All occupancies are one and the block is spanning tight. Apply Lemma A independently to every block, restore exit destinations, and take the finite product of these distributions. This gives deterministic row choices averaging to \(P\). No long cycle can occur inside a block. Cross-block cycles could still occur.

Every active tournament inequality of \(P\) is on a tight set, hence within a single block. Each product term satisfies that inequality by the internal forest bound. Its average is tight, so every positive term is tight. Zero entries are also preserved. Thus any positive deterministic term \(Y\) respects **every active linear constraint** at \(P\). If \(P\) is fractional then \(Y\ne P\), and a small step in either direction along \(Y-P\) stays in \(T_N\). This excludes fractional vertices. Constructively, go to both endpoints of that feasible line and recurse on fewer slack constraints. Endpoints exist by row bounds, all prior equalities persist, and at least one new inequality is tight on each side. When \(P\) is deterministic its membership in \(T_N\) forbids all long cycles. This proves \(T_N=F_N\) in all sizes, without any integrality assumption about a lift or any reliance on a solver.

### Reversible hull and strictness

For an oriented subgraph on \(U\), use \(o_i,b_i\) for outgoing and incoming selected affinity, \(W=\sum_i b_i\). Then \(o_i+b_i\le d_i,W\) by symmetry and no opposite pair. For \(W>0\) the following cleared identity proves Round 1's bound, even at \(o_i+b_i=0\).
\[
 d_i W-Wo_i-d_i b_i=(d_i-o_i-b_i)(W-b_i)+b_i(W-o_i-b_i)\ge0 .
\]
Divide by \(d_iW\) and sum. When \(W=0\) the score is zero. With strictly positive \(S\) a positive selected edge has a tail with strict first factor and \(W>b_i\), giving strictness for any nonempty orientation, including size two. Empty scores are strict for \(|U|\ge2\).

For merely nonnegative \(S\), equality when \(|U|\ge3\) forces every vertex to be incident to a positive chosen edge (otherwise its row inequality is strict). Every head of a positive edge must be incident to all positive chosen edges by the second term. Two distinct such heads would force all those edges onto a single unordered pair. Thus there is just one head, and the chosen positive edges form a spanning in-star with all leaves assigning mass one to its center. Conversely that condition suffices. A simple directed cycle or a strong tournament on at least three vertices cannot contain such an in-star. Their bounds are therefore **strict even for nonnegative heads** and for every finite convex blend. An unrestricted oriented graph can attain equality, e.g. an inward star supported by symmetric unit star affinities. This proves RP-1's upper inclusion and strengthens RP-5.

For the lower inclusion fix a deterministic forest choice \(f\). Let \(h(i)\) be distance to its loop or pair, at most \(N-1\). Give each undirected chosen edge or loop weight \(K^{N+1-h(i)}\), all other entries one, \(K\ge2\). The only duplicate assignments are root pairs with equal height. Every rival in row \(i\) has weight at most its chosen weight divided by \(K\). The entrywise error is at most \((N-1)/K\). Approximate a finite convex combination termwise. Both closures thus equal \(F_N=T_N\), since \(T_N\) is a finite intersection of closed halfspaces. Only deterministic generators were approximated by individual heads.

## 4. Adversarial audit and finite computations

### N=2 through N=5

At \(N=2\) all four deterministic maps are legal, so the closed hull is the whole row square. A one-way off-diagonal support belongs only to the closure. A reciprocal deterministic swap is reversible. There is no directed two-cycle cap of one. At \(N=3\) a transitive tournament has a sink and therefore contributes at most two by row bounds. The remaining two tournaments are precisely the two directed triangles. The Round 1 signing proof is valid after eliminating diagonal entries, since the two blocks are rows and the two arc-disjoint cycles. Appending individual nonnegativity bounds preserves total unimodularity.

At larger sizes, any tournament that is not strongly connected has a proper nonempty sink component \(W\). Its internal score is at most \(|W|-1\), and tails outside it contribute at most \(|U|-|W|\). Thus nonnegativity and the strong tournaments suffice recursively. The affine space has dimension \(N(N-1)\) by the identity and single-row switches from the identity. Each legal deterministic point is extreme already in the row product. Hence Section 3 makes the following counts exhaustive.

| \(N\) | dimension | vertices | nonnegativity facets including diagonal | strong tournament facets by size |
|---|---:|---:|---:|---|
| 2 | 2 | 4 | 4 | none |
| 3 | 6 | 25 | 9 | 2 |
| 4 | 12 | 218 | 16 | 8, 24 |
| 5 | 20 | 2451 | 25 | 20, 120, 544 |

The independent verifier first enumerates maps via \(f^{N+2}=f^N\), then compares with the subset test on every map. It checks each facet's affine rank by exact integer elimination up to permutation, with incidence counts for every labeled inequality. At four vertices the six directed four-cycle faces each contain eight vertices of affine dimension seven. For each of 16 map orbits, two vertices are neighbors exactly when the intersection of all common tight facets contains only them. The verifier checks rank 11 on each such pair, recovering the degree sum 296. This count uses Section 3 for completeness and does not use the old cone generator. Round 1's cone algorithm also has the correct signs, pointed starting basis and common-zero-face adjacency test. The 296 count is a sum over representatives, not the total number of edges.

Round 1's separating matrix is
\[
 \tfrac14\begin{pmatrix}0&3&1&0\\0&0&2&2\\0&0&0&4\\3&1&0&0\end{pmatrix}.
\]
The verifier enumerates all cycles up to rotation, including the 14 at size four. Maxima there are 2 and 3. The arcs \(01,02,12,13,23,30\) score \(15/4\). There is one isomorphism type of strong four-tournament, 24 labelings. Several orientations can violate the cap on this matrix (flipping \(13\) still gives \(14/4\)). Diagonal identity padding creates no new violation of a cycle constraint, since a cycle through a new vertex loses its outgoing step. The new code checks every length through \(N=7\).

### Targeted hunt and lift audit

On five vertices write a circulant by its probabilities on differences \(1,2,3,4\), placing any residual on the diagonal. The vectors \((2,2,1,0)/5\) and \((3,1,1,0)/5\) are feasible and tight on the full set. The suggested \((2,2,1,1)/5\) is already over budget in each row. The stochastic \((3,2,0,0)/5\) spends five on a tournament. The half-weight undirected pentagon passes every test. The constructive replay also runs on the tied six-vertex instance, nested blocks, the triangle, and a slack instance allowing an initially cyclic deterministic choice. Its seven output term counts are \(4,2,5,5,3,2,2\). It checks all marginal entries on recombination.

In addition to the proof, `extreme` starts at the diagonal point in 20 off-diagonal coordinates and pivots in exact slack coordinates with Bland order. For each of six strong full-tournament types it optimizes 20 objectives with leading coefficient 32 on the tournament and smaller terms favoring an ordered pair, its reverse, and a chord orbit. On deterministic points the leading term dominates the secondary score range. Sixteen further objectives combine the two undirected pentagon orbits. All 136 solutions are feasible with full active rank, all attain the best enumerated deterministic objective, and all are deterministic (2,246 pivots and 40 distinct returned points). This is corroboration. No sampling inference enters the proof.

The lifted relaxation with \(x\ge P_{ij},P_{ji}\) has a fractional vertex **already at three vertices with exact maxima**. Use the half-weight triangle above. On its active face the diagonal stays zero, both orientations equal \(x_e\) on every edge, and the three row equations force all three \(x_e=1/2\). Identity padding and zero new \(x_e\)'s preserve extremality. This corrects the suggestion that artificial inflation is necessary. Lemma A only uses a spanning-tight instance, and Lemma B allows slack across maximal blocks. No claim about submodularity of an unspecified dual function is needed.

### Corrections to Round 1's interpretation

* \(d_i=0\) makes normalization undefined. Symmetry would also annihilate the whole column in \(S\). One cannot fill such a row arbitrarily in a proof for \(R_N\). Zero mixture weights impose no support restrictions on the unused heads.
* The earlier lower-inclusion heading \(F_N\subseteq\overline{R_N^{>0}}\) is false. For example \(M_3(3/5)\in T_3=F_3\) violates the continuous cycle product equality. The proof for generators gives the claimed **convexified** closure. The norm estimate is for the maximum entrywise error, not the induced maximum row-sum norm.
* The strictness argument about every vertex missing an edge of \(W\) applies to complete tournaments on at least three vertices with positive affinities. It fails for a star center. The cleared row identity in Section 3 treats sparse subgraphs. In fact \(\operatorname{conv}(R_N^{>0})=\operatorname{relint}T_N\). One inclusion follows from strictly positive entries and strict inequalities. For the converse, place a small full-dimensional simplex around an interior point in the row affine space, approximate its vertices from the dense convex set, and use continuity of the strictly positive barycentric coordinates.
* The old cubic factorization and discriminant are correct as polynomial identities. They describe a line through a limiting corner. The root \(R=-1\) is always present, and at \(a=1\) the quadratic degenerates. Use the discriminant only for the remaining quadratic on the relevant open interval, with feasibility checked separately. The old Pell construction also uses the corner. Its weight is \(1603/4476\), correcting a code comment. The value \(204/373\) gives residual \(-1/373^2\), and \(205/374\) gives \(959/374^2\). A genuine pair from `near(3,1,408/985,10^8)` with rational input beats \(204/373\). Varying \(K\) continuously down toward one gives limit \(1/2\), so the Pell value itself is attainable by continuity. The zero-diagonal \(K\)-families are positive on the cycle edges only. No strictly entrywise-positive mixture equals these targets.
* The transfer to attention assumes one convex scalar weight per head shared by all rows. It does not cover arbitrary output projections or row-dependent mixing. The exact shift has score one per token for a directed cycle, and is outside \(T_N\) for \(N\ge3\). Finite unmasked softmax logits cannot produce its zero entries. The verifier tests the shift matrix, not an architecture implementing exact sparsity.
* [PR 21](https://github.com/Foundation-0/quotient-lp-bounds/pull/21) concerns loss of balance under mixing. [PR 25](https://github.com/Foundation-0/quotient-lp-bounds/pull/25) bounds a forward-minus-reverse **margin** on some step by \(1/2\) for two terms. Applied here it gives \(2a-1\le1/2\). The one-head conclusion follows directly from the product.
* The Round 1 transcript's 122 is a suite accounting total, not a count of calls to `require`. Its old samples do not prove the universal claims. The quoted LP sizes sum to 4,975 primal trials, with 1,050 separate dual trials. The three artifacts do not supply the LP logs, restart traces or a complete definition and replay of the dual experiments. Those historical counts and priority claims remain unverified. A one-dimensional irrational endpoint by itself does not establish the geometry of a higher-dimensional boundary.

### Literature scope

For a fixed strictly positive stationary vector, \(P\mapsto\operatorname{diag}(\pi)P\) is the elementary reduction to symmetric transportation with prescribed row totals. [Katz](https://www.sciencedirect.com/science/article/pii/S0021980070800345) and [Cruse](https://www.sciencedirect.com/science/article/pii/0012365X75900126) address the symmetric doubly stochastic case. See also [symmetric transportation with general row sums](https://www.sciencedirect.com/science/article/pii/002437959190165S). The closest combinatorial context includes Giles's matching forests and [Schrijver's treatment of the constraints](https://ir.cwi.nl/pub/2104/). Reversing the singles gives the head convention for matching forests. The general labeled polytope requires subpartition inequalities. Section 3 proves the special spanning statement and the projected row-choice result directly. No bibliographic priority or novelty grade is asserted.

## 5. Zero-Mathlib Lean 4 blueprint

### Tested core

The following complete snippet ran with `lean --stdin` under both Lean 4.36.0 and 4.37.1. The four axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. See `receipts/lean4371.out`. These are the identities, not a claim of a full Lean port.

```lean
import Init
theorem coefficient_square (a w : Rat) :
    4*a*(a*(a-w)^2-(1-a-w)*(1-a)^2) =
      (2*a*(a-w)-(1-a)^2)^2 + (1-a)^2*(7*a^2-2*a-1) := by
  grind
theorem amgm_three (x y z : Rat) :
    4*((x+y+z)^3 - 27*x*y*z) =
    (x+y-2*z)^2*(4*x+4*y+z) + 27*z*(x-y)^2 := by
  grind
#print axioms coefficient_square
#print axioms amgm_three
theorem edge_collection (a w d x y z : Rat) :
    ((a-w)*x+a*z)*((a-w)*y+a*x)*((a-w)*z+a*y)
    -(d*x+(d-w)*z)*(d*y+(d-w)*x)*(d*z+(d-w)*y) =
    ((2*a-w)^3-(2*d-w)^3)*(x*y*z)
    +(a*(a-w)^2-(d-w)*d^2)*(x^2*z+y^2*x+z^2*y-3*(x*y*z))
    +(a^2*(a-w)-(d-w)^2*d)*(x^2*y+y^2*z+z^2*x-3*(x*y*z)) := by
  grind
theorem slack_identity (o b d W : Rat) :
    d*W-W*o-d*b = (d-o-b)*(W-b)+b*(W-o-b) := by
  grind
#print axioms edge_collection
#print axioms slack_identity
```

### Suggested dependency order for `RevPolytope/`

1. **`Finite.lean`**. Use `Fin n → Fin n → Rat`, list folds on `List.finRange`, predicates on subsets via bit masks or decidable membership lists with `Nodup`. Keep nonempty test sets, counting singleton tightness. Define `Blend` as a finite list of nonnegative rational weights summing to one with pointwise reconstruction. Define an approximation predicate quantified over positive rational tolerances. Prove linearity of fold, support inheritance at positive weights, product distributions and preservation of a tight average.
2. **`OrientedBarrier.lean` and `AttentionWall.lean`**. Use hypotheses \(d_iP_{ij}=S_{ij}\) and \(0<d_i\). Prove the cleared slack lemma above, sum incoming and outgoing by swapping finite folds, and split `W = 0` before any division. Prove `tight_implies_instar`, then strictness using the absence of a sink in a strong tournament or the indegree-one property of a cycle. Lift by `Blend`. Prove `maxTest_iff_oriented` with a deterministic tie choice.
3. **`RankTwo.lean`**. First target `rankTwo3_poly_lt` with conclusion `7*a^2 - 2*a - 1 < 0`. Reduce the zero-weight cases to `prod_eq`. Prove `lighter_le_failure` via the two strict product inequalities. Instantiate `edge_collection` with `d = 1-a`. Prove a three-factor AM–GM lemma by `amgm_three` and strict cube monotonicity on nonnegative rationals. Use it twice and dispatch \(E=0\) by splitting which edge vanishes. Prove the two coefficient signs using `coefficient_square`. No order structure on a quadratic extension is necessary. For the endpoint use pairs of rationals with multiplication \((a,b)(c,d)=(ac+2bd,ad+bc)\) and define the positive cut by the rational polynomial sign.
4. **`CycleWitness.lean`**. Formalize `odds_realize` by telescoping successive products, then the \(K,s\) construction as two scalar column equations. For explicit rational approximation take \(s\) in nested bisection intervals for \(s^2+2s=1\). Bound \(1-M,\epsilon\le1/K\), and \(M-\epsilon\ge1/2\) for \(K\ge4\). With \(c_0=1-b\), \(0\le c-c_0\le4/K\). The failure ratio differs from \(1/(1+t+rc_0)\) by at most \(6r/K\) using denominators at least one. For \(k=4\) use the factored cubic bound and `s = 1/2` for rank two. Replace subset AM–GM for four variables by pairing complementary two-subsets and two rounds of binary AM–GM for the four singleton or triple products. For rank three use the elementary selected-column proof. Keep the compact real maximization in the five-cycle three-head argument separate until the analytic lemmas have been formalized.
5. **`SpanningLabels.lean`**. Model an item by a permanent ID and two membership predicates \(A,E\). Define `spanOK` and `rootMass`. Prove `portMass_eq_one`, `restrictOK`, `contractOK` and `glue_same_port`. Use the least member of \(U\) as representative to avoid quotient types. Induct lexicographically on vertex count, an indicator equal to zero if a proper tight set exists and one otherwise, then support size. In the slack branch each inequality has form \(b+\lambda c\ge0\). Fold maximum of \(-b/c\) for \(c>0\) and minimum for \(c<0\). The nonconstant direction has both signs from the occupancy equations. The two endpoint weights are \(h/(h-l)\) and \(-l/(h-l)\) for \(l<0<h\).
6. **`ProjectedForest.lean`**. Prove the tight-union difference by unordered-pair counting. Find maximal blocks by finite search. Preserve every tight orientation by averaging inside each block. Reuse the line lemma, now with measure the count of strictly slack nonnegativity and tournament inequalities. Conclude `T_iff_blend_forest`. This replaces a formal Balinski or double-description completeness proof. The Python `span` and `decompose` routines are executable models. In `decompose` the equivalent parameterization \(P'=(P-tY)/(1-t)\) uses different interpolation coefficients.
7. **`HeightWitness.lean` and `SmallN.lean`**. Bound heights by iteration until \(f^2(v)=v\), or take a height certificate and separately prove existence. Use the integer powers in Section 3. Compose `Blend` with approximants to prove the rational tolerance theorem. To pass inequalities to limits, refute a positive violation by taking tolerance smaller than the violation divided by the number of terms. For separation use integer numerators and `by decide` on 14 lists. For the four-cycle dimension seven, show tightness kills the four directed chords by tournament completions, leaving eight off-diagonal variables with one equality. Exhibit eight tight points with seven independent differences. The counts in Section 4 can remain independent Python certificates unless their enumeration and elimination soundness are also proved in Lean.
8. **`Audit.lean`**. Print axioms on every exported theorem, reject `sorryAx`, declared extra axioms and unchecked native evaluation. Build in the intended project under its pinned toolchain and replay `leanchecker --fresh RevPolytope` with the project lock. No such full-project build is claimed here. A theorem over `Rat` is a rational theorem. Use a separate ordered-field abstraction or an explicit transfer argument for real statements. The proofs in Sections 1–4 are mathematical proofs over the reals.

## 6. R4 receipts

Both scripts ran with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` in modes `-I -B`, `-I -O -B` and `-I -B -W error`. All six returned zero with empty stderr, identical stdout per script. The new verifier imports no Round 1 code. The Python checks certify finite cases, polynomial identities, exact rational intervals and examples. They do not mechanically quantify over all matrices or replace the proofs above.

| File or stream | SHA-256 |
|---|---|
| Round 1 source | `d70728dc04077680a8af3812d8fccf4d0236a80e53f26476fbdfbb3d827e3ed0` |
| `receipts/r1_{IB,IOB,IBW}.out`, 122 total, 5/5 controls | `1a2e2af24579707a15069357905438468d1ec1d1edc8e12a85bdc626070c8375` |
| `verify_strike12_round2_exact_q.py` | `47a7be71dfc6e6047d4fb3e2d5e2008e5dd47c7d0fecfbd051d9a38b1bf39916` |
| `receipts/r2_{IB,IOB,IBW}.out`, 28,583 checks, 9/9 controls | `7a29e6d027600ee85e74349933918ef4dbc0ca6ff4804b20d3d269077a53e52f` |

