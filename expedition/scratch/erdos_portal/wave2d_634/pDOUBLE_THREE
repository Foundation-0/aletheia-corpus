# No double-angle tiling at scale three

Let $u<v<2u$ be coprime positive integers. Write $a=u^2$, $b=v^2-u^2$, $c=uv$, $d=v-u$ and $L=u+v$. Let $\Omega_m$ be the isosceles triangle with legs $mub$ and base $mvb$, where $m$ is a positive integer. Allow arbitrary orientations, reflections and T-junctions.

**Theorem.** The triangle $\Omega_3$ admits no tiling by triangles with sides $a,b,c$.

Thus the double-angle row requires $m\ge4$, strengthening the [earlier lower bound](EXTERNAL.md#a-single-threshold-for-two-different-tile-families) when $v/(v-u)\le3$. The argument below is independent of that bound. It adapts the [component method](../beta2/FIBERS.md), with a separate factor for each component even on the exterior. The key count comes from the total winding forced by the three sides and the area needed to change the winding along a branch.

## 1. Directions and components

Set $w=\exp(i\alpha)$ with $2\cos\alpha=v/u$. The tile angles opposite $a,b,c$ are $\alpha,\beta=\pi-3\alpha,\gamma=2\alpha$. The target base angles are $\alpha$, its apex angle is $\alpha+\beta$. The number $\alpha/\pi$ is irrational because $w+w^{-1}=v/u$ is rational and nonintegral. Orient the base from $0$ to $mvb$, with the apex at $mubw$. Every directed tile edge has direction $\pm w^h$ with unique exponent $h$ since the angles are integer combinations of $\alpha,\pi$ and positive-length contacts connect the tiling. The counterclockwise lists of edge vectors have the forms
$$
A:\ \sigma(bw^{j+2},-aw^j,-cw^{j+3}),\qquad
B:\ \sigma(bw^{j+1},-cw^j,-aw^{j+3}),\qquad \sigma=\pm1 .
$$
Indeed $bw^2=a+cw^3$ and $bw=c+aw^3$. Call $j$ the lower exponent and $j\bmod3$ the class. A tile has double area $cb$ in coordinates in the basis $(1,w)$, as is seen by taking the determinant of its $c,b$ sides. The target has double area $m^2cb^2$ and hence $m^2b$ tiles.

On each maximal internal straight seam cut the two whole-edge banks at all common endpoints. This gives blocks with two complete partitions into whole edges. At a breakpoint on just one bank the other continues straight, so the first bank also continues. Treat each entire target side as an exterior block, with its actual bank and a fictitious opposite bank consisting of $mu$ or $mv$ edges $b$. No internal cuts on an exterior block are needed. On each block join all tiles having $a,c$ edges there. Use the components $F$ of these joins, including isolated tiles. Each component has just one class. The $a,c$ owners on a given block, if any, determine its component.

Every exterior side has a $c$ edge. At each corner a $\gamma$ angle is impossible by irrationality and the listed corner angles. At any junction on a side, at most one $\gamma$ fits in the straight sector by the coefficient of $\alpha$ in $\pi=3\alpha+\beta$. Thus a side consisting of $a,b$ edges alone would have one $\gamma$ endpoint for each edge and too few junctions for them. The three exterior sides have exponents $0,1,-1$, so their owners belong to **three distinct components**.

For each $F$ sum the counterclockwise boundaries of its tiles. Replace the $a,c$ edges on each block owned by $F$ by the negatives of all oriented $b$ edges on that block, including the fictitious edges on an exterior block. This preserves the endpoint measure and the signed area integral because the entire two banks cancel after subdivision. The remaining closed integral chain consists of whole $b$ edges. Decompose it into closed walks, reversing negative terms. In the basis $(1,w)$ the coordinates of every $w^j$ belong to $\mathbb Z[1/u]$ by the recurrence $w+w^{-1}=v/u$. Translate each walk to start at zero, so its vertices have coordinates in $b\mathbb Z[1/u]$. The determinant formula for double area gives $cb|F|\in b^2\mathbb Z[1/u]$. Since $b$ is coprime to $c,u$,
$$
b\mid |F|.
$$

## 2. A tree with three exterior branches

Give each $F$ its own cyclic factor of order $L$, with generator $z_F$, and take their free product. Assign increments by right multiplication along edges directed as $\epsilon w^h$,
$$
a\mapsto z_F^{-\epsilon},\qquad c\mapsto z_F^{\epsilon},\qquad b\mapsto1 .
$$
Each tile closes. Both banks of a block read in the same direction have equal total increment. Indeed $aX+bY+cZ=0$ for differences of counts implies $X-Z\equiv0\pmod L$ since $a\equiv u^2$, $c\equiv-u^2$ and $b\equiv0$ modulo $L$. This applies also to exterior blocks. All nonidentity increments on the block lie in one factor.

At each internal breakpoint use the cumulative product on its own bank, measured from the common start, and prescribe successive quotients on the subdivided edges. The products telescope on every whole side and all faces close. Integration on the disk gives consistent labels of physical vertices, with all target corners labelled by the identity $1$. The fictitious exterior banks serve only to compare whole lengths and total increments. Their subdivisions are not prescribed labels on the physical boundary.

Each tile lies, in labels, in one left coset of its factor. All tiles of the same component have the same coset, since the endpoints of whole edges on a joining block lie in a common coset. Consider the incidence tree of labels and cosets with membership edges. It is a tree by the free product normal form. Its occupied cosets with the true vertex labels form a connected subtree, since the two banks of each block lead to a common endpoint by whole edges and the tiling is connected. Each occupied coset corresponds to exactly one component by the separate factors. Root the tree at the **label** $1$. Each exterior owner coset is adjacent to $1$, giving at least three branches there.

For a component $F$ index its coset by $t\in\mathbb Z/L\mathbb Z$ from its attachment toward $1$, so the attachment is $t=0$. For $t\ne0$ let $D(F,t)$ be the union of all descendant components reached through that label. It may be empty.

## 3. Currents and the polynomial forced by the target

For each $F,j$ let $P_t,Q_t$ count tiles of lower exponent $j$ whose two $b$ endpoints have label $t$ and whose lower side in the counterclockwise list goes to the $\beta$ label $t+1,t-1$ respectively. Write $A_{j,t},B_{j,t}$ for the signed sums of $\sigma$ in each hand at that label. Thus $P_t-Q_t=A_{j,t}-B_{j,t}$. Suppress $F$ in this notation. Let $A_j,B_j$ denote sums over $t$.

The endpoint measure of the lower arcs at each $j$ is zero. At exponent $j$ the $a,c$ edges from $F$ have zero total endpoint measure on labels, by telescoping over whole banks and using that $b$ edges have equal labels at both ends. This works on exterior blocks because the target corners agree in labels. The upper arcs from lower exponent $j-3$ have the reversed endpoint measure, so the measures of lower arcs at $j,j-3$ agree. Finite support in $j$ gives the assertion. Consequently
$$
P_t-Q_{t+1}=J_{F,j},\qquad A_j-B_j=LJ_{F,j}
$$
for an integer independent of $t$ in the first equation.

For a component write $Z_F(x)$ for the Laurent polynomial of the closed $b$ chain of Section 1, recording a term $\epsilon x^h$ for each edge directed as $\epsilon w^h$, with its multiplicity. Put $p(x)=ux^2-vx+u$. For each $j$ use the rational numbers
$$
s_j=\frac{u A_j+v B_j}{b},\qquad s_j+J_{F,j}=\frac{v A_j+u B_j}{b}.
$$
The $b$ edges of the tiles contribute $x^j(A_j x^2+B_j x)$. The replacement edges contribute the length-weighted sums of the $a,c$ edges divided by $b$ at each exponent. Thus
$$
\begin{aligned}
Z_F(x)&=\sum_j x^j\left(A_jx^2+B_jx-u s_j-u(s_j+J_{F,j})x^3\right)\\
&=-p(x)\sum_j x^j\left(s_j+(s_j+J_{F,j})x\right).
\end{aligned}
$$
Write $Q_F=-Z_F/p$. This polynomial has integer coefficients by primitivity of $p$ and Gauss's lemma after clearing negative powers of $x$. Since all $j$ here are in a single class modulo three, the terms at $j,j+1$ are disjoint. In particular $s_j$ is integral.

Summing the chains gives exactly the target boundary in units of $b$ as an identity of direction counts. Internal contacts cancel, and exterior blocks give their fictitious outward traversal in the target orientation. Hence
$$
\sum_F Z_F(x)=mv-mu(x+x^{-1})=-m x^{-1}p(x).
$$
Evaluate $\sum_F Q_F(x)=m x^{-1}$ at $x=-1$ to obtain
$$
\boxed{\sum_{F,j}(-1)^jJ_{F,j}=m.}
$$

## 4. How much area a branch consumes

Call a label $t\ne0$ of $F$ **active** if the polynomial
$$
Z_{D(F,t)}=\sum_{G\subset D(F,t)}Z_G
$$
is nonzero. Let $p_F$ count its active labels. Write $W_F=\sum_j |J_{F,j}|$.

For $j$ of the class of $F$ and $t\ne0$ we have
$$
[x^{j+2}]Z_{D(F,t)}=-A_{j,t},\qquad [x^{j+1}]Z_{D(F,t)}=-B_{j,t}. \tag{1}
$$
Indeed all descendant chains cancel internally. At a block with $a,c$ owners, the label of any $b$ edge is in the owner's coset. At a block with only $b$ edges these pair one for one, and their common label belongs to both cosets. Distinct components on opposite sides of the cut can share a label only if the outside component is $F$ and the label is $t$, by the tree property. Thus the remaining terms are negatives of the $b$ edges of $F$ at $t$, and $b$ edges of descendants on blocks owned by $F$. In the first set, pairs from $F$ on an ownerless block cancel. No exterior block is owned by a descendant, since all such owners are adjacent to the root. A $b$ side of $F$ at $t\ne0$ cannot be on the exterior, since it would share $t$ with an exterior owner of different class. The second set has exponents of the class of $F$, which proves (1).

The following bound is independent of where the labels are situated:
$$
|F|\ge\frac{L^2}{p_F+1}\,W_F . \tag{2}
$$
To prove it, fix $j$ and abbreviate $J=J_{F,j}$. Cut the cyclic sequence at $0$ and every active label. On an interval of $\ell$ steps, indexed $t,t+1,\ldots,t+\ell$, all internal labels have $P=Q$ by (1). The edge counts satisfy $P_s-Q_{s+1}=J$. If $J\ge0$, reading backwards gives $P_{t+i}\ge(\ell-i)J$ for $0\le i<\ell$. Consequently $\sum_{i=0}^{\ell-1}(P_{t+i}+Q_{t+i+1})\ge\ell^2 J$. Reverse the interval and swap $P,Q$ for $J<0$. Summing over intervals and then $j$ proves (2) by Cauchy–Schwarz.

## 5. Parity of every component

A useful strengthening of the area law is
$$
\boxed{\frac{|F|}{b}\equiv W_F\pmod2.} \tag{3}
$$
This applies at every level of the tree. If $b$ is odd, so is $L$, and counting raw tiles modulo two gives
$$
|F|\equiv\sum_j(A_j-B_j)=L\sum_jJ_{F,j}\pmod2.
$$

For even $b$, both $u,v$ are odd. Take the closed walks of Section 1 translated and divided by $b$. Their vertices have coordinates in $\mathbb Z[1/u]$ and their total signed double area is $c|F|/b$. Reduce the coordinates modulo two. Each step is nonzero because multiplication by $w$ is invertible over this ring. The form $q(x,y)=x^2+xy+y^2$ on $\mathbb F_2^2$ is one at every nonzero vector and satisfies
$$
q(P+S)-q(P)-q(S)=\det(P,S).
$$
Summing over steps $P\to P+S$ of a closed walk gives its double area modulo two as the number of steps modulo two. The total step count is $Z_F(1)$ modulo two. Since $c$ and $p(1)$ are odd,
$$
|F|/b\equiv Z_F(1)\equiv Q_F(1)=\sum_j(2s_j+J_{F,j})\equiv W_F\pmod2,
$$
as claimed.

## 6. Nine units of area

Measure cost in units of $b$ tiles. If a component has positive winding $W_F$, its own cost exceeds $3W_F/(p_F+1)$ by (2), since $L^2/b=L/d>3$. A component with zero winding has positive even cost by (3).

Every subtree costs at least two. Indeed a leaf with positive winding costs more than three, and a nonleaf has a child. In fact, a subtree with any positive winding costs at least five. Choose a component of positive winding in it and write $p=p_F$. Its cost together with its $p$ disjoint active branches exceeds
$$
\frac{3}{p+1}+2p.
$$
For $p\ge2$ this suffices. For $p=0$ or $1$ and $W_F=1$, use also the odd parity of its own cost. For $W_F\ge2$, the bound $6/(p+1)+2p$ is already at least five in these cases and strictly exceeded.

At $m=1$ or $2$ the same bounds already contradict the existence of three branches. At $m=3$ the three or more root subtrees share a budget of nine units. Each has cost at most five and at most one has positive winding. No subtree of cost five can have two components of positive winding: the deeper one's subtree alone costs at least five, or the two subtrees are disjoint. And if a component had $W_F\ge2$, its cost together with its active branches would exceed $6/(p+1)+2p\ge5$ for all integer $p\ge0$. Thus the total winding is at most one, whereas the target identity requires at least three. $\square$
