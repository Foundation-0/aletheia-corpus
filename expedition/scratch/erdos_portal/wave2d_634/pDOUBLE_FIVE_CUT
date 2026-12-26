# The two scale-five rows have the same upper endpoint

**Theorem.** For coprime $u<v<2u$, write $d=v-u$, $L=u+v$, $R=L/d$, $a=u^2$, $b=dL$ and $c=uv$. If the isosceles triangle with legs $5ub$ and base $5vb$ admits a dissection into copies of $(a,b,c)$ then
$$
\boxed{R\le5,\qquad 3u\le2v.}
$$
The [theta test](DIVISOR.md) already requires this upper bound with $(u,v)=(e,f)$. This theorem concerns double-angle. It permits reflections and T-junctions and gives no sufficiency assertion.

By the [previous bound](DOUBLE_FIVE_BAND.md), we only need $5<R\le6$. Thus $2d<u\le5d/2$, $d\ge2$ and $u\ge5$. We extend the cost-two argument from the research note *A base trapezoid and an obstruction to concentrating the winding at scale five*. A short-word check in Section 3 is needed here because $b$ can be smaller than $a$.

## 1. Components and signs

Use the components, chains and parity of [DOUBLE_THREE](DOUBLE_THREE.md) with the full labels of [DOUBLE_MOMENT](DOUBLE_MOMENT.md). Use a separate cyclic factor of order $b$ for each component. The three whole outer sides have three different owners at the root. At exponent $i+3n$ the steps on $a,c$ edges in direction $\epsilon w^{i+3n}$ are $-\epsilon\mu^n u,-\epsilon\mu^n v$, where $\mu=-v/u\bmod b$ and $w=\exp(i\alpha)$, $2\cos\alpha=v/u$. The phase of a full label $z$ is $z/u\bmod L$. The attachment has coordinate zero. The arguments by integration over blocks and cancellation across cuts apply before projecting.

At each lower exponent $j$ of a component $F$, the lower arcs from the $b$ endpoints to the opposite corner have zero endpoint measure on full labels. Use the signed hand counts $A_j,B_j$ of DOUBLE_THREE and their restrictions $A_{j,z},B_{j,z}$. If $P_t,Q_t$ count forward and backward departures at phase $t$, then
$$
 P_t-Q_{t+1}=J_j,\quad P_t-Q_t=\sum_{z/u\equiv t\ (L)}(A_{j,z}-B_{j,z}),\quad
 A_j=d s_j+vJ_j,\quad B_j=d s_j-uJ_j.
$$
Here $s_j,J_j$ are integers. The polynomial of signed $b$ steps is $Z_F=-(uX^2-vX+u)Q_F$, with
$$
 Q_F=\sum_j X^j(s_j+(s_j+J_j)X),\quad
 I_F=-Q_F(-1)=\sum_j(-1)^jJ_j .
$$
Each component costs an integer $k=|F|/b\equiv I_F\bmod2$. Total cost is 25 and total signed winding is 5. For a nonattachment label $z$, the descendants $D_z$ through it can comprise several trees. Call the label active if their summed quotient is nonzero. By the cut formula (1) of DOUBLE_THREE,
$$
 A_{j,z}=-[X^{j+2}]Z_{D_z},\qquad B_{j,z}=-[X^{j+1}]Z_{D_z}.
$$
In particular inactivity implies both counts vanish. If $p$ labels are active, the gap estimate (2) there gives
$$
 k(p+1)\ge R\sum_j|J_j|\ge R|I_F|. \tag{1}
$$

**Odd cost is at least seven.** Sum the phase counts over the indices of the component and put $J=\sum_j J_j$. At each nonattachment label the sum of the signed differences is a multiple of $L$. Indeed, substituting the cut formula for $Q_{D_z}=\sum q_jX^j$ gives $L\sum_{j\equiv i\ (3)}(q_j-q_{j+1})$, where $i$ is the component class. The attachment has the same divisibility by summation. Hence $Q_{t+1}\equiv Q_t-J\bmod L$ in the aggregated recurrence. For odd cost, $J$ is odd. Reverse the phase and exchange the counts if necessary to make $J>0$. With $h=\gcd(J,L)$, every member of the coset $Q_0+h\mathbb Z$ modulo $L$ is visited $h$ times. Its least nonnegative representatives sum to at least $L(L-h)/2$ with multiplicity. Thus
$$
 |F|=LJ+2\sum_t Q_t\ge L(J+L-h)\ge L^2.
$$
This gives $k\ge R>5$ as claimed. Every component therefore costs at least two.

## 2. A terminal component of cost two has zero quotient

At any nonattachment label of a terminal component all true corners belong to it. Every $b$ edge there has an exact opposite mate. In fact an owner on its block would be in a different class but would share the label. Without an owner the two banks match, and the exponent of the $b$ edge determines the hand and index within the class.

By (1) all currents vanish when $k=2$ and $p=0$. Opposite pairing and the recurrence give $P_t=Q_t=D_j$ at every phase, with $\sum_jD_j=d$. Since $A_j=B_j=d s_j$ and off the attachment both signed counts vanish, a nonzero quotient consumes all $2d$ departures at phase zero. There is just one index, $d$ tiles of each hand at the attachment, all with the same sign, and no $b$ sides at other full labels of phase zero.

Normalize the index by removing $\mu^n$, and turn both axes and negate labels if needed to make this sign positive. The positive lower steps are $u,v$. In this section use $t=-z/u\bmod L$. Every nonzero phase supports exactly $d$ opposite pairs.

### An empty square

Use the [two-coordinate potential](DOUBLE_MOMENT.md#2-a-potential-on-the-refined-labels). In the square
$$
 z=-uX-vY\bmod b,\quad 0\le X,Y\le d,\quad X,Y\in\mathbb Z
$$
put $g(z)=(2L/d)\min(X,Y)(d-\max(X,Y))$ and set $g=0$ elsewhere. Since $t=X-Y\bmod L$ and $2d<L$, the difference is determined, then the coordinates are determined up to common translation by $d$. The only collision is $(0,0)=(d,d)$. With $0\le t<L$, let $H=t(L-t)+g$. For $s=u,v$,
$$
 2+H(z+s)+H(z-s)-2H(z)\ge0.
$$
Indeed the projected part has second difference $-2$ plus $2L$ at phase zero. In the open square the second difference of $g$ vanishes except on the diagonal where it is $-2L$. Outside the open square $g$ vanishes at the center of the difference.

Summing $1+H(\text{end})-H(\text{start})$ on lower arcs gives $2b$ by balance. The attachment already contributes $2dL=2b$. Hence every pair gives equality. No pair on the boundary can step inside, and neither can the attachment. Every neighbor of an interior point lies in the square. There is thus no inflow and by balance no outflow. An occupied interior point would have an opposite pair and hence a step decreasing one coordinate. Iteration would force an exit. This proves emptiness.

### A forced array

In physical units $u$ take axes along the outgoing rays of a positive $\beta$ corner. The two positive triangles at the origin have other vertices $(u,0),(0,v)$ or $(v,0),(0,u)$. Negative triangles are their half-turns. Minimize a generic linear functional with positive coefficients on the leaf. At its unique minimum the leaf occupies a sector strictly narrower than a half-plane. This is a target corner or there is a true corner outside the leaf, even if a tile straddles the point. Its label is the attachment. The minimum cannot be a positive $b$ endpoint or a negative $\beta$ corner. No negative $b$ endpoint is available there. Hence this is a positive $\beta$ corner. Take it as the origin, with the first triangle there. Exchanging axes and multiplying labels by $v/u$ if necessary exchanges the two steps and preserves the empty square.

Along each outgoing axis the opposite bank, if present, starts with $b$ edges. A straddling owner at the origin would be in the leaf, contradicting minimality. A straddling $b$ edge is impossible since back to the common block start neither bank has an owner and their $b$ edges coincide. An opposite owner starting at the origin or after a string of $b$ letters would be a negative tile with a $b$ endpoint at zero. Thus the end of a supplied initial string of fewer than $b$ equal axis edges is on a wall or straddled by the other bank, by coprimality of $a,c$ with $b$.

At site $(iu,jv)$ in layer $t=i+j$ the first hand starts an axis rectangle of sides $u,v$. The site label is $-tu$ by propagation. With the west, south and southwest rectangles in place the gap is $\beta$. On the axes the preceding rectangle and the wall or straddle give the same gap for $t<L<b$. Irrationality forces a single $\beta$ there. For $1\le t<L$ the label is nonzero, so the tile is in the leaf. The $b$ phases of the two choices are $t+1,t-1$. For $t+1<L$ a first-hand tile pairs across $b$ to complete the rectangle, including at the origin.

Through layer $d-1$ this array is forced since the second choice at $1\le t<d$ needs the empty label $(t,1)$. Thus phase $r$ already holds at least $r$ first-hand pairs for $1\le r\le d$. Of the $d+1$ sites at layer $d$ at most one can use the second hand by phase $d-1$, and at most $d$ can use the first hand by phase $d+1$. Write $(ku,\ell v)$ for the unique exception, $k+\ell=d$.

Keep all sites with $i<k$ or $j<\ell$. This set is closed under decreasing the indices, with $d$ sites per layer from layer $d$ onward. Phases $d,d+1$ are full of first-hand pairs. Up to layer $L-2$ the second choice is therefore excluded by the full preceding phase, and each layer fills the next phase. At layer $L-1$ the second choice is still excluded. The first needs $-Lu\ne0\bmod b$ in phase zero since $d>1$ and $\gcd(u,d)=1$. This contradiction proves the claim.

**Consequence.** Every active label has descendants of total cost at least four. Anything cheaper would be a single terminal component of cost two.

## 3. Every exterior branch costs at least four

Only a terminal exterior owner of cost two needs exclusion. At each index $j$ its signed counts vanish at every full label by Section 2. Normalize the steps to $\pm u,\pm v$. Test the balanced endpoint measure against the square modulo $b$. The mixed terms vanish, and $v^2\equiv u^2\bmod b$, so the index population $n_j=2LD_j$ is divisible by $b$. For odd $b$ this gives $2b\mid n_j$. For even $b$ the square is well defined modulo $2b$, $u$ is odd and the number of steps of magnitude $v$ is even by the vanishing signed counts. The same calculation gives $2b\mid n_j$ again. Thus there is just one index and $D_j=d$.

Apply the [single-index row argument](THETA_LEAF.md#2-a-row-that-can-move-its-start) for just $d+1$ rows. Here are details of the adaptation. Read the side with the interior above, reflecting as needed so its $c$ letters read $C_1=(\alpha,\beta)$. By the two hands the only possible $a$ letter is $A_2=(\gamma,\beta)$, also on upper banks parallel to this side. A $b$ letter there belongs to a different class and requires full label zero. Straight sectors have angles $\alpha,\beta,\gamma$ or $3\alpha,\beta$ since $\gamma=2\alpha$ and $\beta=\pi-3\alpha$.

The two protections used in the row proof hold for $1\le n\le d$. A length $nb$ can only be $b$ letters by reduction modulo $u$ after cancellation. A length $na$ can only be $a$ letters. Indeed after cancellation $ma=xb+yc$ with $0<m\le d$ forces $u\mid x$, while $ma\le du^2<ub$, so $x=0$ and $v\mid m$, impossible. Thus a chain of at most $d$ such letters facing an initially different letter must end at a straddle, provided both banks start together.

The first non-$b$ letter is $C_1$. Any initial $b$ letters have angles $\alpha,\gamma$ since no $\gamma$ fits at a corner and two cannot occur at a junction. The first $C_1$ starts at zero and its transverse $b$ lies along a wall or faces a $\beta$ corner across it. Take the maximal run of $K$ such $c$ letters. Here $K\le b$ by $5vb\le bc$. Internal junctions have nonzero full labels. At each, $\beta,\alpha$ leave $\gamma$. The split into two $\alpha$ angles is impossible. Taking the horizontal exponent as zero, the transverse and slant lines have exponents 1 and 3. The first split angle between 1 and 2 could have no $c$ edge of this component. The unique inverted cell therefore completes the parallelogram. At the right end either the next letter is $A_2$, or the target corner leaves $\alpha$ after $\beta$. Indeed a $b$ letter requires label zero and $K=b$ uses the entire side. In either case the slant $a$ faces an $\alpha$ corner and hence a non-$a$.

At each of the first $d$ transitions the transverse chain on the left and the slant chain on the right are still protected, since neither has yet exceeded $d$ steps. Width one would bring the two protections to one point on distinct lines, impossible. Otherwise the inverted cells supply a whole horizontal bank of length $(K-1)c$ between them. Its left angle is $\alpha$. Its upper cover cannot be all $b$ since $0<K-1<b$. The next first $C_1$ again starts at zero, inherited along the transverse $b$ and any initial $b$ letters. A nonempty initial string restarts the transverse protection at its $\gamma,\alpha$ junction. A shorter run restarts the slant protection against $A_2$. Otherwise the corresponding old protection continues, exactly as in the linked induction. This yields $d+1$ distinct first tiles of the same hand and sign at zero, exceeding $D_j=d$.

## 4. The last two possibilities

Each root branch costs at most $25-4-4=17$. For any nonempty forest of cost at most 17 use (1), parity and the odd-cost test. Before reflection we get these lower bounds on its cost, with $m$ the absolute value of its total signed winding.

| $m$ | 0 | 1 | 2 | 3 | 4 | 5 | $\ge6$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| lower bound | 2 | 7 | 10 | 13 | 16 | 17 | impossible |

For reproducibility the entire recursion is in [check_five_cut.py](check_five_cut.py). In order of increasing cost $n$, take a starting component of cost $k\ge2$ with $k\ge7$ if odd. Absorb all inactive descendant costs into $k$, which only relaxes the tests as their winding is zero and cost even. Partition $n-k$ into $p$ parts of size at least four. For each part use the previously computed forest winding set, adding an arbitrary signed entry from each to a starting winding $r\ge0$ with
$$
 r\equiv k\bmod2,\qquad 5r< k(p+1).
$$
Record both signs of the result, since simultaneously reversing all winding signs preserves these tests. Also include all sums for two nonempty forests of smaller costs adding to $n$. This last operation allows several children through one label. Only the following two starts of a single tree can attain magnitude five, each at cost 17 with starting winding five and zero signed winding in every part.

| $k$ | active costs |
|---:|---:|
| 9 | $4,4$ |
| 13 | $4$ |

Every component in a cost-four part has no active label by Section 2. Hence all its currents vanish by (1). Off its attachment both signed counts vanish, and at phase zero $2d\sum_j|s_j|\le2\sum_j D_j=kd$. Thus for the whole part $D$ each alternating residue sum $E_h(D)=\sum_{j\equiv h\ (3)}(-1)^j[X^j]Q_D$ has magnitude at most two.

Apply the [reflection bound (13)](DOUBLE_FIVE.md#2-branch-estimates) to the starting component of class $i$. In both cases all currents there are aligned, since (1) gives $\sum|J_j|<6$ and $I_F=5$. The branch value at a cost-four part is $-E_{i+2}(D)$ by (14) there. Projection to phases can only reduce the sum of positive parts, dropping phase zero. Hence the actual starting cost, and therefore also the enlarged $k$, satisfy
$$
 k\ge3R-2p>15-2p.
$$
This excludes both lines.

Each nonzero root winding of magnitude $m$ now costs at least $3m+4$, with $m\le4$. At least two such roots are needed and the sum of magnitudes is at least five. With at least three nonzero roots the cost is at least $15+12=27$. With two, a third exterior branch is required and the cost is at least $15+8+4=27$. Only 25 units are available. $\square$

The [isolated divisor argument](ISOLATED.md) measures how many distinct integers lose their last candidate under this bound.
