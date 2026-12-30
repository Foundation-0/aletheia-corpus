# Blinded audit of Draft C

## Decision

**AUDIT_REPAIRED.** The Euclidean rates survive. The proof below supplies missing conditioning, scheduling and regularity details. In particular **$99/50$ is inclusive**. The four headline walls are suprema. No argument here establishes the inclusive endpoint at any of those four suprema.

**AUDIT_PASS for both dual identities.** The six-transition certificate excludes 2 for every chain obeying the stated rows and the short-chain convention. The description by geometry alone needs qualifications. The price model used in proving necessity is made explicit below. No minimax upper bound for arbitrary lower-bound methods follows.

I used only the five files in the designated snapshot. C, P, V and L below refer to the numbered text lines of the report, paper, Python and Lean files respectively. In particular the files do not include Draft B, its rounded-front formula, its Lean source, the original drafts' exhibits, or a Lean receipt. The proof below is a standalone completion of the supplied construction. It does not assume that any missing formula or historical replay has been checked.

| Claim | Verdict | Finding |
|---|---|---|
| C105–119, Theorem 1 | AUDIT_PASS | Exact for the row class. The cap covers the second regime. |
| C123–135, Theorem 2 | AUDIT_PASS | All 18 positive prices recovered independently. No axis symmetry, chain monotonicity or variable signs enter the identity. |
| C105–115, necessity for the verbally described class | AUDIT_REPAIRED | State the volume charges, coverage, escape and terminal assumptions explicitly. Arbitrary convexity and a pointer alone do not define those charges. |
| C136–147, obstruction | AUDIT_PASS | The four weighted slab deficits are exactly 95. Dropping fit requires retaining physical sizes for the auxiliary decimal bound. Nonconvex extensions are conjectural. |
| C151–162, Theorem 3 and interpolation | AUDIT_REPAIRED | Take the root displacement above the maximum specified below. Give the terminal join and a stopping rule. |
| C165–169, corner | AUDIT_PASS | The two velocities have disjoint nonzero time sets. Jets match at the turn. Spatial traces need no global separation. |
| C170, remaining time determines $L_2$ on leg 1 | AUDIT_FALSIFIED as a literal inference | Two lengths give exactly the same observation. Fix the fresh short coordinate first. |
| C170–173, both probability bounds and adaptive use | AUDIT_REPAIRED | The conditional density argument below gives exactly the claimed powers, including future stages and leg-only hits. |
| C47–55, C172–183, regularity and progress | AUDIT_REPAIRED | Supply the missing rounded front, local depth proof, gradient test for bounded inner width and precise miss events. Only neighboring sibling supports require separation. |
| C198, $d=3$, all $\beta$ | AUDIT_REPAIRED | The one-block ellipse uses a straight departure. The three constant prices and terminal join are verified below. |
| $d=4,5,6$, $\beta=1$ and the six Hölder pairs | AUDIT_PASS for arithmetic, AUDIT_REPAIRED for the oracle proof | Same exponents and same numbers of platforms. |
| C193–196, straight rows | AUDIT_PASS | Matching dual prices given below for the specified straight LP. |
| C202–216, supplied Python and Lean | AUDIT_PASS for the exact data and source-level mathematical statements | Nine Python replays succeeded. No Lean execution, build or kernel replay. Axiom and build history remain unverified. |

### What gives the deficit

Write $C_i,F_i^{\rm fit},L_i,S_i,H_i$ for nonnegative slacks of conn, fit, last, stage, last-short. Reserve $F(x)=g-p+px$ for a **width exponent**. With $n=d-1, B=n-1, p=1/(1+\beta), \alpha=1/(1-g)$, the critical identity is

$$
\boxed{\displaystyle
2-\frac{19508}{9849}
=\frac{2}{9849}\sum_{i=1}^4(38,1118,364,1040)_i\,
\frac{(3/4)^i}{12}
=\frac{2\cdot95}{9849}.}
$$

Indeed $g=1/2, x_i=(3/4)^i, A_i=4x_i, a_i=2x_i/3$ zeros every other priced slack. The required child radius exceeds the parent's narrow radius in exponent by $x_i/12$. This evaluation explains the *size* of the deficit because the same dual has a matching feasible limiting primal. At $g=1/2$ its left side in raw slack units would have to be $-95$. Thus any proposed escape retaining this normalization must invalidate at least one positively priced inequality or its applicability. If the other rows stay intact, one needs at least 95 weighted units of violation of the four slab constraints. Equivalently, the paired constraints
$$
 A_{i+1}\le A_i-5F(x_{i-1})+3x_{i+1},\qquad 1\le i\le4
$$
encode the tradeoff between exposing a full-depth well on departure and spreading future centers inside the known parent's narrow slab. No choice of rotations or fanouts preserving these prices reaches 2. There is no proved unique mechanism a new construction must use.

## 1. Which schedules the wall covers

Put $x_0=1$. For a physical level write $S^{x_i}$ for the duration, $S^{a_i}$ for the narrow width, $S^{A_i}$ for the volume. In power comparisons allow constant or $S^{o(1)}$ factors. Upper-case $A_i$ denotes log volume, whereas the scalar field $A(t,z)$ below denotes local depth. In this section a charge is an upper-bound method's number of eligible positions times a uniform one-query hit bound. To infer a necessary row, this price must be required to be $S^{o(1)}$ or smaller. A large union bound does not by itself imply success of an attacking algorithm.

Here is a precise reading sufficient for the asserted upper theorem. One can simply define the algebraic class by C109–115. For the geometric derivation one needs the following details of the charging scheme.

* A platform of height comparable to $S^{x_{i-1}}$ has a known static enclosing body with comparable volume and minimum width. The charged, detectable part at the stage test has comparable volume. Fixed dilations preserve these comparisons. A transverse line sees a change of that order across $O(S^{a_i})$ with exterior slope $O(1)$ or with the affine background subtracted. With unscaled Hölder budget $O(S^{1-g/p})$, integration gives height at most $O(S^{a_i}+S^{1-g/p+(1+\beta)a_i})$. For $g\le p$ and nonnegative physical widths this gives **fit**. Equivalently impose the stated minimum detectable width. A well at depth exponent $x$ charges radius at least $S^{F(x)}$.
* **Conn** uses $S^{x_i}$ possible current positions. Escape from a known body must expose a full-depth tube for at least order $S^{a_i}$ time in a known constant enlargement of volume $O(S^{A_i})$, within a time window $O(S^{x_i})$. This follows for a bounded-speed crossing of a free shell of thickness comparable to the minimum width. Fit keeps the test balls inside a further constant enlargement. Integrating over time and space, the supremum one-query probability is at least of order $S^{a_i+nF(x_{i-1})-A_i-x_i}$. Multiplication gives $A_i-a_i\ge nF(x_{i-1})$. A shell hidden under another platform would require a separate proof of exposure.
* **Stage** charges $S^{x_{i-1}}$ eligible positions against a future target of volume $S^{A_i}$ inside a known parent of volume $O(S^{A_{i-1}})$. Averaging the indicator of the target gives $A_i+x_{i-1}\le A_{i-1}$. **Last** charges $S^{x_i}$ positions when the next target is confined to a known ball of radius $O(S^{x_i})$, e.g. by bounded speed from the known adjacent entrance. This gives $x_i+A_i\le nx_i$. For **last-short** intersect that ball with a known slab of thickness $O(S^{a_{i-1}})$. Its volume is $O(S^{a_{i-1}+(n-1)x_i})$ by slicing orthogonally to the slab. Subtract $x_i$ to get C113. One needs confinement of the charged set, or of a comparable fraction, in each averaging region. The estimates allow rotations and nonuniform laws. They require the quoted numbers of eligible positions at common scales, even for unequal fanouts.
* A platform-free continuation is charged at bounded terminal width, $F(x_M)\le0$, and at least the first-stage well price, $x_M+nF(x_M)\le A_M$. For instance a fixed-size terminal leaf with persistent full depth cannot support a growing detectable width under the same bounded-speed, volume-charged recursion. The terminal hypotheses are part of C115. With no platform at all the convention forces $g\le0$.

The operational details matter. If a last-stage price were charged only at $S^u$ positions with $u<x_i$, the slicing argument would give $A_i\le a_{i-1}+(n-1)x_i-u$, a different row. Similarly, if only centers are confined but a charged body protrudes far beyond the ball, dividing its full volume by ball volume is unjustified. This limits the unrestricted verbal interpretation. Both dual identities remain valid. C105 by itself neither defines a general ragged progress measure nor proves the exposure and occupancy assumptions for every conceivable convex construction. The minimal scope repair is to name the C109–115 price class explicitly.

### Elimination and all dual coefficients

All slacks are right minus left in C109–113. Set $t=(n+1)p, h=t+1-B$. Direct expansion gives
$$
 h(C_1+F_1^{\rm fit})+(t+1)L_1+
 B(C_2+F_2^{\rm fit}+S_2)
 =(n+1)[Bp-(1+t)g].
$$
For $h\ge0$ this proves $g\le Bp/(1+t)$, equivalent to $\alpha\le(d+1+\beta)/(3+\beta)$. For $h<0$ the right-hand bound on $g$ exceeds $p$. The cap follows from termination and $x_M\ge0$, or for an infinite physical chain from $A_i\ge(n+1)(g-p)>0$ if $g>p$, hence $x_i\ge A_i/B$ and stage forces an impossible unbounded cumulative decrease. The descent cap can also be obtained directly by stepping distance $(\varepsilon/2)^{1/\beta}$ down a unit gradient direction while the gradient is at least $\varepsilon$. Throughout that segment its downward component is at least $\varepsilon/2$.

For $n=5,p=1/2$ the integer prices are

| $i$ | $C$ | fit | $L$ | $S$ | $H$ |
|---|---:|---:|---:|---:|---:|
|1|38|0|919|0|0|
|2|1118|0|199|881|38|
|3|364|0|0|0|1118|
|4|1040|0|0|754|364|
|5|338|338|0|78|1040|
|6|780|780|0|780|0|

Let the five columns be $c_i,f_i,l_i,s_i,h_i$ with zero continuation. Coefficients of $a_i,A_i,x_i$ respectively are
$$
 -c_i+f_i+h_{i+1},\quad c_i-l_i-s_i-h_i+s_{i+1},\quad
 4l_i+3h_i-s_{i+1}-(5c_{i+1}+f_{i+1})/2.
$$
All vanish. The coefficient of $g$ is $-\sum(5c_i+f_i)=-19508$ and the constant is $(19508-5\cdot38)/2=9659$. These calculations are over the reals. Multiplying only the doubled Lean width rows by half their prices recovers the same partial sums. Dropping last-short admits the displayed critical ray in the infinite row system. For a finite horizon use that ray as a prefix. This statement concerns the relaxation, without a claim of an inclusive critical construction.

For $M\ge1$ shorter than the certificate, take the artificial continuation from C115. At the first appended row each candidate for the new minimum is at least $(n+1)F(x_M)$, using $A_M-x_M\ge nF(x_M)$, $a_M\ge0\ge F(x_M)$ for physical axes and $F(x_M)\le0$. At later rows $F(0)\le F(x_M)$ and the same lower bound with $F(0)$ is preserved by the minimum. The appended $x=0$ rows satisfy last, stage and last-short directly. The artificial coordinates may be negative. This argument avoids even the ordering $x_{M-1}\ge x_M$ used implicitly in C115. Alternatively the comparison with $F(x_M)$ follows from fit when physical durations are nested.

**Auxiliary no-fit assertion, C141.** With nonnegative physical short exponents the independent eight-level LP gives $\alpha\le1440313/721920<1.9952$. Its only lower-bound multipliers are on $a_7,a_8$. For shorter physical chains without fit, append $x=a=0$ and $A=nF(x_M)$ first, then $A=nF(0)$, which works by the terminal condition and $a_M\ge0$. The decimal assertion would fail for completely unrestricted signed variables after deleting fit. For example set $g=p=1/2, x_i=0, A_i=-3i, a_i=A_i-5F(x_{i-1})$. This satisfies the remaining rows at every index. Its negative volumes and widths violate the physical interpretation.

### Straight-only prices

For the specific extra constraint $J_i=a_{i-1}-x_i\ge0$, the following lists give nonzero multiples of the indicated slacks. All unlisted prices vanish. They were derived by the independent solver, which also checks primal feasibility.

* $d=5$. $3C_1+16L_1+14F_2^{\rm fit}+14C_2+L_2+13S_2+3J_2=35-82g$.
* $d=6$. Use $C_{1:6}=(176,7046,2184,676,208,52)$, $L_{1:6}=(5813,1409,2184,676,208,52)$, $J_{2:6}=(176,7046,2184,676,208)$, $S_2=5637$ and fit 6 price 52. The sum is $25441-51762g$.

These imply the two straight suprema for the listed LP schedules. They do not classify every possible parametrization by straight lines.

The $d=4$ straight entry in C10 also needs a strict straight witness, because the displayed general strict witness has $x_2>a_1$. One such witness has $g=3/10$ and triples $(71,41,49)/100,(40,17,24)/100$. Substitution gives minimum slack $1/100$, including $a_1-x_2=1/100$, and terminal width exponent zero. Mix with the closed $(8,4,6)/12,(4,2,3)/12$ at $g=1/3$, which has $x_2=a_1$. This gives the same straight supremum $3/2$.

## 2. Realizing the strict chains, C92–101 and C151–162

Fix a strict schedule as in Theorem 3. The number of platforms on a branch is fixed independently of $S$. Use
$$
 D=S^{x_N}=S^{1-g/p},\qquad
 w(R)=(1+(R-1)/D)^p,\qquad R\ge1.
$$
Then $D w(R)^{1+\beta}=D+R-1$, and $w(S^x)\asymp S^{F(x)}$ on $[x_N,1]$. The ratio $F(x)/x=p+(g-p)/x$ decreases as the positive duration exponent decreases. The terminal tree therefore needs only bounded width. These statements establish the observation in C98 without a repeated-shape hypothesis.

**Levels.** At the beginning of a block let the triple of exponents be $(x,a,l)$, giving duration and the two draw scales. At the root set $x=1$ and
$$
 \max\{x_1,(1+A_1)/n\}<a=l<1.
$$
This interval exists by last. C162's instruction to start just above the second term alone can miss the first. For example $n=3,p=1/2,g=1/20$, one platform $(9/10,7/20,2/5)$ satisfies all strict rows but $(1+A_1)/n=43/60<9/10$. The intended decreasing interpolation would have negative contraction for sufficiently small slack. V226 already uses the repaired maximum.

Write $(y,c,b)$ for the next platform, $V=c+Bb$, $m=\min(a,y)$, $f=F(x)$, $h=F(y)$. Interior nodes of duration $S^t$ use displacement scales $S^r,S^s,\ldots,S^s$. Interpolate with parameter $\lambda$ from $(y,m-\eta,y-\eta)$ at 0 to $(x,a,l)$ at 1. Decrease $\lambda$ from 1 by the factor $(l-y+\eta)/(x-y)\in(0,1)$. Then $t_{\rm next}=s+\eta$, and both displacement powers strictly decrease. At both ends
$$
 t+V<r+Bs,\qquad t+nf<r+Bs .
$$
At 1 use stage or the root choice. At 0 use last if $m=y$ and last-short otherwise. The second inequality follows from $V>nf$ by fit and conn. Affinity proves both throughout. Stop with $t$ close enough to $y$ that the exact final displacements $m-\eta,y-\eta$ satisfy both inequalities. They exceed $c,b$, respectively. The preceding displacement powers are larger, and the final child duration is $S^y$.

For a boundary with $m=y$ choose the straight short-axis clock. If $m<y$, take the two-leg clock. The priced departure inequalities at that final node are respectively
$$
 y+nf<r+Bb,\qquad
 y+nf<s+Bb\ \text{ and }\ y+nf<r+s+(B-1)b .
$$
For the second pair use conn and the extra departure row with $\eta$ sufficiently small. The two-leg version also works at equality $a=y$, since $y>b$. At every nonboundary level the next displacement volume pays for the wait by the next level's second inequality. Replacing one next long exponent by the larger current one also pays for ordinary departure. At a boundary the wait uses $y+nh<V$. These are precisely the powers needed in §5 below.

**Terminal join.** After platform $N$ take $y=a_N/2$ as an auxiliary duration exponent and $V=f=0$, with no target platform. The interpolation works by exit wait at its start and $(n-1)y>0$ at its end. Take $\eta$ small enough that both last displacement powers exceed $13y/20$. At duration $T=S^y$ use isotropic draw scale $T^{13/20}$, child duration $T^{4/5}$ and repeat. Stop subdividing when that child would fall below a fixed $S_0$. Every leaf still makes its own independent exit draw. This last detail is essential to charge a connection from a leaf.

**Times and draws.** Use the partition P412–455 with child duration $T'$, maximum draw scale $R$, and $K R$ in place of $16R$. Thus there are $\lfloor T/(T'+KR)\rfloor$ children separated and flanked by equal gaps. In all finite strict levels $R=o(T')$, $T'=o(T)$, and gaps are at least $KR/2$ and $O(T')$. This follows by substituting the floor and bounding the remainder by $T'+KR$. Take for example $K=128$. The same bounds hold in the tail for large $S_0$. The retained fraction of duration is $1-O(R/T'+T'/T)$. In the tail the losses are $O(T^{-3/20}+T^{-1/5})$, summably small because successive reverse durations grow by the power $5/4$. The strict finite losses tend to zero. Leaf durations lie in $[S_0,S_0^{5/4})$, so there are $N_{\rm leaf}=\Theta(S)$ leaves and at most $T/S_0$ below duration $T$. All constants may depend on the fixed chain.

A node has a known entrance $U$. Relative to it draw each child entrance and the node exit independently, as in P539–564. Use independent coordinates, alternating the signs on coordinates 1 and 2 with magnitudes in $[R_j,2R_j]$ at their respective scales. Use symmetric intervals $[-R_j/\sqrt n,R_j/\sqrt n]$ for the others. The remaining-coordinate vector has norm at most the long scale. Either continuous uniforms or independent uniforms on the integers of those intervals work, after increasing $S_0$. The lattice version avoids any measurability issue for unreachable transcripts. An interval of length $O(q)$ has probability $O(q/R_j)$ for $q\ge1$. The constants depend on dimension. The exit of child $k$ is $v=u_k+V_k$ where $V_k$ is its own exit draw. All relative child scales are smaller than parent scales, by powers or by a uniformly small ratio in the tail. For the initial gap take $v=0$. The next destination $u$ is the next entrance or the node's exit. Rigid addition of all ancestor entrances restores absolute coordinates.

## 3. Curves, platforms and the complete scalar function

### 3.1 Timed paths, C165–169

Let $s_k$ be the polynomial integral of $[u(1-u)]^{k-1}$ normalized to have integral 1 on $[0,1]$, extended constantly at both ends. Thus $s_3$ is the paper's quintic. Put $P_b(v)=v s_3(v/b)$. It is $C^2$, agrees with the positive part off $(0,b)$, has error at most $b$, derivative between 0 and 3, and second derivative $O(1/b)$. Indeed $s_3'=30u^2(1-u)^2\le15/8$. Here $X=S^x$ is the **block** duration, even in its much shorter unplatformed subintervals. Set $b=w(X)$, using a bounded width in the final block.

Write $T_e$ for gap end and $W_+$ for the next platform long radius at a transition, zero for displacements inside a block. Use the same reserve on all gaps at a transition, including the last one. Put $H=P_b(T_e-t-2W_+)$. For $L_j=|u_j-v_j|$ in this subsection subscripts indicate coordinates. In the bent case set
$$
 \theta_1=P_b(L_1-P_b(H-L_2)),\qquad
 \theta_2=P_b(L_2-H),\qquad
 C=(v_1+\sigma_1\theta_1,\ v_{2:n}+(\theta_2/L_2)(u-v)_{2:n}),
$$
where $\sigma_j=\operatorname{sign}(u_j-v_j)$. The horizontal part of $C$ here is given in local coordinates. Both lengths exceed $b$ by a large factor. Before the turn $H\ge L_2$ forces $\theta_2=0$. When $H\le L_2$ one has $\theta_1=L_1$. At equality all first and second derivatives of the moving coordinates vanish. The same flat jets hold on leaving the first wait and entering the last. Hence $C$ is $C^2$ across all joins. Speeds are bounded by $3^3=27$ and $3^2\|(u-v)_{2:n}\|/L_2\le63$. For a straight clock use $\theta=P_b(L_j-H)$ and $C=v+(\theta/L_j)(u-v)$, taking a largest-scale signed direction $j=2$ internally and $j=1$ on straight platform boundaries. The ratio of displacement norm to chosen longitudinal length is at most 7 by the draw ranges, alternation and small relative child displacement. For example on an outgoing isotropic jump the length is at least $(2-o(1))R$ while the norm is at most $(6+o(1))R$. Initial jumps have ratio at most 3. The chain rule gives $\|C''\|\lesssim1/b$ in all cases. The gap reserve dominates $L_1+L_2+2W_+$ and the analogous straight length. Extend constantly outside $[0,S]$.

The construction is a function of time with a single center. There is no sum of two tubular potentials at the corner. Different gaps have disjoint time interiors. A spatial crossing at distinct times cannot double a derivative. Nonconsecutive siblings can have identical entrances, e.g. draws 1 and 3 on a lattice. Thus C47's separation assertion only holds for **adjacent** siblings. The needed statement is precisely that pair, since all other siblings' time supports are disjoint.

### 3.2 A specified rounded front

This is an explicit replacement for the missing formula cited at C49 and C176. It makes the proof reproducible using the snapshot alone. A transition from block duration $X$ to $Y$ puts a platform on each new block child starting at time $a$, with entrance $U$, and outgoing gap ending at $b_e$. If the parent block starts at $a_0$, put
$$
 P=X+2(a-a_0)-Y,\qquad
 W=\operatorname{diag}(W_-,W_+,\ldots,W_+),\quad
 (W_-,W_+)=K_d(S^c,S^b).
$$
Here $c,b$ are child axis exponents, $K_d$ a sufficiently large fixed constant, e.g. $1000n$. In particular $P\asymp X$, $w(X)=o(W_-)$, $W_+=o(Y)$ and
$$
 W_+^2/X=o(w(Y)).
$$
The last comparison uses the rounding row. With $r=\|W^{-1}(z-U)\|$, define
$$
 q=P_1((a-t)/W_+),\quad
 \mu=w(Y)/(1024W_+),\quad
 \lambda(q)=10^{-3}[(q-1)_+(2-q)_+]^5,\quad
 L=\sqrt{r^2+(\mu+\lambda)^2},
$$
$$
 \Pi_k=P\,s_6((b_e-t)/W_+)\,s_6(2-q-L).
$$
Write $\Pi=\sum_k\Pi_k$. In dimension three the same expressions work with $B=1$. This uses no extra information or draw. The strictly positive floor avoids a singularity on the axis even at integer $q$. Cutoffs vanish with their first two derivatives at the exterior ends. Support requires $a-2W_+<t<b_e,\ r<2$. On the child interval the full plateau includes $r\le1/2$. The preceding gap has already reached $U$ when the rising cutoff is active. On and after arrival the spatial cutoff is nonincreasing in $r$ and the time cutoff is nonincreasing in $t$.

To justify all overlap assertions, within any block all its relative displacements and piecewise interpolants in each coordinate are bounded by a constant times that coordinate's first scale. Sum along a branch, using strict decreases for finitely many levels and a geometric bound in the tail. The two-leg path also lies in the coordinate box. Hence within a block the center is within scaled norm $1/25$ of its entrance for large $S,S_0$. Child doubled ellipsoids and their descendants are then well inside the parent plateau, since each child axis is smaller by a power. Each child's extended time support stays within the parent block, by the gap reserve. Adjacent child entrances differ on the short coordinate by at least twice the relevant parent short draw scale, much larger than $4W_-$. A previous platform can remain present during a subsequent arrival only far from its new well. At common endpoints use vanishing jets. These facts imply that at most one platform has nonzero first or second derivatives at any point.

The local depth and objective from P263–319 and P2390–2420 become
$$
 A=S+2t+2P_{w(S)}(-t)-2P_{w(S)}(t-S)-\Pi,\qquad
 Z=1+D\big[(1+\|z-C(t)\|^2)^{(1+\beta)/2}-1\big],
$$
$$
 U_*=A-(A-Z)_+^3/A^2,\qquad
 G=-S-t+2P_{w(S)}(t-S)+U_*+\sqrt{w(S)^2+\|z\|^2}/512.
$$
The well is exactly $Z<A$. Its horizontal radius is bounded by $w(A)$ since $w(Z)=\sqrt{1+\|z-C\|^2}$. Off the well, including equality, both value and gradient reduce to the public background minus $\Pi$.

**Depth bounds.** Along a full ancestry, heights telescope to $S+2t-\sum P=X+2(t-a_0)$, irrespective of the number of internal levels without platforms. If a further child contributes with fraction $\phi=\Pi_k/P$, the local depth is
$$
 Y+2(t-a)+(1-\phi)P\ \ge\ Y/2+(1-\phi)P .
$$
Indeed $t\ge a-2W_+$ and $W_+=o(Y)$. A full old plateau persists only through an outgoing gap of length $O(Y)$. Thus $D/2\le A\le 3S$ on $[0,S]$, and a cut at block $X$ gives the upper bound $3X$ once all its ancestor plateaus including its own are full. For a well point this fullness follows by induction. At a child time, the parent bound gives distance $O(w(X))=o(W_-)$ to the center, itself deep in the child plateau. Consequently the well cannot occur off that plateau during the child. In a gap, any active well has radius $O(w(X))$ for its containing block. While waiting to depart a platform child, the old time cutoff is still full because $T_e-t\gg W_+$, and the well lies deep in the old plateau, giving the improved $O(w(Y))$ radius. Outside $[0,S]$ the formulas give $S-2w(S)\le A\le4S$.

## 4. Regularity, gap and exclusion of small gradients

### 4.1 Smoothness for every $0<\beta\le1$

In scaled variables $\lambda,\lambda',\lambda''$ are bounded, $|\lambda'|\le1/32$, and $|\nabla^2 L|\lesssim1+1/L$. The potentially large term is harmless. When $1<q<2$, let $d_q=\min(q-1,2-q)$. Then $\lambda\asymp d_q^5$ and $|s_6'(2-q-L)|\lesssim(d_q+L)^5\lesssim L$ on its support. When $q\le1$ and the derivative is active, $q+L-1\le L$ gives the same conclusion. For $q\ge2$ it vanishes. Thus the scaled first and second derivatives are bounded uniformly, including small $\mu$. Also $s_6'\lesssim(1-s_6)^{5/6}$ by integration at the endpoint, hence
$$
 \|\nabla^2\Pi\|\lesssim X/W_-^2,\qquad
 \|\nabla\Pi\|\lesssim (X/W_-)(1-\phi)^{5/6}.
$$
For the product use $1-\phi\ge1-s_6$ separately for both factors. Where differentiation is needed, $D/2\le A\le3X$ and $1-\phi\lesssim A/X$. Therefore
$$
 \frac{\|\nabla\Pi\|}{A/w(A)}
 \lesssim \frac{w(X)}{W_-}(A/X)^{p-1/6}=o(1).
$$
The Hessian bound is $O(Dw(A)^{\beta-1})$ because $X\asymp Dw(X)^{1+\beta}$ and $\beta-1\le0$. The public derivatives have the same bounds. In particular $|\nabla A|\lesssim D w(A)^\beta$.

At a well point put $\rho=w(Z)$. Differentiating the displayed inverse formula for $Z$ gives
$$
 \|\nabla Z\|\lesssim D\rho^\beta,\qquad
 \|\nabla^2 Z\|\lesssim D(\rho^{\beta-1}+\rho^\beta\|C''\|)\lesssim D\rho^{\beta-1}.
$$
This uses $\rho\lesssim w(X)$ at the actual gap, including the constant-width tail. Applying the paper's unmodified acceleration estimate at the wrong subinterval scale would not justify this step.

Let $r_*=\min(1,Z/A)$, $u=r_*^2(3-2r_*)$, $v=3(1-r_*)^2$. Then $U_{*,A}=u$, $U_{*,Z}=v$, $\min(A,Z)\le U_*\le\min(A,3Z)$. Inside the well the second differential in the two scalar inputs is
$$
 -6(1-r_*) (dZ-r_*dA)^2/A .
$$
Since $r_*w(A)^\beta\le w(Z)^\beta$ in the well and $A\gtrsim D w(Z)^{1+\beta}$, every term is controlled. Outside, $U_*=A$. Consequently
$$
 |\nabla U_*|+|\nabla G|\lesssim D w(U_*)^\beta,\qquad
 |\nabla^2G|\lesssim D w(U_*)^{\beta-1}.
$$
The public radial term and the terminal time smoothing have Hessian $O(1/w(S))$, within the bound. These are pointwise $C^2$ estimates for each realization. As $w'=p w^{-\beta}/D$, $w(U_*)$ is uniformly Lipschitz with constant $K\ge1$. On a segment of length $h$ with maximum scale $M$, if $h\le M/(2K)$ integrate the Hessian with scale at least $M/2$. Otherwise use endpoint gradient bounds. In both cases the difference is $O(Dh^\beta)$. This checks the global seminorm across separate bends and supports as well as within each one.

**Gap.** At zero $U_*\le3$, hence $G(0)\le-S+3+w(S)/512$. Everywhere $G\ge-2S+|t-S|-2w(S)$ from the positive-part error. Therefore $G(0)-\inf G\le3S$ for large $S$. There is no factor of tree depth.

### 4.2 No small-gradient escape through a wall, collar, turn or wait

Subtract the public radial term and call the result $G_0$. On $[0,S]$ let $\mathcal D=\partial_t+C'(t)\cdot\nabla_z$. If $\|\nabla G_0\|\le1/256$, then $\mathcal DZ=0$ and $\sqrt{1+63^2}<64$ give
$$
 3/4\le u(2-\mathcal D\Pi)\le5/4. \tag{1}
$$
I verify the step forcing $u>3/4$, since the paper's original inverse width differs here. Uniformly $A\ge D/2\to\infty$ and $|\mathcal D\Pi|=o(A/w(A))$. If $Z<A$ and $\|z-C\|\to0$ along a countersequence, then $Z=1+O(D\|z-C\|^2)$, so $u=o(1)$. This alone would not rule out a large negative $\mathcal D\Pi$. Use the spatial equation as follows.

When $\|z-C\|\le1$, the estimate
$$
 u\|\nabla_z\Pi\|=o(Z^2/(A w(A)))=o(D^{-1}+D\|z-C\|^4)
$$
holds. Also $\|\nabla_zZ\|\gtrsim D\|z-C\|$. If $u\le3/4$, then $v\ge1-u\ge1/4$. The spatial equation $\nabla_zG_0=v\nabla_zZ-u\nabla_z\Pi$ forces $\|z-C\|=O(1/D)$. Now $Z=O(1)$ and the same bound on $u\|\nabla\Pi\|$ contradicts (1). For $\|z-C\|>1$, $\|\nabla_zZ\|\gtrsim D w(Z)^\beta$ and $u\|\nabla_z\Pi\|=o(D w(Z)^\beta)$ by the width comparison in §4.1. Again $u\le3/4$ is impossible. Outside the well $u=1$ already. Thus (1) implies $\mathcal D\Pi>1/3$.

Only one platform can supply this derivative. Analyze it relative to its start $a$.

* **During or after the child, outside the well.** At fixed $z$, $\partial_t\Pi\le0$, hence $\partial_tG_0=1-\partial_t\Pi\ge1$. This also handles $Z=A$ exactly.
* **During the child, inside.** Fullness proved above gives no derivative. While the center waits after the child, $C'=0$ and the partial derivative is nonpositive.
* **Departure.** Write $h=W^{-1}(z-U)$, $h_0=W^{-1}(v-U)$ with absolute old exit $v$. The scaled offset $h_0$ has norm at most $1/25$. Inside the well, $h=h_0+\tau e+o(1)$, with $e$ the unit vector along the scaled displacement and $\tau\ge0$. This holds on the straight path and the first leg. A spatially active wall has $\|h\|\ge1-o(1)$ since $q=0$. Thus $\langle h,e\rangle>0$. The derivative of the inward cutoff in the direction of motion is nonpositive because the actual pairing is $\langle W^{-1}(z-U),W^{-1}C'\rangle$. There is no comparison between Euclidean and anisotropic angles. On leg 2 and at the bend the short coordinate has already changed to the destination, at distance $\gg W_-$ from the old entrance. Its old platform is absent near the well. The new one cannot rise until the center has arrived. These cases give $\mathcal D\Pi\le0$, including zero-velocity joins.
* **Before arrival time $a$ on the rising front.** Here $C=U,C'=0$ and the outgoing time cutoff is one. Thus $\partial_t\Pi>1/3$ and also $\partial_t\Pi<2$ by (1). The two spatial vectors $-\nabla_z\Pi$ and $\nabla_z Z$ have nonnegative inner product since the positive diagonal metric pairs positively with a radial vector. Consequently $\|\nabla_z\Pi\|\le(4/3)/256$. From $u>3/4$ follows $Z>A/2\ge Y/4$ and $\|z-U\|\ge c_0 w(Y)$ for a fixed $c_0$ (one may use $1/8$ for large $D$, by the explicit inverse). Hence $r\ge w(Y)/(8W_+)\ge128\mu$.

For the last case set $c=\mu+\lambda$. The derivative ratio is at most $|W_+q_t|(33/32)L/r$, using $\|\nabla_z L\|\ge r/(W_+L)$. If $q\le1$ then $c=\mu$, and the bound is at most $3\sqrt2(33/32)$. If $1<q<2$, $|W_+q_t|=1$. For $r\ge c/16$ the ratio is at most $\sqrt{257}(33/32)$. Both are less than 24. If instead $r<c/16$, then $\mu\le r/128$, $L\le 2c\le4\lambda\ll d_q$, with the last inequality following from the factor $10^{-3}$. Thus $s_6'(2-q-L)\gtrsim d_q^5$ and $1+\partial_q L\ge31/32$. The upper bound 2 on $\partial_t\Pi$ forces $d_q^5\lesssim W_+/X$. It follows that $\|z-U\|\le W_+r\lesssim W_+^2/X=o(w(Y))$, a contradiction. At $q\ge2$ the cutoff is zero. In every remaining case the ratio gives $\partial_t\Pi\le24(4/3)/256=1/8$, also impossible. This explains exactly where rounding enters.

The radial term has gradient norm at most $1/512$, so $\|\nabla G\|>1/512$ throughout $[0,S]$. For $t<0$ the center is zero. When $\|z\|\le w(S)/4$, $Z/A\le1/4+o(1)$, so $\partial_tG=-1+2u(1-P'_{w(S)}(-t))\le-1/2$ for large $S$. Otherwise the public radial slope alone is at least $1/(512\sqrt{17})$ and the well derivative points outward. For $t>S$ one has $\partial_t G=1$ if $Z\ge A$ or $t\ge S+w(S)$. We have proved the full localization
$$
 \|\nabla G\|\le\delta=1/4096
 \ \Longrightarrow\ S<t<S+w(S),\quad Z<A,\quad \|z-C(S)\|\le4w(S).
$$
This includes every tube boundary and the two exterior collars. There is no demand for a gradient lower bound in the final hidden target itself.

## 5. Probability and adversarial histories

### 5.1 What a query can reveal

Use P934–947 and P1046–1056 with half-open time cells and the last root gap extended to infinity. At a node with pointer in child $i$ test exactly the following events.

1. In the current child's outgoing gap, a **connection hit** means a well hit or a hit on the next platform support if present. Testing its doubled enclosing ellipsoid instead is harmless. The current entrance is known. A miss can leave its platform in the reply.
2. In a future stage $k>i$ a **stage hit** means a well hit or any contributing platform in that child, its subtree or its incoming successor in the outgoing gap. Count the preceding child of that gap, namely $k$, as unknown here. Exclude already known ancestors from the test. During a descendant interval without a new platform one still tests for the well and actual unknown supports.
3. A stage hit jumps through the node, a connection hit through the current child. With neither hit descend into the current child if it contains the time, and otherwise count exactly one leaf. At a leaf always count one. The same rule applies to scanning the output. The pointer never needs to be shown to the algorithm.

A miss returns exactly the public background minus known path platforms, also minus the current child's contribution in case 1. If the time is in an earlier stage or initial gap, the whole reply is computable by the start of the current child. At the endpoints the value and derivative of an absent term vanish. In particular a leg hit without a platform is never simulated as a miss on a trajectory whose continuation must be reproduced. No test charges a whole known ancestor merely because the point is on it.

### 5.2 Conditional one-query estimates, C170–173

Let the pointer leaf start filtration contain the seed and all entrance draws dated by their child starts and exit draws dated by their node ends, up to and including this start. Consider a point fixed by that filtration. In a current connection $u_i$ is known and $(V_i,u_{i+1})$ is fresh. In a future stage $(u_k,V_k,u_{k+1})$ is fresh. The estimates below use only these independence statements. Symbols $v$ and $u$ refer to the outgoing child's exit and next destination. Let $R_1=S^r,R_2=S^s$ be the parent's two draw scales, and $D_1,D_2$ the child's. They apply coordinatewise, with $D_2$ repeated $B$ times. Write $w=w(X)$. Constants of order one in well localization are absorbed into the widths.

**Connection wait.** Until departure, a hit constrains the independent child exit in all coordinates. The probability is
$$
 O\big(w(Y)^n/(D_1D_2^B)\big)
$$
on a platform transition and the same with $w(X)$ on an ordinary level. At a boundary $D_1=S^c,D_2=S^b$. The incoming-platform test is at most $O(S^V/(R_1R_2^B))$ by direct volume. These calculations include all unused time in a long gap.

**Leg 1.** The assertions that $\theta_1>0,\theta_2=0$ imply $H\ge L_2$ and
$$
 C_1=u_1+\sigma_1(L_2-H)+O(2w),\qquad C_{2:n}=v_{2:n}.
$$
This follows by replacing each of the two inner positive-part smoothings by its linear expression on a nonnegative argument. The short destination $u_1$ is still random. For $w=1,H=300,v=(0,0)$, the destinations $(240,120)$ and $(200,160)$ both give $C=(60,0)$ with different $L_2$. Scaling the linear example makes the ambiguity arbitrarily large relative to $w$. It is a local coordinate example, extendable by translation and by adding identical transverse coordinates. For an example inside the prescribed anisotropic draw boxes take positive destinations $(5R_1/4,3R_2/2)$ and $(7R_1/4,3R_2/2-R_1/2)$, keep every other coordinate fixed, and fix any admissible negative departure point $v$ from the previous child. The two sums $L_1+L_2$ are identical. Set $H=L_1+L_2-R_1$. All active smoothings are linear, $\theta_1=R_1$ in both cases, and the two $L_2$ differ by $R_1/2\gg w$. This works for the continuous draws, or with integer rounding and compensating opposite increments. Thus the literal inference in C170 is false.

The minimal correction is to integrate over $v_{2:n}$ first on the event $\|v_{2:n}-z_{2:n}\|\lesssim w$, costing $O((w/D_2)^B)$. **Hold fixed the independent destination short coordinate** as well as these exit coordinates. Now $C_1\approx z_1$ constrains $L_2=|u_2-v_2|$ to an interval of length $O(w)$, so the independent $u_2$ costs $O(w/R_2)$, even allowing both signs. No conditioning on being on this leg is used. Intersecting with the leg only shrinks the event. This proves
$$
 {\mathbb P}(\text{leg 1 hit})\lesssim w^n/(R_2 D_2^B).
$$

**Leg 2.** Now $C_1=u_1,\ C_2=u_2-\sigma_2 H+O(w)$. These two independent costs are $O(w/R_1)$ and $O(w/R_2)$. Given both longitudinal endpoints the interpolation coefficient $\theta_2/L_2$ is fixed. On each remaining coordinate choose whichever endpoint has coefficient at least $1/2$, condition on the other and use the smaller scale $D_2$. This gives
$$
 {\mathbb P}(\text{leg 2 hit})\lesssim w^n/(R_1R_2D_2^{B-1}).
$$
The bend itself can be assigned to leg 1, and the final wait to leg 2. For a straight moving segment the clock coordinate costs $w/R_j$, the other coordinates cost at most $O(w/D_k)$ each by the same interpolation argument. This gives $w^n/(R_1D_2^B)$ on a straight boundary and $w^n/(R_2D_1D_2^{B-1})$ internally.

**Future stages.** For times in the child, freeze the fresh subtree relative to its entrance. Every possible center at that fixed time translates by $u_k$. Each unknown platform there also translates by $u_k$. A time selects at most two adjacent supports per platform depth, and there are only finitely many such depths. Each has volume at most a constant times $S^V$, the next platform volume. There are no such supports in the tail. For a future outgoing gap, condition on $V_k$ and replace the child endpoint scales by $R_1,R_2$ because $v=u_k+V_k$ now contains an independent parent draw. The same two leg calculations, including all transverse factors, give $O(w^n/(R_1R_2^B))$ for a well hit. Either adjacent platform is tested directly. This proves a future-stage bound
$$
 O((S^V+w^n)/(R_1R_2^B))
$$
with the platform term omitted after the last transition. No union over all stages or all descendants is warranted or needed. The time is fixed, and every test was bounded by an event independent of the unknown value of $A$ after using its deterministic upper bounds.

### 5.3 Why selection of a query does not bias these bounds

For each leaf $\ell$, simulate with the same seed to the first scan starting at $\ell$, using only draws dated by its start. If no such scan occurs, output a dummy candidate with negative time. The next destination of stage $k$ is dated by its right endpoint, using the finite node end even in the root's extended last gap. By then all within-stage draws, the two adjoining gap endpoints and the possible platform terms are known. Both legs depend only on those data. For a pointer $m<\ell$ use the following induction, corresponding to P3290–3389.

* Earlier stages, initial gaps, negative times, and a completed leaf $m$ can be evaluated exactly. For time in the current child recurse.
* On the two jump tests evaluate exactly if the stage end has been reached in the available data. Otherwise assume a miss and give the known reply from §5.1. If that assumption is false, $\ell$ lies no later than the end of the tested stage in this node. For a current connection it is in the same child. Therefore the real jump covers $\ell$ in either case. This also covers a hit on an outgoing leg that reveals several endpoint coordinates simultaneously.

Inductively every scan ending before $\ell$ has the correct point, count and reply. In particular the actual scan, if it starts at $\ell$, equals its dated candidate. There need be no equality on other histories. With finite draws one may fix a seed and extend the algorithm arbitrarily on impossible transcripts. Averaging over the independent seed at the end suffices. Conditioning on arrival at the pointer would be invalid. Even a missed binary guess can disclose the one remaining value. Instead bound the intersection of arrival and a hit by the unconditional hit at the candidate, conditional only on the dated data.

Fix a target leaf. At any ancestor a stage jump covering it has at most $T/S_0$ possible starting pointers and a connection jump at most $T'/S_0$ in its child. A fixed candidate time selects just one stage. Union bounding over starting leaves gives exactly the prices in §2, with the factor $1/S_0$. The strict finite prices vanish for large $S$. In the tail the future price is $O(T^{1-13n/20}/S_0)$ and the connection price is $O((T')^{1-13n/20}/S_0)$ or smaller. Since $n\ge2$ these are summable up the tree. The separate equality case is next. Choose constants so that the skipped probability of any leaf is at most $1/8$. By summing, expected skipped leaves are at most $N_{\rm leaf}/8$.

An output with $\|\nabla G\|\le\delta$ lies in the well past $S$. In the extended last root gap either the last stage is future or the pointer is in its child. It therefore jumps through the end unless already counted. For every run the success indicator is at most
$$
 (\#\text{ skipped}+q+1)/N_{\rm leaf}.
$$
Thus for $q+1\le N_{\rm leaf}/16$ success averages at most $3/16$. This proves failure on at least one fixed instance for every such randomized algorithm in P165–187. The extra scan is essential, even when $q=0$.

## 6. The equality costs at $d=3$ and normalization

For $n=2$ the strict last and wait rows conflict when $F(x)\ge0$. Set
$$
 g_*=\frac p{1+3p},\quad 0<g<g_*,\quad
 x=1-g/p,\quad D=S^x,\quad a=(x-g)/2,\quad l=(x+g)/2 .
$$
Then $x>3g$, $a>g$, $l>2g$, $a+l=x$ and $2l=x+g<1$ since $p<1$. Both widths grow, the product is exactly $D$ up to a constant, and rounding and fit are strict. Here is a concrete realization of C44 and C198.

Above $D$ use $T=DZ_0$ with $Z_0$ a duration ratio, unrelated to the field $Z$. For $Z_0\ge M$ take isotropic $R=D Z_0^{5/8}$ and $T'=D Z_0^{3/4}$. Stop on first reaching $M^{3/4}\le Z_0<M$ and there take $R=cD$, $T'=D$, with $c$ a fixed small constant such as $1/(10K)$. Only the last step adds platforms. For large fixed $M$, the upper partition losses are $O(Z_0^{-1/8}+Z_0^{-1/4})$, summable by the reverse power $4/3$. The last step retains a positive constant fraction. All gap, sign and relative-scale bounds still hold. Even the smallest of these displacements dominates $w(S)$.

At an upper node the future price is at most a constant times
$$
 (DZ_0/S_0)D/(D^2 Z_0^{5/4})=Z_0^{-1/4}/S_0
$$
since $w(S)^2=O(D)$. The ordinary connection price is bounded by the analogous expression at the next node, using its two independent exit coordinates (one can replace a child coordinate scale by the larger parent clock scale on departure). At the last ordinary join use $R_{\rm child}=cD$, giving $O(Mw(S)^2/(c^2DS_0))$. This tends to zero for fixed $M$. At the last root node and just below it there are three possible costs without power savings.

| Test | Bound up to a fixed factor |
|---|---|
| Last future stage | $(MD/S_0)D/(cD)^2$ |
| Last connection, incoming platform or waiting well | $(D/S_0)[D/(cD)^2+O(1)/D]$ |
| First future stage within $D$ | $(D/S_0)O(1)/S^{a+l}$ |

The moving straight departure costs $O(S^{2g-l}/(cS_0))$. These estimates are $O_{M,c}(1/S_0)$ or better. The original circular example at $\beta=1,g=1/6,x=2/3,a=l=1/3$ also works with equality in the moving cost. This verifies its inclusive $6/5$ rate. For the ellipse the new endpoint would lose strict fit, and is not claimed.

For clarity, inside $D$ start with the draw pair $(a,l)$ and next duration exponent $\tau=x-a/2>l$. Use next displacements $(a-e,l-e)$ with $e=a/8$. Their sum is $x-2e>\tau$, so the first connection and subsequent future price have strict slack. From there apply the terminal interpolation of §2 with auxiliary duration $(a-e)/2$, followed by the same tail. Its argument needs only $n\ge2$ once the slack is present. Choosing $M$, then $S_0$, then $S$ large proves the leaf and probability conclusions for the one-block construction.

**Normalization.** Put
$$
 f(y)=\frac{k}{S}G(S^g y),\qquad S=(k\delta/\varepsilon)^{1/(1-g)} .
$$
The initial gap is at most $3k$. The seminorm is at most a fixed constant times $k D S^{(1+\beta)g-1}=k$ times that constant. Choose $k$ sufficiently small, independently of $S$. Each scaled value and gradient is simulated with one original query, and $\|\nabla f\|<\varepsilon$ implies $\|\nabla G\|<\delta$. The preceding success bound proves $C_{d,\beta}(\varepsilon,1,1)\gtrsim\varepsilon^{-1/(1-g)}$. For general physical units the transformations $f(y)\mapsto f((\Delta/L)^p y)/\Delta$ and its inverse scale the stationarity threshold by $(\Delta/L)^p/\Delta$ and preserve query counts.

### Consequences and exact endpoint discipline

| $d$ | Type | Platforms | Verified fixed inclusive example | Supremum | Nature of limit |
|---|---|---:|---:|---:|---|
| 3 | ellipse, straight | 1 | $1249/1000$ | $5/4$ | $g\uparrow1/5$ |
| 4 | general | 2 | $100/67$ | $3/2$ | closed LP |
| 5 | straight | 4 | $500/287$ | $82/47$ | closed straight LP |
| 5 | general | 4 | $1000/573$ | $7/4$ | closed LP |
| 6 | straight | 12 | $983/500$ | $51762/26321$ | closed straight LP |
| 6 | general | 13 | **$99/50$** | $19508/9849$ | closed LP |

For every $n\ge3$ case in this table the independent verifier solves both linear programs, first maximizing $g$ with closed rows and then maximizing a common strict slack at fixed $g$. It checks each optimum by primal and dual substitution. The separately supplied strict and closed witnesses were also checked. The rows and $x_N=1-g/p$ are affine at fixed $p$. Giving the strict witness any positive weight in a convex combination with the closed one yields strict rows. This proves all rates below the supremum by monotonicity, without any need for constants uniform in that weight. The cost of taking a limit cannot be discarded at the endpoint.

For the fixed $d=6$ example, $g=49/99$, $x_{13}=1/99$, $1/(1-g)=99/50$. The minimum slack on the manuscript witness in the undoubled inequalities of the verifier is $7/22000$. The independent LP finds a different schedule with slack $349/1085733$. Its 13 rational triples appear in the captured stdout. In particular
$$
 \frac{19508}{9849}-\frac{99}{50}=\frac{349}{492450}>0 .
$$
There is no $S$-dependent interpolation and no logarithmic loss for $99/50$. For $\beta=2/3$, the three additional suprema at $d=4,5,6$ are $17/11,20/11,23/11$. For $\beta=1/2$ they are $11/7,13/7,15/7$. All six have strict witnesses at $99/100$ of the optimal **$g$**, as claimed. Dimension three gives $(4+\beta)/(3+\beta)$ for all $0<\beta\le1$.

## 7. Prior comparisons and machine evidence

### Ancillary facts in C19–90

The paper text hash is the one stated in C20. The model and normalization are at P165–190 and P1269–1347. The time construction, local function and progress arguments used here correspond to P233–319, P391–455, P539–732, P934–950, P1046–1056 and P3290–3402. The proof above replaces the analytic estimates in P2380–2960 where the width changes. The comparison to the supplied paper is a comparison to that text only. I did not attempt to certify a literature priority claim.

* With $k=3n-4$, $b=1-3/k$, $\eta=1/k^3$, $g_0=1-3/n$, the Hessian proxy $(2-b)g_0-b^2=-12/(nk^2)$. The stage exponent $1-nb(1-b-\eta)=-(3n-16)/k^2+nb\eta$ is positive at $n=5$ and below $-\eta$ for $n\ge6$. The connection proxy $ng_0-(n-1)b^2=-(3n-1)/k^2$, with further correction $(1-(n-1)b)\eta\le0$. These match P1470–1616. The waiting comparison follows from $2b-1-g_0=3/n-6/k\ge0$ for $n\ge4$. Thus the paper's original stage calculation genuinely fails at $d=6$.
* The quintic satisfies $1-s_3(u)=(1-u)^3(1+3u+6u^2)$ and $s_3'=30u^2(1-u)^2$. Hence $s_3'\le30(1-s_3)^{2/3}$ and $(s_3')^2\le90(1-s_3)$ since $10u^4(1-u)\le10\cdot4^4/5^5<1$. In V464–477, at $n=3,g=1/6$, the recurrence tends to $3(\omega+2\mu)/2$ and after nine steps gives $t$ between $499/1000$ and $501/1000$. More precisely $t=3(\omega+2\mu)/2+(1-3(\omega+2\mu)/2)/3^9<1/2$. Thus $\omega=1/3-1/10000$ fails $\omega>g+(1-t)(1/2-g)$ but passes the version with $1/3$. This checks the visible E6 correction.
* For the auxiliary eight prices in V424–430 the multiplier vector after multiplying by $n$ is $(1,1,B,B/n,B,B/n,B/n,B)$. The sum is $B(1-2/n)-ng$. For the round identity use $y=(B-1)/B$, $c=B/n$, $T=c^2$, $b=Ty$ and $u=(p-b)/(p+T-b)$. The seven multipliers times $n$ are $(u,u,c,1-u,1-u,(1-u)c,n(1-u))$ in V435–440 order. The sum is $n(pT/(p+T-b)-g)$, with nonnegative coefficients for $p\ge b$. For the ellipsoid identity set $T=(B-y)/n$, $b=Ty$, $m=1-y/B$. With $\Phi(x,A,z)=m((B-1)x-A)+y(Bz-A)$, the difference $n(bX-f)+\Phi(x,V,t)-\Phi(X,A,x)$ is $(A-a-nf)+(a+(B-1)t-V)+y^2(A-x-V)$. Also $nb=B-1-y^2$. Substitution checks the threshold $y(B/n)^2<39/70<b$ at $n=6$, and solving V461's stated prefix inequality at $n=5$ gives an upper bound smaller than $2499/5000$. The derivation of the prefix inequality itself is absent from the snapshot.
* Substituting the latter $T,b$ into $g=pT/(p+T-b)+(p-b)/(64n^3)$ reproduces all nine listed earlier rational rates in V639–652. In particular $921600/534503>50/29$ and $33920000/17279947>53/27$. They are strictly below the respective fixed straight examples. The earlier $d=4$ value $6000/4003$ is also below $3/2$. For C57–58, V600–611 give consistent net and cap exponents. In particular $E=(1+\beta)/\beta$, $N=Ed/(d+1+\beta)$ solve $N=E-N(1+\beta)/d$ and $(1+\beta)g-1+1-g-\beta=\beta(g-1)$. A chart correction $M_0R^{2-\beta}/\rho^2$ is bounded by $(M_0/R^\beta)(R/\rho)^2$. Those scalar checks do not verify the missing spherical gluing formulas or transport proof.

The statements reporting what Draft B reviewed, including R151, the full sphere theorem, unspecified Theorems B/C and its 90-theorem Lean file, cannot be authenticated as historical claims from these inputs. They are not imported lemmas in the proof above. The same distinction applies to C210–216's claims about prior runs. The paper has a different width and platform profile, so simply pointing to its Lemmas 5 and 6 would leave a real gap.

### Source-level Lean audit, without a build

| Source | Number | Independent check |
|---|---:|---|
| L18–45, wallD3 through wallD5 | 3 | Parse each integer antecedent, divide doubled width rows by 2, use the two-level identity. Conclusions $5g\le H,3g\le H,7g\le3H$. |
| L48–93, d6part6 through d6part1 | 6 | Recompute each suffix sum and compare every coefficient, including the preceding hypothesis and integer scale $H$. |
| L95–122, wallD6 | 1 | Check the exact hypothesis list and chain of suffix applications. Final rearrangement gives $19508g\le9659H$. |
| L126–127, halfBlockedByShortAxis | 1 | $36=48-12=4\cdot9>8+3\cdot9=35$, with $5\cdot12=2(36-6)$ and $12=2\cdot6$. |
| L137–152, L202–249, five chain and five optimum statements | 10 | Reconstruct the integer comparisons and rate equations, compare with separate witness data and check terminal equality. Integer $m=1$ enforces strictness even on doubled rows. |
| L169–199 and L251–882, five tree statements | 5 | Decode all 40 blocks and 563 triples. Check the links, every stage, wait, displacement, departure and reserve inequality, and all nonterminal width equations. Counts are 62, 88, 103, 154 and 156. |

The integer implications are homogeneous, so the algebra works for arbitrary real scales too. The finite checks make no universal assertion about arbitrary level lists. In particular the terminal flag bypasses some last-level predicates in L176 and L197–198. The verifier independently checks the actual terminal joins to $13/20,4/5$. The file imports Init, has no visible proof placeholder or added axiom and uses omega, decide and decide +kernel. The advertised 11/10/5 axiom split and binary kernel acceptance require a Lean environment replay to authenticate. The requested zero-build discipline was respected. No such replay is represented as performed.

### Reproducibility and limits of testing

The independent implementation uses a rational dictionary simplex with a feasibility phase, primal substitution and explicit dual recombination. It constructs schedules from the constraints before reading any submitted witness data. The separate source check parses the literal witness tables and integer formulas without running or importing their code. The supplied verifier was replayed separately as an artifact. All five input digests are pinned in the independent script. The prefix 199e9a61 belongs to the submitted **output**, whereas the submitted Python file begins 9ab0f614.

The finite stresses include exact first and second directional derivatives for the two smoothed clocks and a short-axis collar slice, knot jets, both signs, representative points inside and outside the well, adjacent support clearance, time reserve, interval fibers and pointer cuts. There are 1,118 tube/collar samples in each of $\mathbb R^3,\mathbb R^5,\mathbb R^6$. The three-dimensional bent test is a stress model only. The actual three-dimensional construction is straight. The finite tests do not constitute a continuum proof or a test of all randomized algorithms. The rejection inventory is six universal price deletions, eighteen six-level deletions, eighteen sign reversals of rows, one negative price, four invalid schedules and three geometric failures. Each is checked for its specified failure, including a premature second leg.

Run the independent script from this directory with the read-only snapshot at its designated home path. The complete transcript hashes, modes and peak child RSS are in R4.txt. Each of the three modes ran three times, sequentially, with exit 0, zero stderr and byte equality within each verifier. The candidate output matched its snapshot. The independent run reported **78,118 exact tests and 50/50 mutations rejected**, stdout SHA-256 **f14ce8f5ab31955b0775f1bf1cd58bde6065d32a16dc6f0861c5df903747d1c3**. Peak child RSS for the parity batch was 27,880 KiB. The proof, the executable checks and the build-history limitations are separate parts of this verdict.
