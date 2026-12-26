# Why five sites suffice and why first digits can hide higher orders

Depth-2 SOP-27 and LPI-95 for **api_open_math_cascade_p2__emergence**. Independent re-derivation from the mathematical specifications and witness coordinates. [Exact verifier](verify_pilot2_emergence_d2.py) · [certificate](PILOT2_EMERGENCE_D2_CERT.json) · [initial study](SOP27_WHY_PEEL_API_OPEN_MATH_PILOT2.md).

N0 denotes reproduction or an existing sibling result. N1 is relative to those comparisons. OPEN marks an implication left unproved. No global priority or proof assistant claim. The standalone script uses the standard library and reads no previous certificate, generated argument, search log or sibling verifier. Decimal and tight rational centres are data. Every interval is re-evaluated. The numerical search only proposed additional integer configurations.

| Target | Independent verdict | Added information |
|---|---|---|
| P1 | Six original minima verified twice each | 21 unit-charge minima in seven exponent intervals, an equal-charge construction near zero and fixed-row exclusions |
| P2 | Original strict-disk bracket confirmed | $555\le D^*(9)\le558$ even just below $1/2$ |
| P3 | Maximum 26 over 9,003,533 cases | All singular ranks for seven-state connected transpositions |
| P4 | $28/9$ then $3+o(1)$ | Sharp row recurrence at fixed cardinality |
| P5 | All four original rows and both local lifts confirmed | Six obstructed primes among eight, exact orders at all eleven exceptional steps |
| P6 | Both 3D laws confirmed | Global 4D cyclic-simplex threshold including equality |

## P1 · L0. What reached the exact gate?

I exchange coordinates in the original examples so the reflection fixes the horizontal axis. This orthogonal change takes the original integer sites, weights and all six original squares to the first two rows below. I also rechecked the original $2^{-60}$ squares in LOCAL_PENTAGONS.json as distinct subsets of those squares. No numerical Newton convergence assumption enters either check.

Write $U_\alpha(z)=\sum q_i|z-a_i|^{-\alpha}$ with $\alpha>0$. These are **distance** exponents. In the plane 2 means inverse square. The harmonic potential off the sites is the logarithmic limit.

Each row gives the tip $(a,0)$ and the pairs $(b,\pm c),(d,\pm e)$. Weights are per vertex in that order. Read the centre column as $(t,0),(x,\pm y)$. Each of the three squares of coordinate radius $10^{-6}$ contains one strict minimum **throughout** $[\alpha-2^{-41},\alpha+2^{-41}]$.

| $\alpha$ | $(a,b,c,d,e)$ | Weights | $(t,x,y)$ |
|---|---|---|---|
| 1 | 213,169,145,0,111 | 3,1,4 | 93.511641827, 127.907865993, 94.016006455 |
| 2 | 124,117,64,0,63 | 2,1,6 | 64.473105092, 74.022495069, 36.215825935 |
| 1/10 | 22,9,22,−14,13 | 1,1,1 | 1.089877513, 3.726876017, 6.511470619 |
| 1/4 | 25,12,28,−15,16 | 1,1,1 | −0.198279262, 5.045744669, 10.164159231 |
| 1/2 | 10,6,13,−6,7 | 1,1,1 | −0.167806205, 2.306944308, 6.407206987 |
| 1 | 3,2,4,−2,2 | 1,1,1 | 0.177977616, 0.600346685, 1.716819100 |
| 2 | 5,4,8,−3,4 | 1,1,1 | 0.055677455, 1.782294644, 3.636967892 |
| 4 | 22,21,38,−11,19 | 1,1,1 | −0.072912307, 10.934490419, 18.709573231 |
| 10 | 22,21,38,−11,19 | 1,1,1 | 0.035549381, 10.834504868, 18.665180008 |

### L1. Does the full enclosure work?

For $v_i=a_i-z$, $R_i=|v_i|^2$, $s=\alpha+2$ and $w_i=q_i R_i^{-s/2}$ the normalised gradient and Hessian are

$$
G=\sum_i w_i v_i,\qquad J=\sum_i w_i(sv_iv_i^T/R_i-I).
$$

The verifier bounds the trace, diagonal difference and mixed entry separately. It checks positive diagonal entries and determinant, every directed edge against all other vertices and the whole squares, and separation. For a square $X$ centred at $m$ it inverts an integer-rounded approximation to $J(m)$, giving $C$. In each coordinate

$$
|CG(m)|_i+10^{-6}\sum_j\sup|(I-CJ(X))_{ij}|<10^{-8}.
$$

Thus $z-CG(z)$ maps $X$ strictly inside itself and contracts there. Positive curvature makes the fixed point a strict minimum. The certificate rounds the image radius **as a fraction of the box radius** up in units of $10^{-12}$ and the determinant down in units of $10^{-48}$.

Integer powers bracket each rational power on a grid of step $2^{-192}$. For the exponent intervals we also check $1<R_i<2^{20}$. Bernoulli's inequality gives $(1+2^{-37})^{2^{41}}\ge2^{16}$ by grouping into sixteen blocks. Hence multiplying the weight interval by $[1-2^{-37},1+2^{-37}]$ covers the entire drift. The last two rows certify the same pentagon at two separated intervals. Continuation between them remains untested.

### L2. What if the charges cannot vary?

The [five-site construction in #137](https://github.com/Foundation-0/math0/blob/e0c88edb4023df6e6920021ec6abca2d0471b6dc/studies/riesz-tao-braid-transcendence/FOLDS_AND_POLYGONS.md) already gives a weighted pentagon for each $\alpha>0$. **For every sufficiently small positive exponent there is a strictly convex integer pentagon with unit charges and three nondegenerate minima.**

Put $\alpha=20\epsilon^3$ and start the reciprocal sites $u_i=1/a_i$ at the five fifth roots of unity. Prescribe the four complex moments

$$
M_k=\tfrac15\sum_i |u_i|^\alpha u_i^k,\qquad
(M_1,M_2,M_3,M_4)=(0,0,49\epsilon^2/5,-12\epsilon/5).
$$

Keep one site fixed. At zero the derivative in the other four complex variables is the Vandermonde matrix with rows multiplied by $k/5$. It is invertible as a real map too. The implicit function theorem gives a smooth nearby strictly convex configuration. Also $M_5\to1$.

Represent the gradient by $(U_x-iU_y)/(5\alpha)$. One summand before averaging is

$$
 |u_i|^\alpha u_i(1-u_i z)^{-1-\alpha/2}(1-\bar u_i\bar z)^{-\alpha/2}.
$$

### L3. Why does one more site change this limit?

At $z=\epsilon Z$ divide the average by $10\epsilon^4$. The pure powers through degree four give $-P(Z)$ in the limit, while the term linear in $\bar z$ gives $\bar Z$ because its coefficient is $(\alpha/10)\sum_i|u_i|^{\alpha+2}$. All other mixed terms have a factor $\alpha$ and degree at least two. The power series converge with their first derivatives uniformly on bounded $Z$ sets for small $\epsilon$. Thus the limiting field is

$$
\bar Z-P(Z),\qquad 50P(Z)=-5Z^4+12Z^3-49Z^2.
$$

At $0,1+2i,1-2i$ we have $P(Z)=\bar Z$. The squared derivative magnitudes are $0,17/125,17/125$. Returning to real gradient coordinates gives eigenvalues $1\pm |P'(Z)|$, both positive. All three zeros persist. At each fixed exponent in this range rational perturbations of the vertices preserve convexity and the three positive Hessians. Clearing denominators dilates space and multiplies the potential by a positive constant.

**Why the fourth degree matters.** With four distinct sites the logarithmic gradient has numerator of degree three. In the corresponding regular-square scaling the first surviving pure term is cubic. For a degree $d\ge2$ polynomial $P$, each attracting fixed point of $T(Z)=\overline{P(Z)}$ requires a distinct zero of $P'$ in its basin. Indeed, if a basin contained none, every iterate $T^{2j}$ would be an unbranched covering over a small disk in that basin around the fixed point. This follows from polynomial properness and the chain rule since every preimage of the disk belongs to the basin. The inverse branch fixing the centre would have derivative growing without bound, contradicting Cauchy's estimate because the entire basin lies in a fixed large disk. So a cubic gives at most two wells in this nondegenerate limit. The [four-site example near 11.354](https://github.com/Foundation-0/math0/blob/e2bb68ea9f9186f1e793ad1e0b410763925ac9e4/studies/riesz-simplex-open-questions/RIESZ_BOUNDARY.md) gives an upper bound on the infimum. The unrestricted four-site question remains open here.

**What if we fix the vertices too?** As the exponent tends to zero the normalised field tends to $\sum q_i/(a_i-z)$. The verifier clears denominators and checks that every numerator in the table is squarefree modulo 101 with full degree. Every limiting zero is a saddle since the limiting Hessian has trace zero and negative determinant there. Equilibria stay in the convex hull by positive barycentric weights, and uniformly away from each pole by dominance of its own term. Compactness and continuity therefore exclude minima at sufficiently small positive exponents for every fixed row. This leaves open a fixed configuration with multiple logarithmic zeros.

### L4. Can the all-positive statement be checked independently?

Yes, with a configuration allowed to depend on the exponent. The [braid receipt](../braid_emergence_d2_peel_receipt.txt) is one directory above the path suggested for it. The pentagon is already in math0#137 at e0c88edb. It is N0 here. I derived an explicit quadratic to check the all-exponent result independently. The public package references that proof and omits the following duplicate construction.

Take a probability measure of site directions $(X,Y)$ on the unit circle invariant under $X\mapsto-X$. Write $z_j=\mathbb E Y^j$, $s=\alpha+2$, $z_0=1,z_1=0$ and set

$$
z_2=1-1/s,\quad z_3=\frac{s-2}{s(s+2)},\quad
z_4=1-\frac2s+\frac3{s(s+2)}+\frac{3(s-2)}{s(s+2)(s+4)}.
$$

For $D=(s+2)(s+4)(3s-2)$ the two nonapical ordinates solve

$$
P(Y)=Y^2+AY+B,\quad A=2s(2s-1)(s+2)/D,\quad B=(s^3-8s^2-2s+4)/D.
$$

Indeed $L_i=z_i-z_{i+1}$ satisfies $L_{i+2}+AL_{i+1}+BL_i=0$ for $i=0,1$. These determine $A,B$ since $L_0=1,L_1=-z_2=m$ and $L_2-m^2=-P(m)>0$. The endpoint products $DP(-1),DP(1)$ are $2(s^2+7s-6),2(4s^3+7s^2+3s-6)$, both positive, and $P(m)=-(3s-2)/(s^2(s+2))$. Hence the roots lie strictly inside the interval on either side of $m$. The unique two masses of total one and mean $m$ on them are positive. Divide them by $1-Y$ to undo the difference functional and fill the remaining mass at $+1$. This realises all four moments by the recurrence. The apex mass is $(z_2+B)/P(1)>0$, since $sD(z_2+B)=4s^4+5s^3-6s^2-24s+16$ has positive shifted coefficients in $s-2$. Splitting each inner node into a reflected pair gives five exposed vertices. All inequalities persist under small changes of the moments, with $A,B$ recalculated by the two linear equations.

Let $F=(U_\alpha-1)/\alpha$. At the origin $F_{xx}=0,F_{yy}=\alpha,F_{xxy}=-s(s+2)z_3=-\alpha$. The transverse critical graph has $y=x^2/2+O(x^4)$ by reflection and implicit differentiation. The value on the parabola differs from the reduced value by $O(x^8)$ at fixed exponent, by Taylor expansion at transverse stationarity. The squared distance along it is $1-2Xx+(1-Y)x^2+x^4/4$. Multiplication through order six with $X^2=1-Y^2$ gives zero quadratic and quartic coefficients and a sextic coefficient

$$
C=\frac{\sum_{j=0}^8 c_j(s-2)^j}{360(s+2)(s+4)^2(3s-2)^2},\quad
(c_j)=(414720,1319040,1686432,1115968,413220,87500,10427,648,16).
$$

The verifier uses ordered products of the three nonconstant terms. For the degree audit the common denominator of the initial moments is $R=s(s+2)(s+4)$. Extending twice costs $D^2$. Each numerator over $RD^2$ has degree at most nine. Division by $\alpha$ leaves binomial degree at most five. Thus degrees through 14 suffice, and $s=3,\ldots,19$ exceeds the interpolation requirement. This also covers the lower-order node identities. Positivity now holds on the full half-line.

### L5. What forces three wells?

Put $K=6C$. Vary $z_2$ to prescribe the reduced second derivative $J=4K\eta^4$ and choose $z_3=(\alpha-J)/(s(s+2))$ to retain the bend. In the reduced fourth derivative $F_{xxxx}-3F_{xxy}^2/F_{yy}$ the coefficient of $z_4$ is $s(s+2)(s+4)$, so set it to give $-30K\eta^2$. The nodes stay feasible by openness. The reduced derivative at $\eta u$ divided by $K\eta^5$ converges with its first derivative to $u(u^2-1)(u^2-4)$. The slopes at $0,\pm2$ are $4,24,24$. Transverse curvature is positive. The reduced second derivative is the Schur complement, giving three positive definite Hessians. This proves the per-exponent claim. By openness rational sites and charges suffice, and independent common scalings give integral data. For the separate near-zero construction all charges can already be equal. The case of one fixed, exceptional weighted pentagon working for every positive exponent stays OPEN.

## P2 · The integer disk obstruction

**L0.** With two anchors and $n$ unit atoms $|u|\le\rho$, require sums $-2$ for even powers through eight and zero for odd powers through seven. The scalar dimension is $D=n+2$. The original $555\le D^*(9)\le562$ just below $1/2$ checks out. A direct modification of the [closed-disk construction in #135](https://github.com/Foundation-0/math0/blob/ec2f363fc18001c99240999467dda27345257672/studies/tao-isp-fejer-riesz-companion/beyond-companion/CROSSCHECK_AND_D9.md) improves 562 to 558. No fixed-link operator conclusion follows.

**L1.** Put $v=4u^2$. The moments of orders 1 through 4 are $-2\cdot4^k$. Harmonic extension of a squared polynomial modulus on the unit circle is nonnegative throughout the disk. Summing over atoms, the degree-four coefficient matrix has diagonal $n$ and off-diagonals $-2\cdot4^{|i-j|}$. At 551 the vector $(100,26,9,26,100)$ gives $-10769$. Smaller counts fail too.

**L2.** At 552 set $b=5/8,e=-3/4,g=b-e,t=(x-e)/g$ on the circle with $x=\Re v$. Harmonically extend $H=(x-b)^2(x-e)^2$ and $F=t^2(3-2t)$, replacing cosine frequencies by the real parts of the corresponding complex powers. Expanding cosine powers by the binomial theorem gives sums $(552,-8,260,-38,127)$ for degrees 0 to 4. Consequently $\sum H=5/128,\sum F=394784/1331$.

**L3.** On the left semicircle $0\le F\le6H$ by $F/H=(3-2t)/(g^2(x-b)^2)$ and on the right $0\le1-F\le6H$ by $(1-F)/H=(1+2t)/(g^2(x-e)^2)$. Use the extreme linear numerators and the minimum squared distances to the opposite root. At $v=iy$, $z=y^2$, the extensions are $H=z^2/8-5z/128+137/1024>1/8$ and $F=60/121+96z/1331\in(1/4,3/4)$. The half-disk minimum principle extends both inequalities. Count a tie on either side. The right count must be in
$[25246211,25286141]/85184\subset(296,297)$, impossible. This works for arbitrary complex atoms even on the closed disk. Thus $D\ge555$.

**L4.** For the original upper bound take 75 copies of the roots of $z^2-2az+L$ and 65 of $z^2-2cz+R$. Each root $v$ produces the two opposite square roots of $v/4$. Before doubling, the desired sums are $-4^k$. Write
$$
c=(-2-75a)/65,\quad T=8+2(75a^2+65c^2),\quad U=(32+4(75a^3+65c^3))/3,
$$
$$
L=(U-cT)/(75(a-c)),\qquad R=(T-75L)/65.
$$
The quadratic power sums start with $2,2a$ and satisfy $p_j=2ap_{j-1}-Lp_{j-2}$. The first three constraints are exactly the equations for $c,T,U$. On $[621925,621926]/10^6$ direct intervals give $a^2<L<1,c^2<R<1$ and a positive denominator. The fourth residual changes sign from positive to negative by rational endpoint evaluation. Continuity suffices, no uniqueness assumption needed. This gives $560+2=562$.

**L5.** In the sibling witness shrink the 74 conjugate pairs at cosine $623/1000$ and the 63 at $-943/1250$ to radius $9999/10000$ in the $v$ disk. Subtract their power sums from $-4^k$ to obtain $b_k$ for the last four nodes. Newton's identities give $a_0=1$, $a_j=-\sum_{i<j}a_i b_{j-i}/j$ as descending quartic coefficients. The certificate contains that quartic and four exact ratios. Each is $|a_d|/a_0<1$ before replacing the real polynomial $P$ by $(a_0P-a_d z^dP(1/z))/z$. The test works inductively since a boundary root would survive the step, and otherwise the dominant term on the circle preserves the interior count before division by $z$. Thus all four roots are strictly interior. There are $2(148+126+4)=556$ middle slots. This one strict witness fits every radius sufficiently close to $1/2$ from below. Hence $555\le D^*\le558$, excluding 578 as the optimum. Which value is sharp stays OPEN.

## P3 · Why the finite reset count is exhaustive

**L0.** The maximum is 26 on seven states with connected transpositions and one singular map $f$. Extra swaps can only shorten a shortest reset. A spanning tree suffices.

**L1.** Filter all six-edge subsets of the 21 edges by reachability. There are $7^5$ trees. Remove the entire orbit of each chosen representative by all $7!$ permutations, leaving 11 representatives. Restricted-growth words enumerate 876 proper fibre partitions. With $r$ blocks choose the image $R$ of size $r$ and a bijection from blocks to it. These choices count each singular letter once per tree.

**L2.** Solve all two-token swap distances by breadth-first search. The distance $d(S)$ to some collision is the minimum distance from an occupied pair to a pair in one fibre. Any swap word acts as a permutation on tokens, so tracing the first colliding pair backwards proves one inequality and routing a chosen occupied pair proves the other. This is independent of the block labels.

**L3.** Start with $f$. At each remaining size $k\ge2$ route to a colliding pair and apply $f$. Each compression returns to a subset of $R$ and strictly lowers the size. Hence the bound is $r+\sum_{k=2}^r\max_{S\subseteq R, |S|=k}d(S)$. Count every bijection if this is at most 26. It settles 8,935,853 cases. On the other 67,680 compute the shortest word in reverse from all singletons by full preimages under each letter. The first arrival at the full set means exactly that the reversed word resets. The maximum is 26 and the total is $11(7^7-7!)=9,003,533$. The residual histogram is conditional on failing the easy bound.

**L4.** For the path $0,\ldots,n-1$ let $f$ send 0 to 1 and fix all others. A merge removes 0 without decreasing the occupied index sum. A swap decreases the sum by at most one. A shortest reset ends in a merge at 1, so $n(n-1)/2-1$ swaps and $n-1$ merges are necessary. Equality follows by starting with $f$ and then using $s_0s_j s_{j-1}\cdots s_1 f$ for $1\le j\le n-2$ in reading order, with $s_i=(i,i+1)$. Before round $j$ the occupied set is $\{1\}\cup\{j+1,\ldots,n-1\}$.

**L5.** For any $f(p)=f(q)=q$ with $p\ne q$, keep $q$ occupied after each compression. With $k$ holes and at least two tokens the radius $k+1$ ball around $p$ contains at least $k+2$ vertices. A token other than $q$ can reach the hole at $p$ in at most $k+1$ swaps while restoring all intermediate occupancy. Along a shortest path list the holes including $p$, append that token and move the holes forward to the next listed position in reverse list order. The distances telescope. If $p$ is occupied no routing is needed. Including compressions costs at most $1+\sum_{k=1}^{n-2}(k+2)=n(n+1)/2-2$. The initial [connected-swap sibling #139](https://github.com/Foundation-0/math0/pull/139) proves an exact edge-idempotent formula and tests rank six on a larger alphabet including directed triples. Our finite enumeration covers all singular ranks for transpositions alone. The concurrent addendum at 91e66aeb independently covers those same 9,003,533 cases. Count this as a reproduction and keep the reset check local. No unrestricted all-size conclusion follows.

## P4 · The cardinality behind the fourth moment

### L0. Where does the previous equality occur?

In a trifferent ternary code any three different words show all three letters somewhere. Fix a word $x$, let $M$ be the size and put $R_x=\sum_{y\ne x}3^{-d(x,y)}$ for Hamming distance $d$. The full ternary line attains $2/3$, giving the coefficient $10/3$ in [the pair-distance study](https://github.com/Foundation-0/math0/pull/139). How much of that row can survive a fourth word?

### L1. How many neighbours can survive?

Independently forbid a random letter different from $x_i$ at each coordinate. At most one other word avoids all forbidden letters. Thus $\sum_{y\ne x}2^{-d(x,y)}\le1$. Two neighbours of $x$ at distance one must use the same position, or the three words have no rainbow. They then fill a ternary line, and no fourth word can complete a rainbow with every pair on it.

### L2. Why 28/9?

For $M\ge4$ there is consequently at most one such neighbour. At distances at least two use $3^{-d}\le(4/9)2^{-d}$. With no neighbour the row is at most $4/9$. With one it is at most $1/3+(4/9)/2=5/9$, giving the coefficient $2(1+5/9)=28/9$.

### L3. What repeats exactly?

Now let that neighbour be $y$, differing at $i$. Every other word must take the third letter there. Delete $y$ and puncture $i$. The remaining words stay distinct because a collision with $x$ would complete the excluded line, and all others agreed at $i$. No surviving triple could have used $i$ for its rainbow. Every remaining distance from $x$ drops by one. Thus $R_x=(1+R'_{x'})/3$, whence for $M\ge3$

$$
R_x\le\frac12+\frac{1}{6\cdot3^{M-3}}.
$$

Equality is attainable for each size. Starting from the full line, prefix $x$ by 0, make a copy prefixed by 1 and prefix every other word by 2. Triples containing both copies split in the prefix and the rest inherit a rainbow.

### L4. Which rank estimate survives projection?

Use the [projection argument for trifference](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d8784064866316540d42d7ca482fd7b85b/results/trifference/MOMENT.md) at $t=1/2$. Embed letters as the nonzero elements of $\mathbb F_2^2$. For complex weights let $S(v)=\sum a_x\chi_v(x)$ with the product characters, $A=\sum |a_x|^2>0$ and $|v|$ the number of nonzero blocks. Then

$$
\frac{\sum_v2^{-|v|}|S(v)|^4}{3^n A^2}
\le \left(\sqrt{2(1+\max_x R_x)}+(5/6)^{n/2}\right)^2.
$$

For completeness, retain each coordinate independently with probability $1/2$, writing $I$ for the retained set and $k=n-|I|$. For each projected sum $v$ join distinct $x,y$ with $x_I+y_I=v$. In a nonzero block of $v$ all incident words use just two letters. In a zero block the endpoints agree. So an edge and any third incident word must have their rainbow among the omitted coordinates.

On each omitted coordinate choose a letter avoiding the endpoints. Exactly the two endpoints among the incident vertices avoid the chosen string coordinatewise. Thus the edge columns occur in a row selection, possibly with repetitions, of the $k$-fold tensor power of the ternary inequality matrix. Over $\mathbb F_2$ its rank is at most $2^k$. Forest edges are independent by leaf elimination, and a spanning forest has at least half as many edges as incident vertices. There are at most $2^{k+1}$ such vertices.

Let $B_v$ sum $a_xa_y$ over ordered distinct pairs of projected sum $v$ and $X$ sum $|a_xa_y|$ over ordered distinct pairs with equal projection. For fixed $x$, the squared neighbour sums over $v$ total at most $\sum_u(\sum_{y_I=u}|a_y|)^2=A+X$. Cauchy over incident vertices gives $\sum_v |B_v|^2\le2^{k+1}A(A+X)$.

Parseval on the projection gives the fourth moment by multiplying the squared convolution norm by $4^{|I|}$. Averaging retains each frequency with probability $2^{-|v|}$. The weight $4^{|I|}2^k$ has mean $3^n$ and under the reweighted measure a pair collides with probability $3^{-d}$. Applying $2|a_xa_y|\le |a_x|^2+|a_y|^2$ bounds the reweighted mean of $X$ by $A\max R_x$. The diagonal term $\sum a_x^2$ has magnitude at most $A$ and $\mathbb E4^{|I|}=(5/2)^n$. The triangle inequality in the combined squared norm gives the display.

### L5. Why is the limit uniform?

When $M\ge n\ge3$ the recursive bound makes the right side at most $3+o(1)$. For $M<n$ use $|S|^4\le M^2A^2$, giving at most $n^2(5/6)^n$. Thus the asymptotic bound is uniform in codes and weights. The one-coordinate line with unit weights gives $55/18$, so 3 cannot bound every length. Sharpness of the asymptotic coefficient and the exponential growth rate of trifferent codes remain separate questions.

The independent stack enumeration checks every nonempty code through length three. Counts are 7, 102 and 4,770. The two single-step slacks in increasing neighbour count are 1/9 and 0. The rank factor in the projection proof has not changed. The bound bears on the prefactor alone.

### Independent extension after the concurrent update

The [new addendum to #139](https://github.com/Foundation-0/math0/blob/91e66aebea6777118f3eb7cd59bfc5ba104e4258/studies/cerny-connected-swap-and-trifference-lp/DEPTH_TWO.md) also gives this scalar recurrence and goes further by tracking forest components. It reports the stronger asymptotic upper bound $5/2+o(1)$ and the sharp uniform constant $55/18$. I verified the scalar claim above independently. The stronger sibling estimate is credited there. To avoid republishing that argument, the public study establishes the following simultaneous bound directly from the dyadic relaxation.

The [addendum to #139](https://github.com/Foundation-0/math0/blob/91e66aebea6777118f3eb7cd59bfc5ba104e4258/studies/cerny-connected-swap-and-trifference-lp/DEPTH_TWO.md) proves the sharp scalar recurrence by puncturing. It also gets a stronger fourth moment at $t=1/2$ by keeping the sizes of the projection components. I wanted to see how much of the recurrence the box inequality alone remembers. It determines a simultaneous extremiser for **every increasing convex cost** on the individual survival probabilities.

A ternary code of size $M\ge3$ is trifferent if every triple of distinct words shows all three letters somewhere. Fix $x$, arrange the $m=M-1$ remaining distances $d_i$ in increasing order and write $b_i=2^{-d_i}$. The sharp bounds on the ordered partial sums are

$$
\sum_{i=1}^k b_i\le 1-2^{-k}\quad(1\le k<m),\qquad \sum_{i=1}^m b_i\le1.
$$

Independently forbid a uniformly random letter different from $x_j$ at each coordinate. At most one other word survives, giving the last inequality. Every proper prefix therefore sums to strictly less than one. Add its equal powers of two in pairs until the remaining powers are distinct. There are at most $k$ of them and the largest is at most $1/2$. This proves the prefix bound.

One code attains every bound simultaneously. Its ordered distances are $1,2,\ldots,m-2,m-1,m-1$, with the initial list empty for $m=2$. Start with the full ternary line. Prefix $x$ by 0, its copy by 1 and every other word by 2. A triple containing both copies splits at the prefix. Every other triple inherits a rainbow. Each step inserts distance one and increases the old distances by one.

Call the extremal vector of probabilities $b^*$. For any $c\ge0$ the sum of $(b_i-c)_+$ is the maximum of the prefix sums minus $kc$, including $k=0$. Thus it is bounded by its value at $b^*$. Interpolate any increasing convex function on the union of the two finite sets of entries. The interpolant is a constant plus a nonnegative linear term and a nonnegative combination of these hinges. This proves the cost comparison, also called weak majorisation.

### The scalar recurrence and its limit

Choose $0<\rho\le1/2$ and cost $b^{\log_2(1/\rho)}$. The sharp row bound over all lengths satisfies

$$
R_x=\sum_{y\ne x}\rho^{d(x,y)}\le r_M,\qquad
r_3=2\rho,\qquad r_M=\rho(1+r_{M-1}).
$$

At $\rho=1/3$ this gives $r_4=5/9$ and $r_M=1/2+1/(6\cdot3^{M-3})$. Hence $2(1+r_4)=28/9$ and the leading coefficient tends to 3. The entire recurrence follows from the dyadic values and the total mass even if the code itself is unavailable.

For arbitrary fixed $1/3\le t<1$, replace the retention probability by $t$. The two expectation factors are $(2+2t)^n$ and $(1+3t)^n$. The collision parameter is $\rho=(1-t)/(1+t)$. The same size split as above yields leading scalar coefficient $2/(1-\rho)=(1+t)/t$. The verifier enumerates admissible sorted dyadic rows through eight entries at depths up to eight, then constructs extremisers through size 20. These fields are identical in the two releases.

## P5 · The missing digit and the first Newton edge

### L0. Which height is being tested?

For an odd prime $p$, $s\ge3$ and $m\ge0$, put

$$
V(N,m,s)=\sum_{j=0}^N(-4)^{N-j}\binom Nj\binom{2j}j\binom{mN+sj}{sj},\qquad
\Delta=V(p,m,s)-V(1,m,s).
$$

The [carry polynomial study](https://github.com/Foundation-0/math0/blob/e2bb68ea9f9186f1e793ad1e0b410763925ac9e4/studies/bala-carry-harmonic-uniqueness/README.md) distinguishes a zero at one argument from a lift at every argument. Here we follow $m=p^h-1$ for $h\ge1$. At 17 the first digit vanishes for eight consecutive steps. Only one of those steps keeps gaining precision as $h$ increases.

Write $n=(p-1)/2$, $c_j=\lfloor sj/p\rfloor$, $w_j=\binom{2j}j/(j4^{j-1})$. The exact test at **every height** is

$$
\Delta/p\equiv-\sum_{1\le j\le n,\ p^h\nmid c_j} w_j\pmod p .
$$

### L1. Why subtract the baseline?

At $m=0$ the constant term of $(z+z^{-1}-2)^N$ gives $V=(-1)^N\binom{2N}N$. For $A\ge B\ge0$, cancelling the multiples of $p$ in $\binom{pA}{pB}$ leaves $\binom AB$ times the product of $1+p(A-B)/i$ for $1\le i\le pB$ prime to $p$. Reciprocal sums vanish modulo $p$ on each block by pairing. Thus the baseline difference vanishes modulo $p^2$ and the $j=p$ term after baseline subtraction cancels its counterpart at 1.

### L2. How does a carry encode the shift?

Inside the sum $\binom pj$ supplies one $p$ and $\binom{2j}j$ supplies another above $n$. For the remaining terms $\binom pj/p\equiv(-1)^{j-1}/j$. Extracting the coefficient of $x^{sj}$ from $(1+x)^{p(m+c_j)+sj-pc_j}$ gives $\binom{m+c_j}{c_j}$ modulo $p$. Hence $\Delta/p$ has digit $\sum w_j(\binom{m+c_j}{c_j}-1)$. At the specified shift the generating series for those binomials reduces to $(1-x)^{-p^h}\equiv(1-x^{p^h})^{-1}$. This proves the test even at arbitrarily large steps. At $s=p^2,h=1$ all carries disappear from the sum.

### L3. What criterion classifies an arbitrary prime?

Suppose $p^h>\lfloor sn/p\rfloor$. Write $q=(2^{p-1}-1)/p$. Then the digit is

$$
\sum_{j=1}^{\lfloor(p-1)/s\rfloor}w_j-8q\pmod p.
$$

Indeed $w_j\equiv4(-1)^j\binom nj/j$. Integrate $((1-x)^n-1)/x$ from 0 to 1 to obtain $-\sum_{j=1}^n 1/j$ before multiplying by 4. Expanding $2^p-2$ modulo $p^2$ gives $2q\equiv\sum_{j=1}^{p-1}(-1)^{j-1}/j\equiv-\sum_{j=1}^n1/j$.

A prime obstructs **every** eligible step precisely when no attainable prefix equals $8q$ modulo $p$. For $k>0$ the steps with prefix length $k$ are the integers in $((p-1)/(k+1),(p-1)/k]$ intersected with $[3,\infty)$. The empty prefix covers $s\ge p$.

### L4. Which steps hit the first prefix?

| $p$ | $8q\bmod p$ | Exceptional steps | Exact $v_p(\Delta)$ there |
|---|---|---|---|
| 3, 5, 11, 13, 19, 23 | 2, 4, 7, 11, 5, 21 respectively | none | — |
| 7 | 2 | 4, 5, 6 | 3, 2, 2 |
| 17 | 2 | 9 through 16 | $\min(h+1,4)$ at 10, otherwise 2 |

All other eligible cases in the table have order one. Both exceptional primes hit the first prefix $w_1=2$. At seven the two remaining weights are 6 and 1 modulo 7. Step 4 makes both carries one, giving the known uniform cancellation. Steps 5 and 6 give carries 1 and 2, so evaluating at $m=1$ breaks the cancellation.

### L5. Why step 10 gains two further digits

Expand the **original** difference as $\Delta(X-1)=\sum d_i X^i$, suppressing $p,s$. The verifier multiplies $\prod_{t=1}^{sj}(NX+t-N)/(sj)!$ as a rational polynomial and computes the lower Newton polygon. On these exceptional rows $p<2s<2p$, so only terms 0 and 1 survive at $X=0$ for $N=p$. In particular

$$
d_0=(-4)^p+2p(-4)^{p-1}(-1)^s\binom{p-1}s+4.
$$

Write $a=v_p(d_0), b=v_p(d_1)$. The first edge joins $(0,a)$ to $(1,b)$ and every subsequent coefficient has valuation at least $b$. At $(p,s)=(17,10)$ we get $(a,b)=(4,1)$, at $(7,4)$ we get $(3,2)$ and elsewhere in the exceptional rows $(2,1)$. Substitution of $X=p^h$ leaves only a possible tie at $h=a-b$. The leading units have nonzero sum in every row, including $9+5$ modulo 17 at step 10. Hence the exact order is $\min(a,b+h)$. The certificate records both units and every vertex of each polygon.

For the separate choice $m=1$ the first digit weights each carry by its magnitude. Direct integer summation gives $\Delta/557^2\equiv239\pmod{557}$ at $(s,p)=(7,557)$ and $\Delta/1031^2\equiv238\pmod{1031}$ at $(6,1031)$. Each order is exactly two. These are local first differences.

## P6 · Isotropy and symmetry in dimensions three and four

### L0. What does a balanced point see?

At equilibrium set $\mu_i=w_i/\sum w_j$ and $S=\sum_i\mu_i v_iv_i^T/R_i$. The Hessian divided by $\alpha\sum_i w_i$ is $sS-I$. Its trace is $s-D$ in dimension $D$. At a balanced point the least eigenvalue sets the threshold $1/\lambda_{\min}(S)-2$.

### L1. Why is pyramid isotropy unique?

For a regular triangular base of circumradius one and an apex above its centre at height $h$, write $H=h^2$ and $t=z/h$. The axial barycentrics are $t$ at the apex and $(1-t)/3$ on the base. Choose charges proportional to $\mu_i R_i^{s/2}$ to balance there. The two horizontal eigenvalues are $b=(1-t)/(2(1+Ht^2))$, the vertical one $1-2b$. Thus isotropy gives

$$
2Ht^2+3t=1,\qquad t=\frac2{3+\sqrt{9+8H}}.
$$

For example $H=5$ gives $t=1/5$. At $t=1/2$ with this height the positive definiteness threshold is 7. These are adjustable charges. To see why isotropy forces the axis, the matrix with columns $\sqrt{3\mu_i/R_i}\,v_i$ has orthonormal rows at isotropy. Its Gram matrix projects off the vector $(\sqrt{\mu_i R_i})_i$. Hence with $J_0=\sum\mu_i R_i$ the squared edge lengths are $R_i+R_j+2R_iR_j/(3J_0)$. Equal apex edges force equal base radii.

For general balanced $t$ the threshold is $\max\{2t(1+Ht)/(1-t),(1-2t-Ht^2)/(t+Ht^2)\}$ by the two reciprocal eigenvalues. This describes pointwise curvature, allowing the balancing charges to vary with the exponent.

### L2. How many branches survive in four dimensions?

Take the four vertices $(x,y,hxy)$ for $x,y\in\{-1,1\}$. Half turns fix only the origin in common. There $S=\operatorname{diag}(1,1,H)/(2+H)$. In four dimensions take the five points

$$
(\cos\theta,\sin\theta,h\cos2\theta,h\sin2\theta),\qquad \theta=2\pi j/5,\quad 0\le j<5.
$$

The four nonconstant Fourier modes on five letters span the centred space, giving affine independence. The cyclic shift fixes only the origin. Orthogonality gives $S=\operatorname{diag}(1,1,H,H)/(2+2H)$. At $H=1$ all distinct pairwise dot products equal $-1/2$, giving the regular 4-simplex.

| Equal charges | $0<H\le1$ | $H\ge1$ | Corner exponent |
|---|---|---|---|
| Disphenoid | $2/H-1$ | $H$ | 1 |
| Cyclic 4-simplex | $2/H$ | $2H$ | 2 |

The entries are physical thresholds. There is a unique local minimum exactly **above** the threshold. The corner occurs where the least-curved subspace switches and every eigenvalue equals $1/D$. The trace bound becomes sharp as an infimum there.

### L3. Can equality hide a degenerate minimum?

At equality rescale the common radius to one. Along a least-curved coordinate let $u$ be the vertex projection. Its first and third moments vanish and its second moment is $1/s$. Its fourth is $1/s^2$ for the signs and $3/(2s^2)$ for a cyclic plane, since the first four nonzero harmonics average to zero. Expanding the average of $(1-2ux+x^2)^{1-s/2}$ gives zero quadratic term and respective fourth derivatives

$$
-2(s-2)(s-1)(s+4)/s,\qquad -3(s-2)^2(s+4)/(2s).
$$

Both are negative. It remains to exclude another minimum away from the centre.

### L4. Why compare barycentric chords?

For any affinely independent simplex, interior barycentrics determine $x$. Write

$$
r=1-2/s,\qquad M=(\sum_i q_i^{1-r}\mu_i^r)^{1/r},\qquad
J_0=\sum_i\mu_i|a_i|^2-|x|^2.
$$

On a straight barycentric chord of velocity $\xi$, put $w=\sum_i\xi_i v_i$. At equilibrium $q_i^{1-r}\mu_i^r$ is proportional to $\mu_i R_i$. Differentiation gives $M'/M=J_0'/J_0$ and

$$
J_0(\log(M/J_0))''=2|w|^2-(1-r)w^TS^{-1}w.
$$

Indeed $J_0'=\sum R_i\xi_i$, and $\xi_i-\mu_i J_0'/J_0=\mu_i v_i^T S^{-1}w/R_i$. Both vectors map to $w$ under the columns $v_i$ and have zero $R$-weighted sum, which gives uniqueness since the kernel is spanned by $\mu$. Squaring with weights $R_i/\mu_i$ gives the identity. At a minimum $S\succeq I/s$, so this expression is nonnegative.

### L5. What rules out every competing image?

At any point give $\xi_i/\mu_i$ probabilities proportional to $q_i^{1-r}\mu_i^r$. Let $m$ be the mean, $Y$ the centred variable and $V,B,C$ its second through fourth moments. On a nonconstant chord $V>0$. For an increment $u$ we have

$$
M(u)/M(0)=(1+mu)\left(\mathbb E[(1+Yu/(1+mu))^r]\right)^{1/r}.
$$

Expanding to fourth order gives

$$
\begin{aligned}
\frac{M^{(4)}}{(r-1)M}
&=12Vm^2+8(2-r)mB+(2-r)(3-r)C-3(1-r)^2V^2\\
&=12V\left(m+\frac{(2-r)B}{3V}\right)^2+(1+r)(3-2r)V^2\\
&\quad +(2-r)(3-r)\mathbb E[(Y^2-V-BY/V)^2]
+\frac{(1+r)(2-r)B^2}{3V}>0 .
\end{aligned}
$$

Hence $M^{(4)}<0$. A minimum and a distinct symmetry image would have the same $M/J_0=c$. Along their chord $M-cJ_0$ would have zero slope and nonnegative second derivative at both ends. Its second derivative is strictly concave since $J_0$ is quadratic, hence positive inside. Integrating contradicts the equal slopes. This proves the symmetry claim and completes both thresholds.

## LPI-95 · What the five lenses separated

### U-1 · Resonance thresholds

The charge stencil covers $1/10,1/4,1/2,1,2,4,10$ with certified half-width $2^{-41}$ and the separate limit at zero. At the trace boundary $\alpha=D-2$, only isotropy can even give a semidefinite Hessian. The two signs of $H-1$ exchange the obstructing subspaces. For every tested prime the integer stencil uses every step $3,\ldots,p$ plus $p+2,2p-1,p^2-2,p^2-1,p^2,p^2+1$, at heights 1, 2 and 3. The certificate stores each residue. The transition at $p^2$ tests the quantifier that a short initial row would miss.

### U-2 · Logarithmic or dual calculation

In P1 the raw Hessian trace is $\alpha^2\sum q_iR_i^{-s/2}$. After subtracting total charge and dividing by $\alpha$, the limit is $-\sum q_i\log|z-a_i|$, harmonic away from poles. Its simple critical points are saddles. The varying-site quartic keeps the mixed linear term at exactly the scale at which the harmonic numerator is small. In P2 the positive harmonic dual admits 552 as far as the displayed vector can tell. Half-disk rounding recovers the lost integrality. In P5 the shifted polynomial for the first digit and the full rational polynomial for $\Delta$ have different Newton polygons. The first polynomial's constant at 17, step 10 has order one. The actual constant has order four. A digit polynomial lifted naively to characteristic zero misses this.

### U-3 · Mode and basis decomposition

P6 separates the two sign modes and the axial mode in three dimensions, then the two conjugate frequency pairs in four. The two planes exchange under $H\leftrightarrow1/H$ up to scale and a relabelling $j\mapsto2j$ in the cyclic orbit. This symmetry forces the reciprocal 4D branches. The unequal multiplicities in 3D prevent the same symmetry. P5 instead uses the binomial basis for modular reduction and ordinary powers about $m=-1$ for valuations. At seven only step 4 has every shifted coefficient zero modulo 7. At steps 5 and 6 the shifted nonconstant residues are 3 and 4. The exceptional zero at $X=0$ is simple there.

### U-4 · What one exceptional row reveals

At 17, step 10 the lower edge of the actual difference has slope $-3$. This is the only height transition among the eleven exceptions. At $h=3$ the two terms of order four have units 9 and 5. There is no extra cancellation. At 7, step 4 the units at $h=1$ are 3 and 3. P4's full line is another isolated equality. Freezing code size before puncturing mistakes a sharp small example for an asymptotic obstruction. P3's easy bound also overcounts incompatible worst cases at successive sizes. Exact residual search removes that loss.

### U-5 · Opposite outcomes and Law 5

| Comparison | Verdict | Bare calculation and limit |
|---|---|---|
| P1 ↔ P6 equilibrium and Hessian | EXACT_ISOMORPHISM | Same normalised derivative formula in each dimension. The simplex uniqueness step separately requires affine independence. |
| P2 ↔ #135 scalar disk | EXACT_ISOMORPHISM | Power sums after pairing and the Newton recursion agree exactly. The lower bound never assumes pairing. |
| P5 ↔ the carry polynomial in #129 | EXACT_ISOMORPHISM | Same first digit on unit factorials under $X=m+1$. The full valuation uses the original polynomial. |
| P4 ↔ #139 trifference | EXACT_ISOMORPHISM | Same weighted projection collision row at $\rho=1/3$. Conditioning on size removes the three-word equality. |
| P1 ↔ P2 planar moments | STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION | Both use complex powers. The first varies sites and derivatives. Equal integer multiplicities in the second forbid a continuous substitution. |
| P3 ↔ P4 deletion | STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION | Both recurse on finite cardinality. Puncturing preserves the surviving triples, whereas a reset returns to a restricted range and loses labels. No shared sharp recurrence follows. |
| A prime lift predicted by the simplex corner | REJECTED_VOCAB_SMUGGLING | An exchange of real eigenspaces supplies no residue or height condition. |

The negative controls are the squarefree fixed rows, the quartic at the threshold, and the $p^2$ height failure. Their positive counterparts are varying vertices, the two strict Hessian regions and the first-prefix hits. These controls decide different quantifiers.

## Process and dependency audit

I first separated a fixed object from an exponent-dependent family and first-digit vanishing from exact order. This changed which tests were worth running. The sibling already had the weighted family. Keeping all weights equal gave a new test whose integer examples can be checked without the search. I searched reflection-symmetric shapes numerically using the force and Hessian anisotropy, rounded the vertices and refined the two independent centres. The isolated verifier checks only integers and rational intervals. In the reset enumeration I normalised the unordered edge masks before orbit deletion. Without that ordering the orbit need not remove its own representative.

The analytical steps are the fixed-point, compactness, implicit-function and chord arguments, the half-disk minimum principle and root count, the modular reduction, and the projection and routing proofs. The program checks the finite witnesses, polynomial signs and identities, all small-code rows and all tree cases. For the curvature audit the cleared degrees in $r$, in each of $H,t$, and in $s$ are at most 2, 2 and 4 respectively. The higher-degree circular calculation has its own bound above. No finite grid alone supplies an unbounded quantifier. No Lean declaration is claimed.

Run the standalone verifier locally in all three modes.

~~~sh
python3 -I -B verify_pilot2_emergence_d2.py
python3 -I -O -B verify_pilot2_emergence_d2.py
python3 -I -B -W error verify_pilot2_emergence_d2.py
~~~

The certificate SHA-256 is 5f25ac9e5a5ebd0a79834c402f6b74de4d24c4746770aec87a8064520a996df4. The public subset carries five shared mathematical fields and a distinct certificate. P2 and P3 remain here to avoid duplicating the companion studies. The general all-positive weighted proof is credited to #137. No stronger statement about fixed multiple logarithmic roots, the scalar optimum, higher differences, arbitrary reset alphabets or sharp fourth moments is needed for the conclusions.

<!-- SOP27-BEDROCK: STOP -->
