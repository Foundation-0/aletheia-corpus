# Strike 8 Round 2 | Adversarial report and proof specification

## Decision

The proposed classical rank separation depends entirely on normalization. Every positive rational matrix is a sum of two positive symmetric matrices with independent positive row scalings. With stochastic components and common convex weights, the examples below have **exact rank three**. Keep both statements and give the ranks different names.

The other major correction concerns the sign of a lifted cycle. For gap $d>0$ on a simple $k$-cycle, the exact uniform guarantee is $q^d\ge 2^{k-1}-1$, including equality. The factor $2^k$ remains optimal when the gap is unrestricted. Strict row comparisons have a separate threshold.

| Attack | Verdict | Claim ready for review |
|---|---|---|
| 1 | SHARPENED | Two-sided union support, exact overlap factors, sparse preference tie |
| 2 | CONFIRMED and SHARPENED | A common cycle basis suffices. Shared-edge ranks and maximal intersections are explicit |
| 3 | KILLED for free gauges, NEW THEOREM for convex mixtures | Free rank at most two, stochastic rank exactly three on positive examples of orders three and four |
| 4 | NEW THEOREM | Three rational roots on five edges. Three affine and six quadratic flips on three edges |
| 5 | SHARPENED | Sharp sign threshold, fixed-gap infimum and base-two failure |
| 6 | SHARPENED | Local N1 results on N0 foundations. No N2 claim or categorical functor claim |

“New theorem” here records a result added to the Round 1 package. It carries no priority claim. The verifier checks finite certificates and stress cases. The arguments below supply the universal quantifiers.

## Conventions and common reductions

Use $\mathbb Q_{\ge0}$ with zero, or max-plus with an adjoined bottom. The positive or finite parts alone lack an additive identity. A reversible matrix on a symmetric support has $D_i A_{ij}=D_j A_{ji}$ for positive $D$, or $\phi_i+A_{ij}=\phi_j+A_{ji}$ in additive notation. On a spanning forest, propagate $D$ by edge ratios or $\phi$ by $W_{ij}=A_{ij}-A_{ji}$. Each fundamental cycle tests precisely the remaining edge. A positive product ratio different from one detects failure of detailed balance. A strict triangle of row preferences also precludes any positive row weighting with zero additive curl, by summing its three weighted strict inequalities. Keep these two conclusions distinct.

Take simple cycles for the sharpness and dimension statements, with forward edge $a$ going from $a$ to $a+1$ modulo $k$. On a common finite support put $x_a=\sigma_a+\alpha_a$, $y_a=\sigma_a+\alpha_{a+1}$ as in Round 1. They have equal sums. Conversely choose $\alpha_0=0$, set $\alpha_{a+1}=\alpha_a+y_a-x_a$, then $\sigma_a=x_a-\alpha_a$. Closure follows from the sum identity. The full kernel of the map is the common shift $(c,-c)$. This realizes every balanced list pair by taking the first kernel zero in additive notation and the second with symmetric scores $\sigma$ and gauge $-\alpha$.

A useful multiplicative realization works without logarithms. Given positive forward and reverse entries $f_i,r_i$ with equal products, set $D_0=1$, $D_{i+1}=D_i f_i/r_i$, $B_{i,i+1}=B_{i+1,i}=D_i f_i$. Fill other off-diagonals with arbitrary small positive symmetric entries. For a sufficiently large common $H$, put $B_{ii}=HD_i-\sum_{j\ne i}B_{ij}$. Row normalization gives exactly $f_i/H,r_i/H$ on that cycle. Use the same $H$ for all terms to preserve mixture parameters.

## 1. GB-1 on sparse supports

**Minimal condition.** On every traversed edge in each orientation, at least one of the two *active* summands must be finite. For reversible summands with finite gauges and finite shift, support is symmetric within each kernel. The two kernels can have different supports. Equivalently the undirected cycle lies in their union. For arbitrary directed summands test both directions independently. If the forward product alone vanishes the ratio is zero, if the denominator vanishes it is undefined as a finite ratio, and simultaneous vanishing gives $0/0$. No finite two-sided strict comparison survives these cases.

For a directed edge with finite maximum $m$, factor its ordinary sum into $q^m h$. Here $h=1$ on a singleton and $h=1+q^{-g}$ on an overlap, where $g$ is the absolute gap after the shift. With $F,R$ denoting the two oriented edge lists, set $\Delta=\sum_F m-\sum_R m$. Then

$$
\mathcal R=q^\Delta\frac{\prod_F h}{\prod_R h}.
$$

For symmetric supports with $b>0$ overlaps, the quotient of corrections lies strictly between $2^{-b}$ and $2^b$ since each overlap contributes in $(1,2]$ on both sides. At $b=0$ the correction is exactly one. Thus the original strict $2^{\pm k}$ sandwich holds for $k>0$ even at $b=0$. With unrelated directed supports only weak endpoint bounds follow in general, since one whole side may be singletons and the other ties. If every overlap gap is at least $g_0$, replace 2 by $1+q^{-g_0}$, or retain the actual products. The degree at infinity of a quotient of positive Laurent polynomials is the difference of leading exponents. Equal maxima change coefficients only.

**Certificate.** In forward order take $(0,\bot),(\bot,1),(0,2)$ and backward on those same edges $(0,\bot),(\bot,3),(0,-1)$. The first kernel has exponent zero where present. The second kernel has offsets $(0,1,3)$ and edge scores $0,-1$ on edges 1 and 2. Both maxima sum to 3. At base two the ratio is $5/6$. The verifier covers all $3^3$ union masks at three bases.

**All weights on sparse supports.** Let $I$ be the overlap and $J$ the edges supplied by the second kernel alone. Relative to the first gauge, the additive discrepancy is
$$
E+\sum_{a\in I}[(\lambda+x_a)_+-(\lambda+y_a)_+],\qquad
E=\sum_{a\in J}(\alpha_a-\alpha_{a+1}).
$$
Indeed first-gauge differences telescope even where its edge score is absent. The multiplicative expression has prefactor $q^E$ and only the overlap factors. All weights balance exactly when $E=0$ and the two overlap multisets coincide. Inspect the far left tail and then the jumps, or the constant term and the linear factors. Compact support in the shift can fail on sparse cycles. The dense inverse and area law require their own hypotheses.

**Strict preferences.** With margin at least one, the better ordinary entry exceeds $q^m$ if both winning terms are finite, while the worse is at most $2q^{m-1}$. This proves the dense lift for $q\ge2$. At equality in the base, a sparse tie requires a singleton winner, unit margin and two tied losing terms. An absent loser is harmless. The forward pairs $(-1,\bot),(\bot,-1),(-3,-1)$ and reverse pairs $(-2,\bot),(\bot,-2),(-2,-2)$ give a strict tropical triangle and precisely this tie in row zero. Each support is a tree. Base $q>2$ suffices without exceptions. Even in the dense case bases below two can fail. Use first forward $(-1,-4,-1)$ and reverse $(-2,-2,-2)$, second forward $(-N,-1,-1)$ and reverse $(-2,2-N,-2)$ for large $N\ge4$. Row zero compares $q^{-1}+q^{-N}$ with $2q^{-2}$.

**Normalization trap.** Exponentiate the already gauged entries and add. Renormalizing each summand separately can reverse a comparison. With diagonal exponents zero, take first forward $(-1,-4,-1)$, reverse $(-2,-2,-2)$, second forward $(0,0,-5)$, reverse $(-2,-2,-1)$. The sums agree within each kernel, each row maximum is zero, and every tropical preference is strict. At base two the sum of separately normalized kernels has row-two forward-minus-previous margin $-8/287$ before averaging.

**Domain.** For rational exponents with denominator dividing $L$, choose base $q=b^L$ with rational $b>1$ and use integer exponents multiplied by $L$ at base $b$. Arbitrary rational bases need not give rational powers. Likewise $\log_2 3$ is irrational by unique factorization. Drop the unrestricted rational logarithm bijection. Use powers in the chosen lattice or state separate rational multiset criteria.

## 2. GB-2 and intersecting cycles

The dense tropical identity for all rational shifts is equivalent to equality of multisets. At each knot the change in slope counts its signed multiplicity. A rational centered second difference with radius smaller than the nearest other knot extracts that multiplicity times the radius. Conversely permutation gives equality term by term after reordering. On the ordinary side equality for all positive rational $t$ implies the polynomial identity $\prod(1+tX_i)=\prod(1+tY_i)$. Evaluate at $-1/X_i$, match, cancel, and iterate. Injectivity of powers connects the two statements on encoded data. For the Round 1 R/S pair the exponents give $(0,-1,1)$ and $(1,0,-1)$. For P/Q the ordinary forward factors use $X=(7/2,5/24,3/2)$ and $Y=(15/8,1/2,7/6)$. At $t=1$ the ratio is $435/299$ and the quotient of products of $\max(1,X_i)$ and $\max(1,Y_i)$ is $12/5$. These latter data need no rational logarithm.

On a single cycle choose $x$ freely and impose $x_i=y_{\pi(i)}$. The inverse above adds one parameter. This gives dimension $k+1$ in $2k$ raw coordinates, or $k$ modulo common shift. Distinct $x_i$ force a unique matching, proving pairwise incomparability. The components overlap, so “strata” must not imply disjointness. Rotation acts by conjugation. The verified counts for $k=3,4,5$ are $6,24,120$ with $4,10,28$ orbits. For three edges the four alternatives are constant $\alpha$, constant $\sigma$, constant $\sigma_i+\alpha_i+\alpha_{i+1}$, or a cyclic placement of $\alpha_0=\alpha_1,\ \sigma_1=\sigma_2$. These translate directly to the products of [SimplexCurl, PR 21](https://github.com/Foundation-0/quotient-lp-bounds/pull/21).

**Two cycles.** Orient both through $0\to1$ first. Use vertex lists $(0,1,2)$ and $(0,1,3)$ or $(0,1,2,3)$ and $(0,1,4,5)$. There is one $\alpha$ per vertex and one $\sigma$ per undirected edge. The outer circuit is the signed difference of these two basis cycles, so the shared edge cancels. At any common parameter, balance on both implies global balance, by the forest argument. The required quantifier is simultaneous balance, including the case where both cycles balance for every parameter. Testing different single weights gives no such conclusion.

| Graph | Raw variables | Both fix position 0 | Other pairs | Distinct intersections | Maximal |
|---|---:|---:|---:|---:|---:|
| Diamond | 9 | 4 of rank 3, dimension 6 | 32 of rank 4, dimension 5 | 36 | 20 |
| Domino | 13 | 36 of rank 5, dimension 8 | 540 of rank 6, dimension 7 | 576 | 360 |

Subtract one from each dimension after removing the common shift. To prove the rank formula, any shared equation lies on $(\alpha_0,\alpha_1,\sigma_0)$ alone. Independent constant shifts of all vertex variables or all edge variables preserve every matching, so the only possible common equation is $\alpha_0-\alpha_1=0$. It is forced exactly when $\pi(0)=0$, by freedom of the single-cycle $x$ list. Thus the rank is $2(k-1)-[\,\pi(0)=\tau(0)=0\,]$. The verifier computes every canonical rational row space and checks distinctness.

If exactly one fixes 0, then $x_0=y_0$ on both. Swap the two matches involving position 0 in the other permutation to make it fix 0 as well. This proves containment in a larger intersection. Both-fixed spaces are maximal by dimension. When neither fixes 0, choose distinct entries on each cycle with common $x_0=0,y_0=1$, assigning the remaining values freely subject to the matchings. The inverses glue and each matching is unique. This proves maximality and explains the counts $2^2+4^2$ and $6^2+18^2$.

**Witnesses with different unique permutations.** Use $x=(0,1,\ldots,k-1)$ on both. Use $y=(1,2,\ldots,k-1,0)$ on the first and $y=(1,0,2,\ldots,k-1)$ on the second. Both give $\alpha_0=0,\alpha_1=1,\sigma_0=0$. For the domino the vertex vector is $(0,1,2,3,0,0)$ and the edge vector in first-cycle then unshared-second order is $(0,0,0,0,0,2,3)$. For the diamond these are $(0,1,2,0)$ and $(0,0,0,0,2)$. The outer multisets agree. Altering the second cycle's edge 1 score by one breaks that check.

## 3. Classical rank and the normalization boundary

### Independent diagonal gauges | proposed lower bound KILLED

Define free rank by $M=\sum_r D_r^{-1} B_r$ with arbitrary positive diagonal $D_r$ and symmetric entrywise positive $B_r$. For nonempty finite $M>0$, choose a rational $h>1$ larger than every $M_{ij}/M_{ji}$. Use $u_i=h^i,v_i=h^{-i}$ as the row multipliers. For $i<j$ solve
$$
 B_{ij}=\frac{M_{ij}v_j-v_iM_{ji}}{u_iv_j-v_iu_j},\qquad
 C_{ij}=\frac{u_iM_{ji}-M_{ij}u_j}{u_iv_j-v_iu_j}.
$$
The target ratio lies strictly between $u_i/u_j$ and $v_i/v_j$, so both solutions are positive. Reflect them and take diagonal entries $M_{ii}/(2u_i),M_{ii}/(2v_i)$. Then $u_iB_{ij}+v_iC_{ij}=M_{ij}$ with no shift anywhere. This is an exact rational solution of every edge feasibility problem. Rank is one precisely under detailed balance and two otherwise. For nonnegative summands, symmetric support is necessary and sufficient for rank at most two, by setting absent pairs to zero and bounding only present ratios. A one-sided zero cannot be represented with any number of positive gauges.

### Stochastic convex rank | NEW THEOREM

Define convex rank for stochastic $M$ using $\sum_r w_r P_r$, where $w_r\ge0$, $\sum w_r=1$ are scalars independent of the row and each $P_r$ is nonnegative stochastic and reversible with a strictly positive balancing vector. If $D_r$ literally equals the row sums and no coefficients appear, the unweighted sum has row sum $m$. Compare $2M$ to two such components or use the average convention. Varying $m$ in the unweighted formula changes the target row sum.

Here is a strictly positive rational witness for convex rank **exactly three**.
$$
M_3=\frac1{30000}\begin{pmatrix}
10099&18001&1900\\
1900&10099&18001\\
18001&1900&10099
\end{pmatrix}.
$$
For $M_4$, use the same upper block with diagonal 9988, append column entries 111 and append row $(300,300,300,29100)$, all with the same denominator.

**Short obstruction certificate.** In a two-term mixture name the heavier component $P$ with weight $w\ge1/2$. On any cycle there is a forward edge $i\to j$ with $P_{ij}\le P_{ji}$, since otherwise the products contradict detailed balance. Equivalently choose a source of maximal balancing weight on the cycle. On that edge
$$
M_{ij}-M_{ji}=w(P_{ij}-P_{ji})+(1-w)(Q_{ij}-Q_{ji})
\le 1-w\le 1/2.
$$
All three forward differences on $0\to1\to2\to0$ are $16101/30000=5367/10000>1/2$. This refutes even nonnegative summands and arbitrary convex weights. For the selected edge let $a,b$ be the two balancing weights, $p,r$ the heavier component's entries, and $u,v$ the other component's entries. The ten-line scalar certificate below passed Lean 4.36.0 and 4.37.1. The source in `receipts/HeavyEdge.lean` also prints its axioms, which were `propext`, `Classical.choice` and `Quot.sound`. Selection of the component and edge, and the full matrix theorem, remain Round 3 obligations.

```lean
import Init
theorem heavyEdge (a b p r u v w : Rat) (hb : 0 < b) (ha : b ≤ a)
    (hp : 0 ≤ p) (db : a*p = b*r) (hu : u ≤ 1) (hv : 0 ≤ v)
    (hw : 1/2 ≤ w) (hw' : w ≤ 1) :
    w*(p-r) + (1-w)*(u-v) ≠ 16101/30000 := by
  have h := Rat.mul_le_mul_of_nonneg_right ha hp
  have hr := Rat.le_of_mul_le_mul_left (db ▸ h : b*p ≤ b*r) hb
  have h₁ := Rat.mul_le_mul_of_nonneg_left (show p-r ≤ 0 by grind) (show 0 ≤ w by grind)
  have h₂ := Rat.mul_le_mul_of_nonneg_left (show u-v ≤ 1 by grind) (show 0 ≤ 1-w by grind)
  grind
```

**Upper certificate.** Choose symmetric scores with row sums $(100,1000,10000)$, adding 100 for the fourth vertex. All off-diagonals are one except $B_{01}=B_{10}=90$ and $B_{12}=B_{21}=900$. Complete the diagonal by subtraction. All entries are strictly positive. Average its row normalization over the three cyclic relabelings of the first three vertices, fixing the fourth. This gives exactly the displayed matrices. The verifier also gives free rank two for both, since the triangle is unbalanced. It additionally tests 729 positive triangles and two nearly singular examples with entries $10^{-30}$.

The normalized tropical target class has nonpositive entries and zero diagonal. A positive stochastic table cannot literally satisfy those hypotheses. The valid separation is between the respective universal statements on their own domains. With arbitrary tropical gauges the same numerical $M_3,M_4$ can also be reconstructed, by the formula in Section 6.

## 4. GB-3 signs, areas and sharpness

For two reversible kernels on a cycle, factor out the first kernel's positive cycle product. The remaining ordinary difference is
$$
P(t)=\prod(1+tX_i)-\prod(1+tY_i),\qquad \prod X_i=\prod Y_i.
$$
Its constant and top terms cancel. Unless identically zero, $P/t$ has degree at most $k-2$. This bounds distinct positive roots and hence flips. The statements about flips count alternations of nonzero signs in parameter order. Rational sign samples are exact certificates. When roots are specified below, they are rational and simple.

**Five edges.** Take
$$
X=(4/3,5/3,9/2,2/5,1/4),\qquad
Y=(5/2,4,3/4,3/5,2/9).
$$
Both products are one. The exact identity is
$$
P(t)=-\frac7{90}t(t-1/2)(t-1)(t-2).
$$
At $t=1/4,3/4,3/2,3$ the values are $49/7680,-7/1536,7/240,-7/6$. Use unit entries for the first kernel and the stated forward and reverse lists for the second. The realization above works with common $H=32$. A separate integer-exponent witness $x=(0,3,3,7,7)$, $y=(1,1,5,5,8)$ at $q=3$ gives ratios $2758521/3330625,38125/35301,35301/38125,3330625/2758521$ in order $\lambda=-7,-5,-3,-1$.

**Repair of the four-edge argument.** The original $q=4$ discriminant $37547857670400$ lies strictly between $6127630^2$ and $6127631^2$. Positive discriminant alone would not give rational tests. Use instead
$$
X=(3/2,4,2/3,1/4),\quad Y=(5/2,3,2/5,1/3),\quad
P(t)=\frac{11}{60}t(t-1/2)(t-2).
$$
This refutes two distinct positive rational tests on a square. The original tropical square samples are correct. The tropical all-shifts test cannot be replaced by any fixed finite number of arbitrary shifts, since all can be placed in the zero tails.

**Every length.** Put knots $0,1,3,\ldots,2k-3,2k-2$ in ascending order, starting at index zero. Use the even-indexed values for $x$, odd for $y$, endpoints once and all interiors twice. Both lists have length $k$. Scan $z=-\lambda$ from the right in $\sum(x_i-z)_+-\sum(y_i-z)_+$. The endpoint starts a unit slope in scan direction, every interior changes the slope by two in alternating directions, and the final unit interval returns the height to zero. This proves equal sums and alternating heights $(-1)^{i+1}$ at interior indices $i$. At $q=2^k$ the original sandwich gives $k-1$ alternating ordinary signs at rational parameters. Hence the real positive root bound is sharp for every $k$ by continuity. The rational statement for general $k$ is the sign sequence and the sufficiency of $k-1$ tests. We do not infer rational roots from sign changes. Explicit sharp rational root counts are supplied for $k=3,4,5$.

The tropical alternation bound is also $k-2$. If there are $b$ alternating nonzero samples, prepend and append zero tails. On successive intervals some linear piece has the required nonzero slope sign. These $b+1$ alternating integer slopes, starting and ending at zero outside, cost total variation at least $2(b+1)$. There are only $2k$ unit jumps counting multiplicity.

**Three stochastic reversible kernels on a triangle.** Use $U=(2,4,5),V=(10,2,2)$, both of product 40. Kernel A uses $(U,V)$, B uses $(V,U)$ and C uses two all-one lists. Use $H=32$ and the symmetric completion above. Along the affine simplex path $((1-s)/2,s/2,1/2)$, multiply every entry by 64. The oriented lists become $(1-s)a+sb$ and $(1-s)b+sa$, with $a=(3,5,6),b=(11,3,3)$. The scaled product difference is
$$
3(4s-1)(2s-1)(4s-3).
$$
The interior roots are $1/4,1/2,3/4$, with signs $-,+,-,+$ at the odd eighths. Any affine path has degree at most three, so this is optimal. A segment between two pure reversible endpoints already spends two zeros at its ends and has at most one interior flip. For quadratic weights compose with $s=4u(1-u)$, giving six flips, the degree-six maximum. Rational probes $0,1/10,1/5,1/2,4/5,9/10,1$ alternate. Without a degree or path restriction repeated traversal has no finite bound.

**Area.** For balanced dense lists the discrepancy vanishes outside the open knot interval, including endpoints. Its support as a closed set is contained in the closed interval. On a grid containing all knots, the trapezoid sum for a single hinge up to the right endpoint $B$ is $(B+x)^2/2$ by telescoping squares. Subtracting gives
$$
\operatorname{area}=\tfrac12\sum(x_i^2-y_i^2)=\sum\sigma_i(\alpha_i-\alpha_{i+1}).
$$
Define this orientation explicitly. The usual forward increments of $\alpha$ have the opposite sign. A nonzero continuous piecewise-linear function of zero area takes both signs. For $k=3$ the variation budget above is saturated by one alternation. An intervening flat zero interval would split the middle signed slope into two segments with an extra return to zero, requiring two more units of variation. Thus the crossing is isolated. At $k=4$, $x=(0,2,5,5)$, $y=(1,1,4,6)$ have equal sums and squares, signs $-1,+1$ at $-5,-1$, and vanish throughout $[-4,-2]$. Drop isolated crossing in general. Round 1's triangle $x=(0,3,3),y=(1,1,4)$ retains its $24/25,1,25/24$ at $-3,-2,-1$ and $17/18,18/17$ at $-4,0$ despite zero tropical tails. For any incompatible dense ordinary pair, the finite root bound already gives a cofinite obstruction on positive parameters.

## 5. GB-1 optimal constants and the exact sign threshold

**Explicit failure.** At shift zero take $\alpha=(0,2,-1)$, $\sigma=(3,1,0)$, giving $x=(3,3,-1)$, $y=(5,0,0)$. Then $d=\Delta=1$ and
$$
\mathcal R=\frac{(1+q^3)^2(1+q^{-1})}{4(1+q^5)},\qquad
\mathcal R(2)=81/88,\quad\mathcal R(3)=196/183.
$$
This concerns the aggregate gap. A strict tropical triangle of unit row margins has gap at least three.

**Unrestricted gap.** For any fixed base and $k\ge3$ set $x=(N,\ldots,N,-(k-1)N)$ and $y=0$. The correction tends to $2^{-k}$ through larger values. Swapping the lists proves the upper constant as well. If all gaps must be at least $g$, use $y=(g,\ldots,g)$ and $x=(N,\ldots,N,kg-(k-1)N)$ for large $N$. This proves optimality of $(1+q^{-g})^{-k}$ under that common minimum gap, with $g$ in the exponent lattice.

**Fixed gap theorem.** For $k\ge3$, integer data, any fixed positive integer $d$ and rational $q>1$, all cycles of discrepancy $d$ have $\mathcal R>1$ if and only if
$$
q^d\ge 2^{k-1}-1.
$$
Reverse orientations for the negative case. This is a worst-case guarantee, without a monotonicity claim for any individual ratio. In particular the optimal integer base for $(k,d)=(3,1)$ is 3. The proof below uses only ordered arithmetic for sufficiency.

Absorb the shift into both lists. Write $h(z)=1+q^{-z}$ for $z\ge0$ and $H(v)=\prod h(|v_i|)$. The correction is $H(x)/H(y)$. Let $P,N$ be the sums of the positive and absolute negative parts of $y$. The corresponding sums for $x$ are $P+d,N+d$ by conservation. Since $h(a)h(b)\le2h(a+b)$, merging by sign gives
$$H(y)\le2^{k-2}(1+A)(1+B),\qquad A=q^{-P},\quad B=q^{-N}.$$
If one sign is absent, its displayed factor is 2.

Partition $|x|$ into two nonempty groups by sign, putting any zeros in either. In each group reduce coordinates without going below zero until its sum is $d$. Let $U,V$ be the products of $h$ on these reduced groups. In the expansion of the first original product every nonconstant subset term is at least $A$ times its reduced counterpart, because the total removed was $P$. The other group uses $B$. Thus
$$
\frac{H(x)}{H(y)}\ge
\frac{[1+A(U-1)][1+B(V-1)]}{2^{k-2}(1+A)(1+B)}.
$$
The right side is a weighted average of the four corner values
$$
2^{2-k},\qquad U/2^{k-1},\qquad V/2^{k-1},\qquad UV/2^k.
$$
Indeed each factor interpolates between 1 and half the reduced product with weight $2A/(1+A)$ or $2B/(1+B)$. The last corner has strictly positive weight. Both $U,V$ are at least $h(d)$ by retaining the empty and full subsets. Also $q^dUV>2^k$ since $(1+q^{-z})^2\ge4q^{-z}$, strict for at least one positive reduced coordinate, and the reduced total is $2d$. Under the stated threshold each corner times $q^d$ is at least one and the last strictly exceeds one. This proves the strict conclusion including the boundary.

For necessity take
$$
x=(\underbrace{L,\ldots,L}_{k-1},-d),\qquad y=((k-1)L-d,0,\ldots,0)
$$
with $(k-1)L>d$. Then
$$
\mathcal R=\frac{q^d+1}{2^{k-1}}\frac{(1+q^{-L})^{k-1}}{1+q^{d-(k-1)L}}.
$$
The second factor approaches one. A finite choice below threshold is any large $L$ with $(2^{k-1}-1)q^{-L}<2^{k-1}/(q^d+1)-1$, by expanding the numerator. Such $L$ exists by $q^L\ge1+L(q-1)$.

**Exact infimum for integer data.** For $d=rn+s$ with $0\le s<n$ put $G_n(d)=h(r)^{n-s}h(r+1)^s$. Then
$$
\inf_{\Delta=d}\frac{\mathcal R}{q^d}
=\min\left\{\frac{h(d)}{2^{k-1}},\ \min_{1\le j<k}\frac{G_j(d)G_{k-j}(d)}{2^k}\right\}.
$$
For fixed integer sum, replacing a pair differing by at least two by a closer pair decreases its product of $h$ by direct expansion, giving $G_n$. Apply this to the last corner. The first alternative is approached by the necessity family, and the second is attained with $y=0$ and balanced positive and negative groups of total magnitude $d$ each. No strict inequality is claimed for this infimum.

**Sparse extension.** At least two missing overlaps give $\mathcal R/q^d\ge 2^{2-k}$ directly. With exactly one missing overlap and the first kernel alone there, $d$ is the difference of the positive-part sums on the remaining edges. With the second alone there, factor out the second gauge instead, exchanging kernels and negating relative exponents including the shift. In either case the numerator correction has a sign group of total $P+d$ against $P$ in the denominator. Its other sign group contributes at least one. In the denominator, merge the positive factors and bound all others by two, giving at most $2^{k-2}(1+A)$. The same one-group bound gives
$$
\mathcal R/q^d\ge
\frac{1+A(U-1)}{2^{k-2}(1+A)}
\ge \frac{h(d)}{2^{k-1}}.
$$
For strictness at the threshold, equality in the last bound needs $A=1$ and $U=h(d)<2$. Equality throughout would require no extra numerator coordinates, since each finite extra coordinate contributes strictly more than one. More explicitly if all $k-1$ coordinates belong to the positive group then $U>h(d)$ from proper nonempty subsets, and otherwise the discarded group contributes strictly more than one. Thus the union-support class has the same threshold and infimum. The integer sign argument also applies in cleared rational units.

## 6. Scope and prior art

### GB-4 and GB-5 corrections

**Tropical reconstruction.** For $i<j$ use $p_i=iH$, symmetric entries $S^+_{ij}=M_{ij}+p_i$, $S^-_{ij}=M_{ji}-p_j$, and diagonals $M_{ii}\pm p_i$. Subtract the respective row gauges $p_i,-p_i$. The competing entry from the wrong orientation is suppressed by $(j-i)H$. Exact reconstruction for these gauges holds precisely when $(j-i)H\ge |M_{ij}-M_{ji}|$ on each pair. This works for arbitrary finite $M$ with free gauges. For $M\le0$ and zero diagonal the gauges equal the row maxima. This improves the strict Round 1 bound and needs no maximum over an empty set. With missing edges one may omit symmetric pairs on both layers. Directed support with a one-way edge is impossible by support symmetry.

Dropping the diagonal hypothesis while only requiring zero row maxima is unsafe. A unique maximum at the successor of every vertex on a strict directed cycle forces every row-max-normalized component to attain that same maximum in every such row. Each would then have a strict preference cycle. For instance use zero on forward triangle edges and $-1$ elsewhere.

**Two fibers.** On vertices $u=(i,r)$ take the two blocks above, with gauges $\phi_u=\pm p_i$. For different layers use symmetric score
$$S_{uv}=\min(M_{ij}+\phi_u,M_{ji}+\phi_v)-1.$$
Then $A_{uv}=S_{uv}-\phi_u$ has exact skew gradient. The fiber maximum of $A$ is $M$, whereas that of $A_{uv}+\phi_u$ is symmetric. The latter adds only the source gauge. Round 1's code did this correctly despite its comment. For $M_{ij}=-((j-i)\bmod 4)$ all increasing triangles have skew sum 4, and $H=2$ suffices. All raw entries are nonpositive, so the raw table has no positive circuit.

[QuotientDichotomy, PR 22, Descent.lean](https://github.com/Foundation-0/quotient-lp-bounds/pull/22) defines feasibility by $p_y\le p_x+c$. To test skew use $c=-W$, $p=-\phi$, with both orientations. Its `gauge_iff` additionally requires projection and a lift from **each** source for adjusted costs $c+h_x-h_y$. Our quotient takes skew **after** a fiber maximum. Maximizing upstairs skew alone instead gives $\max_{v\mid j}\phi_v-\min_{u\mid i}\phi_u$, generally not even antisymmetric. Do not identify these operations or claim coverage of arbitrary cost relations, loops or parallel arcs. The valid connection is a potential obstruction for the resulting skew table.

**Preferences.** Off the diagonal, solve $C^0_{ij}=(M_{ji}-M_{ij})/(t_j-t_i)$ and $B^0_{ij}=M_{ij}-t_i C^0_{ij}$ for distinct positive rational $t_i$. Both are symmetric. Add a common $K$ greater than all negative parts and take $R$ larger than every off-diagonal row sum of $C$ and every such sum of $B$ divided by $t_i$. Complete diagonals to totals $t_iR,R$ respectively. The equal mixture $P$ satisfies
$$
2t_iR\,P_{ij}=M_{ij}+K(1+t_i)\qquad(i\ne j).
$$
This preserves ties and strict comparisons among other vertices. The skew of the rescaled matrix differs from that of $M$ by a gradient, giving equality of triangle curls and of the skew forms on zero-sum vectors after that rescaling. The diagonal is uncontrolled. Drop any claim of preserving rankings including self or of unchanged unscaled curl.

For one kernel the comparison graph on undirected edges must be acyclic, and a topological order assigns positive symmetric scores. On four vertices enumerating all $6!$ edge orders gives 426 distinct profiles. Independently all $6^4$ local orders give triangle-count histogram $(450,480,288,72,6)$. The verifier constructs all 1296 two-term solutions with scores $-1,-2,-3$ in local order, $t_i=i+1,K=10,R=60$. This avoids treating an unsuccessful dual search as proof of feasibility. The Round 1 simplex routine has a finite iteration cap and an uncertified negative return. Its counts are correct by this independent method.

### Law 4 audit

I used the local protocol's N0 for known results or repackaging, N1 for concrete local advances, and N2 only after priority review, preregistration and the protocol gates. The search covered the named traditions and targeted terms for sums of symmetrizable matrices, convex mixtures of reversible kernels, tropical symmetric decompositions, concordant ranking systems and univariate factorization. The following comparisons identify the overlap. Absence of a retrieved match does not establish priority.

* [Litvinov on Maslov dequantization](https://arxiv.org/abs/math/0507014), [Viro on dequantization](https://math.stonybrook.edu/~oleg/math/papers-html/dequant/dequant.html) and [Viro on patchworking](https://arxiv.org/abs/math/0611382) supply the change of operations and dominant-term background. Our positive product bounds require no patchworking theorem. The fixed-gap optimization uses conservation across the two lists.
* [Pistone and Rogantin on reversible chains](https://arxiv.org/abs/1007.4282) give the cycle-binomial setting. [McKee and Smyth on symmetrizable matrices](https://www.sciencedirect.com/science/article/pii/S0024379520301919) cover diagonal symmetrization. [Wolfer and Watanabe](https://arxiv.org/abs/2106.05669) use mixture coordinates in stationary edge measures. Averaging symmetric stationary flows and then normalizing differs from the scalar convex combination of transition matrices tested here.
* [Cuninghame-Green and Butkovič bibliography](https://web.mat.bham.ac.uk/P.Butkovic/max.html) and [Max-linear Systems](https://link.springer.com/book/10.1007/978-1-84996-299-5) situate the potential and dominance arguments. [Univariate tropical factorization, Theorem 2.5](https://www3.nd.edu/~cmnd/programs/mis2013/undergrad/Hast-MIS2013Notes.pdf) is closely related to recovering the signed slope jumps.
* [McGarvey and Debord, Handbook of Computational Social Choice, Chapter 4](https://procaccia.info/wp-content/uploads/2020/03/comsoc.pdf#page=104) concern majority tournaments and parity-constrained margins from voters. Here each vertex orders its neighbors. [Rank-based linkage I, Sections 3.2 and 3.3](https://compositionality.episciences.org/16966/pdf) is closer prior art for the single-kernel criterion and the distinction between triangle-free and acyclic rankings.
* [Symmetric nonnegative trifactorization](https://arxiv.org/abs/2106.14437) studies a symmetric target $BCB^\top$. [Sinkhorn scaling background](https://www.mat.uc.cl/~giommi/SMean_LLP_final.pdf#page=7) concerns rescaling one matrix. Neither definition counts sums of independently row-scaled symmetric tables. An [earlier question on sums of symmetrizable matrices](https://math.stackexchange.com/questions/1442220/properties-of-the-sum-of-two-symmetrizable-matrices) already poses closure under addition. The inverse construction and constrained rank witness are the local advances here.

| Claim family | N0 | N1 within this audit |
|---|---|---|
| Common framework and GB-1 | Detailed balance, cycle criterion, positive leading powers, sandwich, elementary preference bound, multiset equivalence, R/S and P/Q input examples | Sparse prefactor criterion and ties, normalization reversal, explicit $81/88$, optimal fixed-gap infimum and threshold |
| GB-2 | Linear inverse, permutation graphs, elementary dimension and rotation counting, triangle cases of PR 21 | Coupled rank rule, maximal component counts, different-matching witnesses |
| GB-3 | Hinge integration and moments, expansion into signed area, polynomial degree and cofinite nonvanishing | Specific flip and plateau certificates, sharp alternating family, tropical variation bound in this setting, rational square and pentagon, affine and quadratic maxima with realizations |
| GB-4 | Gradient and difference inequalities, symmetry after restoring scores | Two-layer reconstruction with sharp step for this formula, fiber example and limits, free rank theorem and convex rank-three certificates |
| GB-5 | Acyclic edge rankings, finite enumeration as a method, two-point interpolation | Explicit normalized symmetric construction for local profiles, rescaled curl statement, verified counts and examples as local certificates |
| Ancillary examples | Shared-gauge closure, Lipschitz envelope, planar averaging, parity, valuation, integer normal form, rotations and scalar square inequality | No broader transfer established |

**N2 is unclaimed throughout.** The inputs specify no category of morphisms, identity or composition law. Use “cycle obstruction” in the theorem titles. Commutativity and absence of additive cancellation alone do not prove the polynomial and max-plus equivalences. Keep the arithmetic examples of the last row separate. A Lipschitz bound does not certify a particular dual ray, a rotation product need not be a commutator, and scalar inequalities or finite parity checks do not prove general impossibility of a transfer. Omit `Law5Walls` from the core package.

## Round 3 | Zero-Mathlib Lean 4 specification

Target `Foundation-0/quotient-lp-bounds` under `certificates/grand_braid_tropical_gauge/`. Use a standalone `GrandBraid` namespace with `Init`, `Rat`, `Int`, `Nat`, `List`, `Fin` and `Option`. Pin the repository-compatible 4.36.0 or 4.37.1 toolchain. The manifest lists proof obligations. Only the scalar lemma in Section 3 was compiled here. Use proof terms or kernel reduction for fixed data. Only state the general results whose quantified arguments are proved.

### Definitions

* `Mat n := Fin n → Fin n → Rat`. Define `Symm`, `Stoch` (nonnegative entries and unit row sums), `DB` (existence of a strictly positive balancing vector), `skew`, `Curl` and `ZeroCurl` as in the equations above. `FreeTwo M` uses positive multipliers and two positive symmetric tables. `ConvexTwo M` uses two stochastic DB tables and a single $w\in[0,1]$. `ConvexThree` uses three scalar nonnegative weights summing to one. Define positivity entrywise.
* Use lists with equal length or vectors on `Fin k` with `0 < k` for cyclic successors. Define `hinge z := max 0 z`, `gap x y s` as the signed hinge sum, and `poly X Y t` as the difference of products. `Matches x y π` requires a permutation and $x_i=y_{\pi(i)}$. For lists use `List.Perm`. Encode sign alternation by increasing rational samples with successive products strictly negative.
* `Option Int` represents lifted exponents. `none` contributes zero mass, and the maximum of two absent entries is absent. Define `powZ q z` by natural powers and reciprocal on negative integers. Require $1<q$ before divisions. Finite rational tropical data without powers stay in `Rat`. Use nonempty lists or witnesses of attained row maxima. All matrix statements quantify over finite `n`, with a separate empty case if needed.

### Theorem manifest

| Module | Required contents and proof boundary |
|---|---|
| `CycleData.lean` | `sum_x_eq_sum_y`, `inverse_zero_gauge`, `inverse_unique_mod_shift` for positive length. `cycle_complete_iff_DB` for strictly positive matrices and `skew_exact_iff_zeroCurl` on complete matrices by fixing a base vertex. For sparse graphs use a supplied spanning tree with propagated potential and an equality for every chord, or prove the two concrete graph identities directly. |
| `TropicalMix.lean` | `gap_eq_hinges` for two finite symmetric score tables and gauges. `gap_zero_tails` under equal lengths and sums. `trapezoids_eq_area` for any ordered grid covering and containing every knot, using the square telescoping proof. `gap_all_iff_perm` via the finite difference at each distinct rational knot. Include the plateau and triangle examples. |
| `Tropicalization.lean` | `edge_mass_factor`, `union_ratio_factor` and `overlap_sandwich` for nonempty lists with matched support masks and both orientations covered. Split zero overlap. `sparse_all_iff_offset_zero_perm` with an explicit overlap list and residual offset. `dense_pref_lift` for integer margin at least one and $q\ge2$, `sparse_pref_lift` for $q>2$ or the explicit tie exclusion. Include the sparse tie and separate-normalization failure. |
| `SharpBound.lean` | `merge_h`, `reduce_group_bound` by list induction or subsets, `corner_interpolation`, `last_corner_strict`, `sign_of_pow_ge` for balanced integer lists of length $k\ge3$, $d>0$, $q^d+1\ge2^{k-1}$. Prove `failure_family` for any $L$ satisfying the two explicit inequalities of Section 5. For quantified existence derive such an $L$ by Bernoulli and rational numerator bounds. For the optimum use the two lower bounds combined by minimum, and separately certify the attaining list and finite approximants. |
| `Strata.lean` | `poly_all_iff_perm` on positive equal-length lists by coefficient identity and cancellation, then `pow_encoded_iff`. `triangle_four_cases` with the four explicit additive conditions. `matching_parameterization` and `distinct_entry_separator` giving $k$ free entries plus one constant. `diamond_outer` and `domino_outer` by cancellation, and both distinct-matching witnesses. For dimensions prove the shared equation lemma and count parameters, or provide row-operation and pivot certificates. A list of ranks alone is insufficient. |
| `ChiralityFlip.lean` | `poly_top_cancel` under equal products and `root_test_suffices` for $k-1$ distinct positive rational zeros, $k\ge3$, via a list-polynomial division lemma. Include the rational square, pentagon and affine triangle identities for **all** rational parameters, plus the stated sign probes, the common 32 completion and the quadratic probes. Prove the general alternating family by scanning the knot list. For generic upper bounds on rational sign alternations, use a separate algebraic lemma or restrict to degree and root counts. |
| `Universality.lean` | `max_pair_iff_step` for each $i<j$ and given gauges, `normalized_max_pair` for $M\le0$ with zero diagonal and all step inequalities, `fiber_max_eq` with the finite cross scores above, `source_restored_symm`, `K4_skew_four`. Include the two-sided support necessity. |
| `ClassicalRank.lean` | `two_by_two_positive` under strict ratio bracketing, `free_positive_two` for every positive matrix, `nonnegative_two_iff_symmetric_support` with nonnegative symmetric tables, `heavy_component_edge` on three distinct vertices, `convex_two_margin_le_half` for stochastic DB terms, and `convex_rank_three_3`, `convex_rank_three_4` each proving both `ConvexThree` and negation of `ConvexTwo`. Allow zero mixture weights in the lower bound. |
| `Preferences.lean` | `offdiag_interpolate`, `complete_diagonal`, `equal_mix_row_identity`, `preserve_other_order`, `rescaled_zero_sum_form`. Prove the existence of $K,R$ by finite upper bounds. Supply $K=10,R=60$ for the increasing four-triangle example. Keep the 1296-profile counts as external checks unless also proved by exhaustive kernel reduction with a completeness lemma. |
| `Audit.lean` | Enumerate public theorems and print their axioms. Check the compiled module and reject a deliberately admitted proof in an isolated negative test. |

For an entirely rational alternation lemma, use divided differences. At strictly increasing $t_0,\ldots,t_b$, the sum $\sum_i F(t_i)/\prod_{j\ne i}(t_i-t_j)$ vanishes for polynomials of degree below $b$, by comparing the degree-$b$ coefficient in Lagrange interpolation. For alternating nonzero samples every summand has the same strict sign. This proves the flip upper bounds over rationals without a real root theorem. Use $F=P/t$ on positive samples for two kernels. For the affine and quadratic paths use the actual product difference.

Exclude integrals over real intervals, unqualified degree limits, all-rational logarithms, arbitrary directed descent, generic isolated crossings, and any inference of a rational zero from a sign change. Do not turn the proposed theorem count into an acceptance test. Round 3 acceptance requires a clean build under `flock /tmp/aletheia_lean_build.lock`, `lake env leanchecker --fresh GrandBraid` returning zero, the axiom audit restricted to standard Lean axioms, no `sorry` or `native_decide`, and rejection of the planted bad proof. Round 2 made no repository writes or pull requests upstream.

## Reproduction and evidence

Round 1's original verifier replayed once with its reported stdout hash `8355851a59d3bb97077c44e2c08906bcc0ea2ed811a2138c985860e2a95e2a4b`. The independent Round 2 verifier uses integer and fraction arithmetic only. Attack 6 is a source comparison, not a numerical test. Run from this directory.

```bash
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
p="$HOME/.venvs/aletheia-gpu/bin/python3"
f=verify_strike8_round2_attacks.py
mkdir -p receipts
"$p" -I -B "$f" >receipts/IB.out 2>receipts/IB.err
"$p" -I -O -B "$f" >receipts/IOB.out 2>receipts/IOB.err
"$p" -I -B -W error "$f" >receipts/IBW.out 2>receipts/IBW.err
cmp receipts/IB.out receipts/IOB.out
cmp receipts/IB.out receipts/IBW.out
wc -c receipts/*.err
sha256sum receipts/*.out
```

All three exited zero, both byte comparisons passed, all stderr files were empty, and all nine planted faults were rejected. Stdout SHA-256 is `55ef05de06d13e1739e219a34a7646c9bda05a1cc27d1fae02ceffd340c14eda`. The arithmetic coverage includes 81 sparse cases, all 612 paired permutation systems, 733 free decompositions, 26,280 positive-gap comparisons in the bounded grid, explicit sign and rank certificates, and all 1296 four-vertex profiles.

