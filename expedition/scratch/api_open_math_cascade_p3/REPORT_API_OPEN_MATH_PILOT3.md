# Instrument 1 · Pilot 3 · Six exact frontier tests

16 December 2026 · H4 · Local discovery report

**N1** means an extension relative to the three supplied receipts and their companion arguments. **N0** means a replay or standard result. **OPEN** identifies a remaining target. No literature priority claim is made. The [certificate](PILOT3_EXACT_CERT.json) records rational witnesses, finite computations and algebraic checks. The proofs below supply the infinite quantifiers.

| Question | Result | Remaining scope |
|---|---|---|
| Q1 | N1. Six unit charges suffice for four strict minima at each of 1 and 2. Seven also work. | OPEN for three minima below 10 on a convex quadrilateral. |
| Q2 | N1. $556\le D^*_{\rm int}(9),D^*_{\rm int}(10)\le558$ at and just below half radius. Two explicit exponential corrections. | OPEN among 556, 557, 558. |
| Q3 | N1. Maximum 34 on eight states. Six path families attain the conjectured length in every sufficiently large size. | OPEN for the universal upper bound. |
| Q4 | N1. $43/18+o(1)$ fourth-moment bound. Conditional LP bounds 10, 13, 16, attained. | Optimal asymptotic constant OPEN. The first two code sizes were known locally. |
| Q5 | N1. 26 exceptions at seven primes. The new higher lift is $(29,8)$ with order $\min(h+1,3)$. | Complete for $3\le p\le199$ in the stated step and height range. |
| Q6 | N1. Two-scale Fourier thresholds and an inertia obstruction. N0 for the underlying graph determinant identities. | The threshold depends on how the axes are scaled. |

## Batch and verification record

[Runner](cascade.py) uses the same in-memory loader, response guard, tier IDs and decimal price function as Pilot 2. It journals intent and reserves before submitting, checks immutable manifests and results by hash, and refuses to resubmit an ambiguous request. The three bills are computed from returned token counts. With $I,O,C,R$ denoting ordinary input, output, cache creation and cache read, the charge is $(p_i(I+1.25C)+p_o O+p_r R)/2000000$. The rates $(p_i,p_o,p_r)$ are $(0.10,0.50,0.01)$, $(2,10,0.10)$ and $(4,20,0.20)$ for Haiku, Sonnet and Opus 5.5 respectively. Both cache counts were zero.

| Batch | ID | Input / output | USD |
|---|---|---:|---:|
| Stage 1, 36 Haiku and 36 Sonnet | `msgbatch_01FVUux8zWNLYFgBfqoeHfGk` | 15,739 / 45,803 and 15,735 / 20,802 | 0.1319827 |
| Sonnet fill, 4 | `msgbatch_01TPA5tNp1wuyNXQEmBUW8hx` | 1,755 / 82 | 0.0021650 |
| Stage 3, 10 Opus | `msgbatch_018rBZba8nKRc3LMf3FWyJ8a` | 6,982 / 46,667 | 0.4806340 |
| Stages 2 and 4, local | | | 0 |
| **Total settled** | **Outstanding 0, cap 10** | | **0.6147817** |

Including replacements, Stage 1 cost USD 0.1341477. Peak committed plus reserved was USD 1.4736902. Cumulative grant spend moves from USD 5.841120 to USD 6.4559017. See [journal](SPEND_LEDGER.jsonl) and [state](STATE.json). There were no paid operations outside these batches. No external PR or peel action.

[Prompts](prompts.py) constrain the response to one object with only a string array of numeric data. The oracle checks arity, arithmetic and the requested task. Two outputs hit the token limit and two contained nine images for an eight-state map. The [verdict file](STAGE2_ORACLE_VERDICTS.json) retains all 76 attempts, including four superseded failures. The 72 final slots include repeated proposals. The following counts are by slot.

| Target | PASS_EXACT | PARTIAL | FAIL | Stage 3 input suffixes |
|---|---:|---:|---:|---|
| Q1 | 0 | 12 | 0 | 10 |
| Q2 | 0 | 0 | 12 | 01, 03 |
| Q3 | 0 | 4 | 8 | 01 |
| Q4 | 0 | 9 | 3 | 03, 04 |
| Q5 | 8 | 2 | 2 | 01, 02 |
| Q6 | 2 | 6 | 4 | 02, 11 |
| Total | 10 | 33 | 29 | 10 |

The [Stage 2 oracle](oracle_p3.py) is local and independent of the generators. A partial result can be a convex configuration with unresolved wells, an attained length with the wrong kernel, a smaller valid code, a correct exceptional step with wrong order or one correct threshold. A failed construction alone gives no impossibility theorem. The `selected` field in Stage 2 is a preliminary shortlist. The [actual manifest](stage3_requests.json) records the two passes, six partials and two exact Schur counterexamples used for synthesis. Only these diagnostics and mathematical problem statements went to Opus. The [drafts](stage3_results.jsonl) are untrusted. The local searches, four disk cuts, path potentials, LP cover certificates and full prime table are independent work. All assertions retained from the drafts are addressed below.

Reproduce offline from this directory with `bash verify_all.sh`. It runs [verify_pilot3_exact.py](verify_pilot3_exact.py) under the three requested isolated modes, compares the outputs including file digests and checks [the SHA-256 sidecar](PILOT3_EXACT_CERT.sha256). No API access, discovery imports or compilation are involved. The relative inputs are the saved batch records, state, journal and verdicts. The directory scan is separately recorded in [audit_safety.log](audit_safety.log).

## Q1 · Four strict local minima with equal charges

Write $U(p)=\sum_{a\in S}|p-a|^{-\alpha}$. Each row is a different polygon. Divide the vertices by 100. The two displayed centres are rounded for readability. The certificate gives exact centres on a $10^{-15}$ grid.

| $\alpha$ | Clockwise vertices | Two starting centres |
|---|---|---|
| 1 | $(-81,0),(-14,10),(55,-3),(81,-69),(14,-79),(-55,-66)$ | $(.125207,-.312049),(.456666,-.443990)$ |
| 2 | $(-147,0),(-29,24),(81,17),(147,-75),(29,-99),(-81,-92)$ | $(.192552,-.295230),(.816944,-.548166)$ |
| 1 | $(-96,0),(-26,10),(26,10),(96,0),(67,-62),(0,-85),(-67,-62)$ | $(.202513,-.430383),(.628617,-.201002)$ |
| 2 | $(-125,35),(-45,41),(45,41),(125,35),(80,-35),(0,-36),(-80,-35)$ | $(.385261,-.067958),(.861197,.115807)$ |

Complete the hexagon centres by half-turn about the polygon centre and the heptagon centres by $x\mapsto-x$. The strip searches used integer divisions for trial points only. In `wells()` every edge has all nonincident vertices and all four closed squares strictly to its right. The squares have half-width $10^{-10}$ and are pairwise disjoint within each polygon.

For $v=a-p,\ R=v^Tv$, the gradient divided by $\alpha$ contributes $vR^{-(\alpha+2)/2}$ and its Jacobian contributes $R^{-(\alpha+2)/2}((\alpha+2)vv^T/R-I)$. The verifier bounds the squared distance on each square, brackets inverse powers by integer square roots with scale $10^{30}$ and accumulates outward bounds. The symmetric Jacobian has positive leading entry and positive determinant throughout. For its interval midpoint $J_0$, use $C=J_0^{-1}$ and bound the infinity radius of $-C\nabla U(p)/\alpha+(I-CJ(B))(B-p)$. The largest ratio to half-width is below $14/10^6$. This proves strict Krawczyk inclusion and contraction. Each fixed point is a strict local minimum. This disproves necessity of $2m-1$ sites at $m=4$ for these exponents.

**Kite diagnostic Q1_10.** With sites $(\pm1,0),(0,-2),(0,4)$ and exponent 8, direct differentiation gives $3<U_y(0,-1/3)<4$, $U_{xx}>75$ there, and $U_x(1/2,1/4)>1000$. Reflection reverses the latter sign. The axial derivative is
$$-16y(1+y^2)^{-5}-8(y+2)^{-9}+8(4-y)^{-9}.$$
It crosses from negative to positive on both $(-.77,-.76)$ and $(1.94,1.95)$. There $U_{yy}>0$ by $9y^2>1$, the mixed term vanishes and $16(9-y^2)/(1+y^2)^6-8/(y+2)^{10}-8/(4-y)^{10}>0$ by interval bounds. Thus two strict minima are certified. The draft's tentative uniqueness suggestion fails. No argument here bounds the number of off-axis minima or the infimum over positive weighted quadrilaterals.


## Q2 · An integer obstruction beyond the continuous disk bound

The problem here is the scalar middle-atom problem of [Depth 3](../allm_and_tao_asymptotic_d3_receipt.txt). The dimension counts two anchors and $n$ unit atoms $u$. Put $s=2u$. For $|s|\le1$ the required sums through degree $d-1$ are zero in odd degrees and $-2\cdot2^j$ in even degree $j$. At $d=10$ the extra ninth moment is odd. Arbitrary complex lists are allowed in the lower bound.

### Why 553 slots fail

Pad any shorter list with zeros. For a real vector $A$ let $[A](s)=\sum_{j=0}^8 A_j\Re(s^j)$ and define $[B]'$ with imaginary parts. Use $U=([A]+[B]')/10^7,\ V=[C]/10^7$ with the following integer rows in ascending order.

~~~text
A   6611478 1953711 4164729 414207 1324705 -523615 2118248 -321126 5000000
B         0  992182 1475600 1542165 1224334 723949 261688 -45778 -90225
C   3767895       0 -344153      0 3198412       0 6128012       0 8125000
~~~

The crucial inequalities for $s=x+iy$ in the closed disk are
$$
 U\ge0,\qquad U\ge1\text{ if }x\ge2/3,\ y\ge0,\qquad
 V\ge-1,\qquad V\ge0\text{ if } |x|\le2/3.
$$
Here is a finite proof. These are harmonic polynomials. Check the boundaries of each indicated region. On each quadrant write $(x,y)=(\pm(1-t^2),\pm2t)/(1+t^2)$, $0\le t\le1$. Multiply by $(1+t^2)^8$. The resulting polynomial has degree at most 16. For the first cap use $[0,23/50]$, for the strip use $[11/25,1]$, covering the join $t^2=1/5$. The remaining boundaries use $x=2/3,\ 0\le y\le3/4$ and $y=0,\ 2/3\le x\le1$. Evenness of $V$ in each coordinate supplies the other boundaries. In `cuts()` and `positive()` the verifier converts exact samples to power coefficients by forward differences, then to Bernstein coefficients and bisects until every coefficient is positive. The certificate gives leaf counts and maximum depth, at most 11. Nonnegative Bernstein basis functions sum to one. The minimum principle now gives all four inequalities throughout.

The prescribed moments force $\sum U=74.9303198$, unchanged by either axis reflection. Thus each of four reflected caps has at most 74 points. Even counting ties, at most 296 can be outside the strip. But $\sum V=-296.0335561$ forces at least 297 outside. This contradiction works also for the closed disk. Consequently $D\ge556$.

**Construction and diagnostic Q2_01.** The rows were found by separating the four contacts near $\Re s^2=5/8$ using angular Hermite interpolation, then adding positive slack and rounding. Only the integer rows enter the proof. The earlier nonnegative cut with boundary value $(x-5/8)^2(x+3/4)^2$ for $x=\Re s^2$ on the circle sums to $177/1024$ at 553. The draft's scaled Hankel minors $4424,9215520,11930400$ check out. More directly the five-by-five Toeplitz matrix with diagonal 553 and off-diagonals $-2\cdot4^{|i-j|}$ is positive definite by its five leading minors. A positive circle measure realizes these moments by the shift construction below. Hence one globally nonnegative linear harmonic test cannot exclude this mass. The new argument uses integrality in four separate regions.

For the upper bound take 74 conjugate pairs with cosine $623/1000$ and 63 with cosine $-943/1250$, all of modulus $9999/10000$ in the $v=s^2$ disk. If $P(z)=\prod(1-vz)$ for these pairs, append four nodes with reciprocal product the degree-four truncation of $1/((1-4z)P(z))$. The logarithmic coefficients give $\sum v^j=-4^j$ through degree four. The real monic polynomial with descending coefficients from this truncation has four positive Schur gaps. Each step uses $a_0>|a_k|$ and drops the last zero from $a_0a-a_k\,\mathrm{reverse}(a)$. This preserves strict disk stability in both directions by the circle comparison theorem, since a boundary root would persist. Lifting to opposite square roots gives 556 strict interior middle slots, hence $D=558$ works for both orders on a common interval just below half radius. This replays the Pilot 2 upper bound. In contrast, for the proposed 72/64 quintic Q2_01 the second gap is $-9692504487490489/2500000000000000$. Q2_03 fails already at constant coefficient 1.

### Fixed-radius expansion, Q2_03

Put $t=\varepsilon^2\in(0,1)$, $z=t^M$, $A=1-t^2$. For the continuous relaxation the squared normalized atoms have moments $-2t^{-j}$ through order $M$. Their Toeplitz Gram matrix is $WI-2C$, where $C_{ij}=t^{-|i-j|}$ off the diagonal and zero on it, $0\le i,j\le M$. Necessity follows by harmonic extension of squared polynomial moduli. Conversely, factor a positive semidefinite Toeplitz matrix as a Gram matrix. Shifting the first $M$ vectors to the last $M$ is isometric on their spans and extends to a unitary. Its spectral masses at the first vector realize the circle moments. Split each mass equally on opposite square roots after rescaling. Thus $W^*=2\lambda_{\max}(C)$.

For fixed $t$ the expansion is
$$
\frac{z W^*}{2}=\frac1A+\left(M-\frac{1+t^2}{A}\right)z+
\left((M+1)t^2+\frac{t^2}{A}-\frac{A M(M+1)}2\right)z^2+
O_t(M^3z^3).
$$
To verify it take $0<u<t$ solving $t-u=u^{M+1}(1-tu)$ by opposite signs at 0 and $t$. Summing the two geometric tails for $u^i+u^{M-i}$ cancels the boundary terms by this equation. The positive vector is Perron. The draft's claim $2t^M<1$ for every $M\ge1$ fails at $t=9/10,M=1$ and is unnecessary.

Set $e=1-u/t$. Then $0<e\le z$ and
$$e=z(1-e)^{M+1}(A+t^2e)=Az+A(t^2-(M+1)A)z^2+O_t(M^2z^3).$$
Use the first row of the eigenvector equation to obtain
$$
\frac{zW^*}{2}=
\frac{(1-z^2(1-e)^M)/(A+t^2e)+z\sum_{j=1}^M(1-e)^j}
{1+z(1-e)^M}.
$$
Expand the sum as $M-eM(M+1)/2+O(M^3e^2)$ and $(1-e)^M=1-Me+O(M^2e^2)$. The second derivative of each power on $[0,e]$ is bounded by the square of its degree. Substitution and division give the displayed coefficients. This also supplies the term beyond the draft's first correction. No uniform remainder at $t=1$ is claimed.

## Q3 · Reset length, finite coverage and six all-size families

An edge transposition or the one rank-$(n-1)$ map costs one. Adding edges only decreases the minimum, so spanning trees suffice for an upper bound. Every tree shape on eight vertices is generated by adjoining one leaf in every position to all smaller shapes. Recursively sorted child encodings and minimization over roots identify isomorphism classes. There are 23. For each shape choose the collision pair in 28 ways, the doubled image $r$ and the missing image $w$ in $8\cdot7$ ways, and the remaining bijection in $6!$ ways.

Reverse swap search from all subsets containing the pair measures the cost of preparing a collision. After each actual merge the subset contains $r$ and omits $w$. For each size $2,\ldots,7$ take the maximum preparation cost over these subsets. Seven applications plus their sum is an upper bound, by routing to a collision before each application. This prunes 24,954,480 maps strictly below 34. For the other 1,011,600 use breadth-first search on preimages starting at every singleton. Reaching the whole set first measures shortest reset length. The maximum is 34, with exactly 12 attaining maps on the representative trees, all on the path. This count makes no claim about attaining supergraphs.

**All-size lower and upper certificates.** Number the path from zero. Choose any of these prefixes of length $k$ and fix every state $i\ge k$.
$$
(1,1),\quad(2,2,1),\quad(3,3,1,2),\quad(3,3,2,1),\quad
(4,4,2,1,3),\quad(4,4,2,3,1).
$$
Every such map has reset length $n(n+1)/2-2$ for every $n\ge k$. At eight states these and their reversals are the complete tree equality list. The first two families recover the [earlier cases](../cerny_triff_emergence_d2_receipt.txt).

For the upper bound start with a full prefix. Merge, leaving only 0 vacant there. Bring a tail token at $i$ to 0 along the path, restoring all intervening occupancies in $i$ swaps. To do this move each successive occupied site to the preceding vacated one, starting at 0. Repeat until the tail is empty. Reset the full prefix by its finite optimal word. The cost is $k(k+1)/2-2+\sum_{i=k}^{n-1}(i+1)$.

For the lower bound let $S$ be the occupied prefix mask and use
$$P=p_k(S)+\sum_{i\ge k\ {\rm occupied}}(i+1).$$
Here $p_k$ is indexed in increasing bitmask order, vertex 0 the low bit.

~~~text
2   -2 -1 0 1
3   -3 -1 0 1 0 2 3 4
4   -4 -1 0 1 0 2 3 4 0 3 4 5 4 6 7 8
5   -5 -1 0 1 -1 2 3 4 0 3 4 5 3 6 7 8 0 4 5 6 4 7 8 9 5 8 9 10 8 11 12 13
~~~

On all prefix subsets every internal swap and every singular letter decreases $p_k$ by at most one, checked exhaustively in `cores()`. Inserting $k-1$ when absent increases $p_k$ by a number in $[k,k+2]$, so exchanging with the first tail site of cost $k+1$ also changes $P$ by at most one. Tail swaps are immediate. The first singleton can only be the doubled image $k-1$, of potential zero. The initial potential equals the proposed length. This proves equality.

**Q3_01 and step changes.** The proposed map attains 34 but misses its requested kernel. Its path word follows by shifting $[1,j]$ to $[0,j-1]$ in $j$ swaps and merging, starting after the initial merge. Extra graph edges preserve this upper bound. On the four-path the adjacent idempotents $(1,1,2,3)$ and $(0,0,2,3)$ cost 8 and 6. The same kernel with $(3,3,2,1)$ costs 8 and with $(0,0,1,2)$ costs 3 by repeated application. Moving the image can therefore restore two steps or save three relative to the second orientation. More generally for any proposed site prices $a_i$ the change in their occupied sum on applying $f$ is $\sum_{i\in S}(a_i-a_{f(i)})+\mathbf1_{\{p,q\}\subseteq S}a_r$ for kernel $\{p,q\}$. A permutation can transport several tokens in one step. The prefix tables capture this effect for the six families. The draft's single-empty-end routing estimate does not handle two empty ends. For $(2,2,1,3)$ from $\{2,3\}$ one needs four swaps and a merge, since the index sum must fall from 5 to 1 and nonmerging letters decrease it by at most one. The universal maximum for arbitrary $n$ remains open.


## Q4 · Trifferent codes and the fourth moment

Write $T(n)$ for the largest ternary code in which every three distinct words have a coordinate using all three letters. The pair LP is the Krawtchouk nonnegativity system with the additional box row $\sum_{i>0}2^{-i}A_i\le1$ and $A_0=1$. Section `triff()` rechecks primal and dual equalities for $63/5,423/23$ at lengths 5,6.

### Projection and conditional LPs

Avoid one symbol at each of $k$ specified coordinates. On the surviving words those coordinates cannot witness a rainbow. When at least three words survive, puncturing is injective, since a collapsed pair and any third survivor would fail. This gives $2T(n)\le3T(n-1)$ and the initial bounds $3,4,6,9$. The three-coordinate relaxation maximizes the sum of 27 nonnegative pattern counts subject to the 27 avoidance boxes having sums at most $T(n-3)$. Each row and column contains eight ones. Uniform primal values $T(n-3)/8$ and dual multipliers $1/8$ prove the values $27/2,81/4,243/8$. Witnesses for the three smaller maxima are $00,01,12,22$ at length two, $000,011,102,121,212,220$ at length three, and the nine affine evaluations $(a,b,a+b,a-b)$ over $\mathbb F_3$ at length four.

**Q4_03.** A length-five 13-set requires each column to split $4,4,5$. Mark the heavy class. At two columns the intersection of classes of sizes $a,b$ is at most $6-13+a+b$ by avoiding them both. The two small rows and columns therefore force the joint table $(1,1,2),(1,1,2),(2,2,1)$. The per-word heavy count has sum 25 and sum of squares 45, contradicting $625>13\cdot45$. This alone gives 12 and then 18.

**Stronger LP using forbidden triples.** Fix a putative size $m$ and split at one coordinate, deleting a smallest class of size $k$. Its other two classes $A,D$ give a trifferent base $B$ of size $m-k$ after puncturing. Their labels are interchangeable. A possible suffix $v$ for the deleted class must form a rainbow triple with every pair within $A$ or within $D$. Keep only those $v$. Two candidates $v,w$ conflict if some $i\in B$ forms a nonrainbow triple with them. Every clique $J$ in this conflict graph yields a valid inequality
$$x_v\ge0,\qquad \sum_{v\in J}x_v\le1.$$
Maximize $\sum_v x_v$. A partition into $b$ conflict cliques gives dual value $b$ by using coefficient one on each block. Finding a cover with $b<k$ in every branch proves infeasibility even with fractional $x$. These conditional LPs use actual forbidden triples and clique cuts. The unconditioned three-coordinate bound alone loses that information.

| Length | Excluded size | Base sizes | Splits checked | Largest dual by required $k$ | Matching size |
|---|---:|---|---:|---|---:|
| 5 | 11 | 8,9 | 428 | $3\to2,\ 2\to1$ | 10 |
| 6 | 14 | 10 | 1,680 | $4\to3$ | 13 |
| 7 | 17 | 12,13 | 127,776 | $5\to4,\ 4\to2$ | 16 |

For coverage the verifier starts with all length-three codes of sizes 4 to 6 containing the zero word after relabelling. It constructs all length-four bases of sizes 6 to 9, length-five bases of sizes 8 to 10 and length-six bases of sizes 12 to 13. The respective retained counts are 10, 31, 329 and 96, including the starting collection. At each step the remaining base has size at least $\lceil2m/3\rceil$ and at most the preceding bound. For these sizes an empty deleted class would exceed that bound. Reinsert the smallest class by exhaustive suffix search, checking triples within it as well. Sort rows and identify only by coordinate and per-coordinate letter permutations. The clique checks verify every pair in every selected block. The certificate gives the cover histograms and explicitly checked codewords at all three lengths. By heredity the exclusions suffice. This recovers two known sizes and adds a local check at length seven.

### A strict improvement to the asymptotic fourth moment, Q4_04

Use the normalization of the [preceding calculation](../cerny_triff_emergence_d2_receipt.txt). Identify the letters with the nonzero elements of $\mathbb F_2^2$. Normalize complex weights so $p_x=|a_x|^2$ sum to one. With standard product characters $\chi_v$, write
$$F=3^{-n}\sum_v 2^{-|\operatorname{supp}v|}\left|\sum_{x\in C}a_x\chi_v(x)\right|^4.$$
For fixed $x$ the sets of forbidden strings avoiding both $x$ and another word $y$ are disjoint as $y$ varies. Inside the $2^n$ strings avoiding $x$ each occupies fraction $2^{-d(x,y)}$. This proves the box row.

Retain coordinates $I$ independently with probability $1/2$ and write $k=n-|I|$. Character orthogonality on the retained product gives
$$F=3^{-n}\mathbb E\,4^{|I|}\sum_v |R_v+\mathbf1_{v=0}B|^2,\qquad
 R_v=\sum_{x\ne y,\ x_I+y_I=v} a_xa_y,\quad B=\sum_x a_x^2.$$
Join each such pair by an edge at fixed $v$. For any edge and third incident vertex, no retained coordinate can be rainbow. Where $v$ is zero the endpoints agree, and elsewhere all incident letters use the same two possibilities. Choosing a forbidden symbol avoiding both endpoints at each omitted coordinate gives an avoidance column supported exactly on the edge among incident vertices. Over $\mathbb F_2$ the three-symbol inequality matrix has rank two. Its $k$-fold tensor power has rank $2^k$, so independent forest columns give $\sum_H(|H|-1)\le2^k$ over nontrivial components.

By weighted Cauchy, $2^{-k}|R_v|^2$ is at most the sum of squared ordered contributions per component divided by $|H|-1$. Applying Cauchy to ordered pairs in each component gives coefficient $2ab/(a+b-1)$ on $p_xp_y$ for complete bipartite components between distinct fibres of sizes $a,b$, and $a$ for a clique on one fibre. Averaging with $3^{-n}4^{|I|}2^k$ makes omission probability $1/3$. The diagonal and cross cost is at most $3(5/6)^n$, since $|B|\le1$ and under omission probability $1/5$ the mean of $|R_0|$ is bounded by $\sum_{x\ne y}|a_x a_y|5^{-d(x,y)}\le1$ via the box row.

Put $u=a-1,v=b-1$. For distinct fibres the gap from $2+(u+v)/2$ is
$$\frac{(u-v)^2+u+v}{2(u+v+1)}.$$
It is at least $1/3$ for positive integral $u+v$ (check 1 separately). The same-fibre gap is 1. Charge half of the saving to each endpoint with a nonsingleton fibre. The expected coefficient is at most $2+(h_x+h_y)/2$ where
$$h_x=\sum_{z\ne x}3^{-d(x,z)}-\tfrac13\Pr(L_x>1)$$
and $L_x$ is the projected fibre size. This proves the draft's premise and allows a sharper last step.

For code size $m\ge6$, consider the nearest distance $\delta$ at $x$.

* If $\delta=1$, there is only one such neighbour. Every other word must use the third letter in the differing coordinate. A second such neighbour would complete a ternary line, incompatible with a fourth word. Delete the neighbour and puncture this coordinate. The remaining code is injective and trifferent, and distances from $x$ drop by one. The uncorrected row is at most $1/2+1/(6\cdot3^{m-3})$ by induction from $2/3$ at size three, using $(1+r)/3$ here and $4/9$ without a close neighbour. Subtract at least $1/9$.
* If $\delta=2$, at most three neighbours are at distance two, since four would exhaust the box budget. The row is at most $3/9+(1/4)(2/3)^3=11/27$. Subtract at least $1/27$.
* For $\delta\ge3$ the whole row is at most $8/27$.

Thus $h_x\le7/18+1/(6\cdot3^{m-3})$. The off-diagonal mass is at most $1-1/m$, absorbing the exponential correction. For $m\le5$ the uncorrected coefficient bound $(2+2/3)(1-1/m)$ suffices, including the empty off-diagonal at $m=1$. We obtain
$$\boxed{F\le43/18+3(5/6)^n.}$$
This beats the draft's $22/9$ leading coefficient and the earlier $5/2$. It does not lower the sharp all-length constant $55/18$ or by itself give a code-size asymptotic. The draft's relative error phrasing needs care for a singleton. The diagonal error above is additive.


## Q5 · Carry walls and higher Fermat digits

Use the [Pilot 2 convention](../pilot2_emergence_d2_receipt.txt) for odd primes, $s\ge3$, $X=p^h$, $h\ge1$, $m=X-1$. Define
$$
\Delta(X)=4-2\binom{X-1+s}s+
\sum_{j=0}^p c_j\binom{p(X-1)+sj}{sj},
\qquad c_j=(-4)^{p-j}\binom pj\binom{2j}j.
$$

The certificate stores every digit for the 45 odd primes through 199 and steps 3 through $p$, a total of 4,135 cases. The following are **all** exceptions to order one, also for larger steps when $X>\lfloor s(p-1)/(2p)\rfloor$.

| Prime | Exceptional steps | Order |
|---:|---|---|
| 7 | 4,5,6 | 3 at 4, otherwise 2 |
| 17 | 9 through 16 | $\min(h+1,4)$ at 10, otherwise 2 |
| 29 | 8,9 | $\min(h+1,3)$ at 8, otherwise 2 |
| 47 | 8,9 | 2 |
| 79 | 8 | 2 |
| 83 | 5 | 2 |
| 127 | 19 through 21 and 26 through 31 | 2 |

The remaining 38 primes are walls. The condition on $X$ matters when steps are unbounded.

**First digit.** Split the product $\prod_{i=1}^{sj}(1+p(X-1)/i)$ into multiples of $p$ and unit factors. The multiples give $\binom{X-1+\lfloor sj/p\rfloor}{\lfloor sj/p\rfloor}$. Complete blocks of unit factors are 1 modulo $p^2$ since inverses of the nonzero residues sum to zero. At $j=p$ all blocks are complete and $\binom{2p}p\equiv2\bmod p^2$ by the same product argument. This cancels the correction for any positive integral $s$. For $p/2<j<p$, both binomials in $c_j$ are divisible by $p$. For $1\le j\le p/2$ and $0<\lfloor sj/p\rfloor<X$ the multiples factor is zero modulo $p$ by the carry when adding to $X-1$ (equivalently compare coefficients in $(1+t)^X\equiv1+t^X$). Thus only the prefix remains. With $q=(2^{p-1}-1)/p$ and $w_j=\binom{2j}j/(j4^{j-1})$,
$$\Delta(X)/p\equiv -8q+\sum_{j=1}^{\lfloor(p-1)/s\rfloor}w_j\pmod p.$$
Every scanned $q$ is nonzero modulo $p$, so the empty prefix gives no further exceptions.

**Higher digits.** For $s<p$ the multiples in each product have indices $1,\ldots,s$ at most, all units after dividing by $p$. Consequently $\Delta(X)$ has $p$-integral coefficients, all divisible by $p$ by the same $j=p$ cancellation as a polynomial modulo $p$. In particular
$$\Delta(p^h)=A+O(p^{h+1})\quad\text{in }\mathbb Z_p,\qquad A=\Delta(0).$$
For $P_b=\prod_{i=1}^b(1-p/i)$ one obtains the exact identity
$$\frac Ap=-8q-4pq^2+(1+pq)^2\sum_{j=1}^{\lfloor(p-1)/s\rfloor}w_jP_{j-1}P_{sj}.$$
Indeed for $sj\ge p$ the $i=p$ factor vanishes at zero. Otherwise substitute $\binom pj=(-1)^{j-1}(p/j)P_{j-1}$ and $4^{p-1}=(1+pq)^2$. This is a higher-digit law for any prefix. For $a=v_p(A)$ the order is $a$ for $h\ge a$. Smaller heights are decided by the product formula modulo $p^{a+1}$ when the residue is nonzero, with higher precision available for ties. The verifier independently evaluates those products modulo $p^6$ for all exceptional pairs. It checks the first stable height as well. The finite divisibility statement alone would not decide cancellations at $h=a-1$.

For $p/2<s<p$ the prefix has one term. Equivalently $p^4\mid A$ iff $P_s\equiv2(1-4^{1-p})/p\bmod p^3$. Put $H=\sum_{i\le s}1/i,\ J=\sum_{i\le s}1/i^2$. Expanding $P_s$ gives
$$
A/p\equiv2-8q+p(4q-4q^2-2H)+p^2(2q^2-4qH+H^2-J)\pmod{p^3}.
$$
At 17, $q=3855$, $1-4q=-17\cdot907$. The second test requires $H\equiv5\bmod17$, selecting 10 alone in 9 through 16. The third test also vanishes and $A/17^4\equiv9\bmod17$. At $(29,8)$ the three-term product gives $A/29^3\equiv8\bmod29$ with the lower digits zero. Here are the independently evaluated leading units of $\Delta(p^h)$, after division by the claimed power, in ascending $h$ through the first stable height.

| Pair | Orders | Units |
|---|---|---|
| $(7,4)$ | 3,3,3 | 6,3,3 |
| $(17,10)$ | 2,3,4,4 | 5,5,14,9 |
| $(29,8)$ | 2,3,3 | 8,16,8 |

**Draft decisions.** Q5_01 had the correct congruence but left its final digit open. The final test needs the full quotient precision through $p^3$ and $H$ through $p^2$ in general. Q5_02's assumed constant order two is false. Its claim for $h\ge2$ happens to hold because the unit 16 at the tie is nonzero. Both initial guesses were partial hits only.

## Q6 · Centroid thresholds and grounded swing Hessians

### Two-scale polytopes

Suppose $N$ sites of common radius $R$ sum to zero. With unit charges set $M=N^{-1}\sum_j a_ja_j^T/R^2$ of trace one. The Hessian at zero is
$$N\alpha R^{-\alpha-2}\big((\alpha+2)M-I\big).$$
For full span the exact positive-definiteness threshold is $1/\lambda_{\min}(M)-2$. For every isotropic regular configuration it is $D-2$. Where $D>2$ the potential at this exponent is harmonic off the sources, so the mean-value property excludes a strict minimum there. Below the threshold a negative eigenvalue precludes a minimum.

To extend the stated conventions choose two unscaled real axes and $D-2$ axes with relative squared scale $H>0$, with $M$ proportional to $\operatorname{diag}(1,1,H,\ldots,H)$. Then
$$\boxed{\alpha_{\rm crit}=\max\{(D-2)H,\ D-4+2/H\}.}$$
This gives $H$ versus $2/H-1$ in dimension three, $2H$ versus $2/H$ in four, $3H$ versus $1+2/H$ in five and $4H$ versus $2+2/H$ in six. The corner is $H=1$. A different block of $b$ unscaled axes gives $(b+(D-b)H)/\min(1,H)-2$. Thus dimension and a ratio alone cannot specify the law without a multiplicity convention.

An explicit cyclic family uses $\theta_j=2\pi j/N$. Take the first cosine and sine pair, followed by the higher pairs up to frequency $\lfloor D/2\rfloor$ scaled by $\sqrt H$. For odd $D$ take even $N$ and add $\sqrt{H/2}(-1)^j$. Take $N\ge D+1$ with these frequencies strictly below $N/2$. Finite geometric sums give orthogonal centered columns with squared norms $N/2$ or $NH/2$, and $R^2=1+(D-2)H/2$. The cyclic shift acts orthogonally and all sites are vertices by strict convexity of the sphere. This is a trigonometric orbit construction. No combinatorial classification of all cyclic polytopes is assumed.

**Equality, Q6_11.** For $H\ne1$ let $m$ be the dimension of the weaker block and $s=\alpha+2$ at the threshold. Project normalized sites onto the weak block. Each projection has squared length $m/s$ in this family. This also holds for any equal-radius centered configuration with the specified spectrum and $N=D+1$. Indeed the rectangular column matrix whitened to orthonormal columns has row Gram matrix $I-\mathbf1\mathbf1^T/N$. The constant diagonal and the original common norm determine the two projected lengths when the scales differ.

For a unit weak direction let $b$ be its dot product with a normalized site. Average first over sites, then over weak directions. The second and fourth moments are $1/s$ and $3m/((m+2)s^2)$, by rotational symmetry (the fourth coordinate moment on the unit sphere in $m$ dimensions is $3/(m(m+2))$). Expand $(1-2br+r^2)^{-\alpha/2}$ for dimensionless displacement $r$. The quadratic term vanishes. After removing a positive factor, the mean quartic has sign
$$3s^2-6s(s+2)+3(s+2)(s+4)m/(m+2)=6(s+4)(m-s)/(m+2)<0.$$
Some line therefore decreases on at least one side, whether or not its cubic vanishes. The draft's claim of no descent at equality was too strong. For $H=1$ harmonicity suffices. This proves strict local minimality precisely above the threshold for the stated families, with no claim of global minimality.

### A single negative edge, Q6_02

Use the fixed-voltage, lossless angle Hessian $J=B\operatorname{diag}(K_e\cos(\theta_i-\theta_j))B^T$ with one reference row removed from the incidence matrix $B$. Without grounding the common rotation forces an identically zero determinant. Treat the effective edge stiffnesses as parameters. Let one edge have stiffness $-t$, the rest unit, $n\ge3$. This is a single distinguished edge on a symmetric network. It does not assume independently specifiable phase differences on a cycle.

| Graph | Grounded determinant | Critical $t_*$ |
|---|---|---|
| ring | $1-(n-1)t$ | $1/(n-1)$ |
| star | $-t$ | 0 |
| complete | $n^{n-3}(n-2-2t)$ | $(n-2)/2$ |

Ground one endpoint of the distinguished edge. With the other endpoint first, the interior Dirichlet block $D_0$ is positive definite since every component after deletion touches an endpoint. Elimination leaves the scalar $c-b^TD_0^{-1}b-t=t_*-t$. The first part is the minimum remaining energy at unit endpoint difference. It is the effective conductance, zero across a broken star, the series conductance on a path, and $(n-2)/2$ on the complete network since all interior voltages are $1/2$. The interior determinants are $n-1,1,n^{n-3}$ respectively by the path recurrence, star diagonal or complete block $nI-\mathbf1\mathbf1^T$. Equivalently the marked-edge tree expansion is $\tau(G-e)-t\tau(G/e)$, with parallel edges counted. Ground choice preserves inertia by change of coordinates on the quotient. The interior gives $n-2$ positive directions and the scalar gives exactly the remaining sign.

Under relative uncertainty $\rho<1$ in the other edges, energy minimization gives the sharp threshold interval $[(1-\rho)t_*,(1+\rho)t_*]$, attained by common scaling. For a Wilkinson perturbation tube, fix the eliminating congruence and normalize the interior to identity. Measure additive symmetric error in these coordinates by spectral norm at most $\eta<1$. The exact ambiguous interval is $|t-t_*|\le\eta$, including singularity at its endpoints. Outside it the signs are forced by the eigenvalue perturbation inequality. Perturbing the scalar alone attains either boundary. This norm convention matters. An error box on raw phase angles or an unscaled matrix requires its own conversion. Section `cliffs()` checks exact determinant signs at offsets $0,\pm2^{-60}$ and three common scales for each graph through 17 buses.

At Riesz isotropy the whole $D$-dimensional operator vanishes at threshold. A single distinguished swing edge has nullity one there. Invertible congruences and nonzero rescalings preserve nullity. This obstructs any such operator identification for $D>1$. There is a scalar correspondence on a simple weak mode after removing its positive factor and reversing the parameter orientation. The sign tests alone say nothing about a particular numerical solver or a general voltage-dependent power-flow Jacobian.

## Verification boundary

All three isolated executions produced the same certificate file SHA-256, `7b60e93d498f04cafe9895f9bbbbc92289434807520a6df46e2c995395bec301`. The finite searches and univariate sign certificates are exhaustive in their stated domains. Algebraic spot checks supplement the infinite proofs above. This pass makes no claim of proof-assistant verification. All artifacts remain local for independent review.

