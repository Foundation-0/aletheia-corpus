# Why-Peel and neighbor excavation for Pilot 2

The cluster is `api_open_math_cascade_p2`. The external receipt stem is `api_open_math_pilot2`. This record uses SOP-27 and LPI-95. N0 means baseline or reproduction. N1 means an exact addition to the supplied comparison. OPEN marks a missing implication. Worldwide priority is untested. No N2 claim is made.

The primary comparison records are the sibling directories `frontier_riesz_open_strike` §1, `frontier_tao_beyond_companion` §§1 and 4, `portal_1337_dec16_wave` A1 and B1, `autopeel_queue3` Track 1A L5 and U-3/4, and `braid_riesz_x_tao` L0. The projection proof below also uses the local copy of `track1b_radon_eisenstein/vendor/sc/results/trifference/MOMENT.md`. The program `verify_pilot2_survivors.py` independently checks the finite arithmetic and polynomial parts. The arguments below supply the quantifiers.

## P1 · Three strict minima with five sites [N1]

**L0.** Two separate local constructions establish \(M_2^{\rm convex}(5)\ge3\) at physical exponents 1 and 2. Each row lists cyclic triples (x,y,charge). The last column gives centers of closed squares of coordinate radius \(10^{-6}\). Use both signs independently of the axis center.

| exponent | vertices and charges | centers |
|---|---|---|
| 1 | (111,0,4), (145,169,1), (0,213,3), (−145,169,1), (−111,0,4) | (0,93.511641827), (±94.016006455,127.907865993) |
| 2 | (63,0,6), (64,117,1), (0,124,2), (−64,117,1), (−63,0,6) | (0,64.473105092), (±36.215825935,74.022495069) |

**L1. Why split the upper sites?** Reflection gives a second well from any nonaxial well. An axial well can then deliver the third. The three charge classes on two symmetric pairs and an apex give three positive parameters for the two off-axis gradient equations.

**L2. Why are the charges small?** At a trial point form the two rows of horizontal and vertical forces per charge class. Their cross product supplies candidate relative weights. The inverse-square search uses integers after clearing denominators. For Coulomb use integer square-root approximations for search only. Round the ratios and re-solve for the centers. The resulting integer charges, including the rounded 6,1,2 in the second geometry, are tested afresh in `check_pentagons.py`.

**L3. Why is there a zero in each box?** Put \(v_i=a_i-x\), \(R_i=v_i^Tv_i\), \(s=\alpha+2\), \(w_i=q_iR_i^{-s/2}\). The gradient divided by the positive exponent is \(G=\sum w_i v_i\) and its Jacobian is \(J=\sum w_i(sv_iv_i^T/R_i-I)\). For center c and box X, take C the rational inverse of the midpoint of the interval evaluation of J at c. Evaluate
\[
 -CG(c)+(I-CJ(X))(X-c).
\]
The standalone verifier proves this lies in a square about zero of coordinate radius strictly less than \(10^{-8}\). Thus \(x\mapsto x-CG(x)\) maps X into its interior by the mean-value formula. A fixed point exists and C is nonsingular.

**L4. Why strict and distinct?** The interval lower bounds on \(J_{11}\) and \(\det J\) are positive. Thus the potential is strictly convex throughout each square. Each contains a unique strict local minimum. The three squares have disjoint horizontal projections. All nonincident vertices and every full square lie strictly on the left of each directed edge.

**L5.** All decimal centers are exact rationals. The standalone verifier uses rational interval operations, enclosing each Coulomb square root by a floor and successor at denominator \(10^{35}\). Its record includes conservative determinant and inclusion bounds. This calculation uses wider boxes and direct interval evaluation independently of the derivative variation bound in the filter.

**U-1.** The two exponents use different pentagons. No common all-exponent configuration is claimed.  
**U-2.** Moving coordinates and weights slightly preserves the strict inequalities by continuity.  
**U-3.** A vertical equilibrium alone would miss the other two wells.  
**U-4.** The fourth site count and the arbitrarily small exponent regime remain OPEN.  
**U-5.** These local constructions were made after selection. They do not change the paid proposal counts or the Opus shortlist.

## P1 · Two wells in a kite [N0, OPEN]

**L0.** P1-10 gives the cyclic points (1,0),(0,7),(-1,0),(0,-9) with weights 1,10⁷,1,10⁸ and physical exponent 9. Two wells are certified. The third seed gave no additional certificate.

**L1.** Reflection makes the horizontal derivative vanish on the axis. The vertical derivative divided by 9 is
\[
 f(y)=10^7/(7-y)^{10}-10^8/(9+y)^{10}-2y/(1+y^2)^{11/2}.
\]

**L2.** Write P for the first two terms. At the endpoints of each certified interval P and y have the same sign. Thus the sign of f is the sign of \(y(P^2(1+y^2)^{11}-4y^2)\).

**L3.** Both left endpoints give negative f and both right endpoints give positive f. The mixed derivative vanishes. For \(u\le y^2\le v\) the axial curvature is positive if \(10u>1\). The side charges contribute at least \(2(10-v)/(1+v)^{13/2}\) to horizontal curvature after normalization.

**L4.** Bound the negative pole contribution by the two endpoint maxima. Squaring proves strict positivity. The independent check therefore avoids reusing the two-dimensional Newton calculation.

**L5.** The certificate records both rational brackets. They lie on opposite sides of zero. The general oracle uses rational square-root enclosures and strict Krawczyk inclusion, with an entrywise Jacobian error from the derivative bound \(s(s+5)w/r\) per coordinate and site, \(s=\alpha+2\). Failure to isolate a point is inconclusive about other seeds.

**U-1.** A saddle also has zero gradient. Both principal minors matter.  
**U-2.** The physical exponent is twice the squared-distance exponent.  
**U-3.** Positive charge scaling preserves the test.  
**U-4.** Coincident Newton limits count once.  
**U-5.** An axial calculation cannot exclude off-axis pairs or settle the pentagon.

## P2 · The proposed odd disk dimension fails [N1]

**L0.** For all radii sufficiently close to 1/2 from below, \(555\le D^*(9)\le562\). The proposed 578 is impossible. D counts the two endpoints. This conclusion uses the scalar disk formulation.

**L1.** For each atom put \(v=4u^2\). Its modulus is strictly less than one. The Hermitian Toeplitz matrix with unit diagonal and upper diagonals \(v^j\) is positive definite by integrating the square modulus of a nonzero polynomial against the strictly positive Poisson density. Summing over n atoms gives diagonal n and off-diagonals \(-2\cdot4^{|i-j|}\) on indices 0 through 4 by the required power sums.

**L2.** At n=551 the quadratic form on (100,26,9,26,100) is −10769. Lower n only decreases it. This excludes all n below 552, including configurations without conjugation symmetry. The P2 dual proposals independently reach the same integer exclusion.

**An extra exclusion by harmonic rounding [N1].** Suppose there are 552 individual v values. On the unit circle let x be the real part, \(b=5/8,e=-3/4,g=b-e,t=(x-e)/g\). Take the harmonic extensions of
\[
 H=(x-b)^2(x-e)^2,\qquad F=t^2(3-2t).
\]
Extend each cosine frequency j by the real part of the jth power. The sums over the atoms of the extensions of \(1,x,x^2,x^3,x^4\) are respectively 552, −8, 260, −38, 127 by the given moments. Hence \(\sum H=5/128\) and \(\sum F=394784/1331\).

On the left semicircle \(0\le F\le6H\) since \(F/H=(3-2t)/(g^2(x-b)^2)\) after cancellation. On the right \(0\le1-F\le6H\) by the analogous ratio \((1+2t)/(g^2(x-e)^2)\). Bounding each numerator by its larger endpoint value suffices. At iy on the dividing diameter,
\[
 H=y^4/8-5y^2/128+137/1024>1/8,\qquad
 F=60/121+96y^2/1331\in(1/4,3/4).
\]
Both inequalities extend to their closed half disks by the harmonic minimum principle. Thus the integer count on the right (assign ties either way) lies within \(6\sum H\) of \(\sum F\). The entire interval is strictly between 296 and 297. This excludes 552 and yields the stated lower bound.

**L3.** For the local upper construction use each conjugate root of \(z^2-2az+L\) 75 times and each root of \(z^2-2cz+R\) 65 times. For each occurrence take both square roots of \(v/4\) as the original u. This gives 560 middle slots. Odd moments cancel. The required power sums of the 280 values v are \(-4^k\) for k=1 through 4.

**L4.** Let \(c=(-2-75a)/65\), \(T=8+2(75a^2+65c^2)\), \(U=(32+4(75a^3+65c^3))/3\). Set
\[
 L=(U-cT)/(75(a-c)),\qquad R=(T-75L)/65.
\]
The first three sums follow from the quadratic recurrence. The fourth reduces to a zero of
\[
 128+75F(a,L)+65F(c,R),\qquad F(x,y)=8x^4-8x^2y+y^2.
\]
These equations and the interval below specify the algebraic witness exactly.

**L5.** On [621925,621926]/10⁶ the numerator changes sign exactly once and the denominator has no zero. Throughout this interval \(a^2<L<1\) and \(c^2<R<1\). The verifier maps the interval to \(a=(lo+x\,hi)/(1+x)\) and checks positive coefficients of both numerator and denominator of each strict difference, also testing hi. Thus one fixed configuration fits every radius from \(\max(L,R)^{1/4}/2\) up to 1/2. The certificate stores the integer root polynomial.

**U-1.** The strict disk is necessary for the positive-density argument.  
**U-2.** A positive moment matrix alone need not furnish unit multiplicities.  
**U-3.** Opposite pairs give the upper witness. The lower test applies to all configurations.  
**U-4.** Replacing 75 and 65 by smaller integers requires fresh modulus checks. The exact integer optimum from 555 to 562 remains OPEN.  
**U-5.** The fixed-link problem instead concerns the norm of E after removing the anchors. Its tile recurrence and rational Gram pivots do not follow from the disk construction. The leading fixed-link constant remains OPEN.

## P3 · All seven-state transposition trees [N1 finite]

**L0.** The maximum is 26 for connected transpositions and one arbitrary singular map. Adding edges cannot lengthen a shortest word, so a spanning tree suffices for the upper bound.

**L1.** For any singular map f let R be its range and partition the states into its nonempty fibers. Call a subset compressible if it contains two points from one fiber. Write d(S) for the minimum number of edge swaps from S to any compressible subset. Swaps of a connected graph generate every permutation, so d is finite at every size at least two.

**L2.** A computable bound valid at every n is
\[
 B=1+\sum_{j=2}^{|R|}\left(1+\max_{S\subseteq R,\ |S|=j}d(S)\right).
\]
Apply f once. At each subsequent size j, use shortest routing and apply f again. The image is inside R and strictly smaller. Skipped sizes only reduce the cost. The sum through the current size is thus an upper potential immediately after each compression. It can overestimate because the worst subsets at consecutive sizes may be incompatible.

**L3.** Distances depend on the partition. The bound additionally uses R, with no dependence on the bijection from blocks to R. Group all \(|R|!\) such maps. Whenever the bound exceeds the target, resolve each remaining map by exact subset BFS. This gives a finite decision without assuming the bound always succeeds.

**L4.** A first enumeration attached leaves and took minimum rooted tree encodings. It used distances to individual collision pairs and reversed preimage BFS. Starting from singletons, preimages reaching the full set are exactly reversed reset words. The standalone enumeration uses all \(7^5\) Prüfer strings, recursive sorted parenthesis encodings, simultaneous distance expansion from compressible sets and forward BFS. Both methods give 11 tree shapes. For one labeled representative per shape there are \(11(7^7-7!)=9,003,533\) cases. Routing settles 8,935,853 and search settles 67,680.

**L5.** On the path numbered from zero let f send 0 to 1 and fix the rest. Each genuine merge removes index zero, preserving the sum of occupied indices. Other uses of f cannot decrease the sum. Each swap decreases it by at most one. A shortest reset ends with a merge into 1. Hence at least \(n(n-1)/2-1\) swaps and \(n-1\) merges are required. For equality start with f, then for r from 1 through n−2 apply \(s_0 s_r s_{r-1}\cdots s_1 f\) with \(s_i=(i,i+1)\). Just before round r the occupied set is \(\{1\}\cup\{r+1,\ldots,n-1\}\). This proves the lower example for every n.

**U-1.** The computed maxima through seven are 4,8,13,19,26.  
**U-2.** Preimages and subset images yield independent search directions.  
**U-3.** Grouping by partition retains rank-deficient maps of every rank.  
**U-4.** The seeded check additionally perturbed paths and near-paths 300 times each at seven and eight states. These are finite regressions.  
**U-5.** Arbitrary 3-cycle generators would change the routing metric. They are outside this enumeration. The sharp all-n upper bound is OPEN.

### An all-size subcase from S3-P3-01 and its extension [N1]

**L0.** The Opus argument for a map moving just one vertex extends to any singular map having a pair p,q with \(f(p)=f(q)=q\), regardless of all other images. This is equivalent to a fixed point with a second preimage.

**L1.** Start by applying f to the full set. Every subsequent compression below also applies f to a set containing p and q. Therefore q is always occupied immediately after compression.

**L2.** With k holes and at least two occupied vertices, leave q occupied. If p is occupied too, compress at once. Otherwise the ball of radius k+1 around p contains at least k+2 vertices by connectivity. The holes together with q forbid only k+1. Pick an occupied vertex other than q in that ball.

**L3.** On a shortest path from p to that vertex list the hole indices \(0=h_0<\cdots<h_m\) and append the final index d. Starting with the last hole, move each hole forward to the next listed position by consecutive swaps. The next position has just been vacated by its previous hole. Every interior occupation status is restored, including q if present along the path.

**L4.** The cost telescopes to d≤k+1, after which f increases the number of holes by at least one. A remaining-cost potential after compression is \(\sum_{j=k}^{n-2}(j+2)\). Its decrease covers every routing and compression block even if several holes appear at once.

**L5.** Including the initial letter gives \(1+\sum_{j=1}^{n-2}(j+2)=n(n+1)/2-2\). The path example attains this, so the subcase is sharp. The standalone verifier checks the distance-to-compression inequality on every seven-state tree shape, ordered pair and allowable occupied subset, plus the symbolic sum. The U-1 through U-5 lenses above apply. The precise obstruction for other maps is the absence of a guaranteed occupied collision endpoint after applying f.

## P4 · A recursive row inequality [N1]

**L0.** Write M for code size, n for length and \(R_x=\sum_{y\ne x}3^{-d(x,y)}\). The surviving rational majorant gives \(R_x\le5/9\) for M at least four, hence a coefficient 28/9. Iteration gives the stronger uniform asymptotic fourth-moment coefficient **at most 3**. The one-coordinate lower example 55/18 concerns a bound over all lengths.

**L1.** In each coordinate forbid one of the two letters different from that of x uniformly and independently. At most one other word survives, since any three survivors would lack a rainbow. Thus \(\sum_{y\ne x}2^{-d}\le1\). If the nearest distance is at least two, use \(3^{-d}\le(4/9)2^{-d}\). If two neighbors are at distance one, both must differ at the same coordinate and use the two alternative letters. A fourth word cannot make a rainbow with every pair on this line. With exactly one such neighbor the bound is \(1/3+(4/9)/2=5/9\).

**L2.** Suppose M≥4 and y is at distance one from x at i. Every other word has the third symbol at i. Delete y and puncture i. No two remaining words can coalesce since any such pair with y would have no rainbow or would give the excluded complete line. No surviving triple can use i as its rainbow. Every remaining distance from x drops by one. Thus \(R_x=(1+R'_{x'})/3\). Starting with 2/3 at M=3 gives
\[
 R_x\le 1/2+3^{-(M-3)}/6.
\]
At a step with no close neighbor use 4/9 instead. The recurrence is sharp for rows. Starting from the full ternary line, prefix x with 0, make its copy with prefix 1, and prefix all other words with 2. Triples containing both copies split at the prefix, and all others inherit a rainbow.

**L3.** Here is the projection argument for complex weights. Work in the product of Klein groups with the ternary alphabet its nonzero elements. Keep a random set I of coordinates with probability 1/2 each and omit k coordinates. For a projected sum v join distinct words with this sum. At a retained nonzero block of v every incident word uses one of two letters. At a zero block each edge has equal letters. Hence for an edge and any other incident word a rainbow must occur among the omitted positions. Choose on each omitted position a forbidden letter avoiding the two ends. Exactly the edge ends among incident words avoid all these letters. Edge incidence columns therefore lie in a row restriction of the kth tensor power of the ternary inequality matrix over the two-element field. Its rank is at most \(2^k\). A spanning forest contributes at least half the incident vertex count in independent columns by leaf elimination. There are at most \(2^{k+1}\) incident vertices.

**L4.** Put \(A=\sum|a_x|^2\), let \(R_v(I)\) sum \(a_xa_y\) over ordered distinct pairs of projected sum v, and X sum \(|a_xa_y|\) over ordered distinct pairs having equal projection. Cauchy over incident vertices and grouping neighbors by projection give
\[
 \sum_v|R_v(I)|^2\le2^{k+1}A(A+X).
\]
Averaging with weight \(4^{|I|}2^k\) gives total mass \(3^n\) and collision probability \(3^{-d}\) after normalization. By \(2|a_xa_y|\le|a_x|^2+|a_y|^2\), the weighted X average is at most \(3^n A\max R_x\). Parseval on each projection, followed by the triangle inequality for the diagonal contribution \(\sum a_x^2\), bounds the normalized fourth moment by
\[
 \left(\sqrt{2(1+\max R_x)}+(5/6)^{n/2}\right)^2.
\]
Indeed a frequency survives with probability \(2^{-|v|}\), and \(\mathbb E4^{|I|}=(5/2)^n\).

**L5.** For M≥n≥3 substitute the recursive bound. For M<n use \(|S|^4\le M^2 A^2\), so the normalized ratio is at most \(n^2(5/6)^n\). This proves \(3+o(1)\) uniformly, with no growth assumption on M. The standalone checks cover all 4,879 nonempty codes through length three.

**U-1.** At n=1 the line with unit weights has ratio 55/18. Padding multiplies it by 5/6 per position.  
**U-2.** The extension realizes the row limit 1/2. Equality in the Fourier estimate is a separate problem.  
**U-3.** The coefficient 28/9 needs only a single majorization with slacks 1/9 and zero.  
**U-4.** A fixed small code has exponentially vanishing normalized fourth moment.  
**U-5.** Neither the optimal uniform constant nor the optimal asymptotic constant follows. The exponent in the original code-size problem is unchanged by this argument.

## P5 · Carry walls and two first-step lifts [N1]

**L0.** Put
\[
 V(N,m,s)=\sum_{j=0}^N {N\choose j}(-4)^{N-j}{2j\choose j}{mN+sj\choose sj},
 \quad \Delta=V(p,m,s)-V(1,m,s).
\]
Use an odd prime p, integer s≥3, and m≥0. Here N=p at depth one. The lift test is divisibility of Δ by p². Any failure also obstructs requiring Δ/N to vanish modulo N². A pass by itself does not imply that stronger condition.

**L1.** At m=0, taking the constant coefficient of \((z+z^{-1}-2)^N\) gives \((-1)^N{2N\choose N}\). For integer A≥B≥0 the quotient of \({pA\choose pB}\) by \({A\choose B}\) is a product of factors \(1+p(A-B)/j\) for \(1\le j\le pB\) prime to p. Each block's reciprocal sum vanishes modulo p by pairing. This proves agreement modulo p² including p=3. Consequently the m=0 difference vanishes modulo p².

**L2.** Subtract that baseline. The j=0 contribution cancels, and the j=p contribution agrees with its depth-zero partner by the block calculation. For 0<j<p the binomial \({p\choose j}\) supplies one p, and the upper half has another in the central binomial. For the lower half write \(sj=pc_j+b_j\), 0≤b_j<p. Reduction of \((1+x)^{p(m+c_j)+b_j}\) modulo p gives the last factor \({m+c_j\choose c_j}\). Since \({p\choose j}/p\equiv(-1)^{j-1}/j\), the remaining factor is \(w_j={2j\choose j}/(j4^{j-1})\).

**L3.** Thus \(\Delta/p\equiv\sum_{j=1}^{(p-1)/2}w_j({m+c_j\choose c_j}-1)\pmod p\). For \(m=p^h-1\) use the coefficient of \(x^{c_j}\) in \((1-x)^{-p^h}\equiv(1-x^{p^h})^{-1}\). The answer at **any** h≥1 is
\[
 \Delta/p\equiv-\sum_{p^h\nmid c_j}w_j\pmod p.
\]
This gives an exact divisibility test for arbitrary odd primes at these shifts.

**L4.** If \(p^h>\lfloor s(p-1)/(2p)\rfloor\), only zero carries are excluded. The negative sum starts at \(\lceil p/s\rceil\). At s≥p it starts at one. The last entry in each row therefore applies to every s≥p subject to the height condition.

| p | digits in order s=3,…,p | exceptions to obstruction |
|---|---|---|
| 3 | 1 | none |
| 5 | 3,3,1 | none |
| 7 | 6,0,0,0,5 | 4,5,6 |
| 11 | 9,4,4,6,6,6,6,6,4 | none |

**L5.** At m=1 the bracket is the carry itself. The local search used the recurrence \(w_j/w_{j-1}=(2j-1)(j-1)/(2j^2)\). Direct integer binomials independently give
\[
 \Delta(7,557)/557^2\equiv239\pmod{557},\qquad
 \Delta(6,1031)/1031^2\equiv238\pmod{1031},
\]
where the arguments are (s,p) at m=1. Both orders are exactly two. These are local search findings. The passing batch lift examples at (6,13) and (5,743) were baseline examples.

**U-1.** For s=p² and h=1 every carry is divisible by p. This defeats unrestricted extrapolation of the tail.  
**U-2.** The unweighted indicator of a positive carry at large h differs from the carry itself at m=1.  
**U-3.** At seven the two upper weights cancel over the indicated range. This is an explicit exception to a universal wall at every prime.  
**U-4.** Direct depth-one checks for h=1,2,3 back the table. The proof handles arbitrary heights.  
**U-5.** No inert trace assumption enters this calculation. Higher-depth recurrence or all-m lifts remain separate.

## P6 · Isotropy, symmetry and the disappearance of minima [N1]

**L0.** Use the physical potential \(\sum q_i|x-a_i|^{-\alpha}\), \(s=\alpha+2\). In the squared-distance convention divide every physical threshold below by two. Set \(v_i=a_i-x\), \(R_i=|v_i|^2\). At equilibrium \(\mu_i\propto q_iR_i^{-s/2}\) are the positive barycentric coordinates. Conversely, charges proportional to \(\mu_iR_i^{s/2}\) realize any interior point. The Hessian divided by \(\alpha\sum q_iR_i^{-s/2}\) is \(sS-I\), where \(S=\sum\mu_i v_i v_i^T/R_i\).

**L1. Why is the locus rigid?** If \(S=I/3\), the columns \(\sqrt{3\mu_i/R_i}\,v_i\) form a matrix with orthonormal rows. Its Gram matrix is the orthogonal projection off the unit vector with entries \(\sqrt{\mu_iR_i/J}\), \(J=\sum\mu_iR_i\). Hence
\[
 |a_i-a_j|^2=R_i+R_j+2R_iR_j/(3J)\quad(i\ne j).
\]
Equal apex edges force equal base radii, so pyramid isotropy lies on the axis. In a disphenoid, taking sums of two opposite-edge equalities gives \((R_1-R_4)(2+2(R_2+R_3)/(3J))=0\). Permute indices to obtain equal radii. Thus only the circumcenter is possible.

**L2. Why does symmetry also restrict all minima?** Use the variational identity in the local Riesz report §2. Its simplex argument works in dimension three. Put \(r=1-2/s\) and \(M=(\sum q_i^{1-r}\mu_i^r)^{1/r}\). Along any nonconstant interior chord, \(J=\sum\mu_i|a_i|^2-|x|^2\) is quadratic. At equilibrium \(M'/M=J'/J\). For barycentric velocity \(\xi\) and spatial velocity \(w=\sum\xi_i v_i\), direct differentiation gives
\[
 J(\log(M/J))''=2|w|^2-(1-r)\left(\sum R_i\xi_i^2/\mu_i-(J')^2/J\right).
\]
The parenthesis is \(w^TS^{-1}w\). Indeed subtract \(\mu_i J'/J\) from \(\xi_i\). This is the unique vector mapping to w with zero R-weighted sum, hence its entries are \(\mu_i v_i^TS^{-1}w/R_i\). A physical minimum requires \(sS-I\succeq0\), so the displayed second derivative is nonnegative.

At each point on the chord give \(\xi_i/\mu_i\) probabilities proportional to \(q_i^{1-r}\mu_i^r\), with mean m and central moments V,B,C of orders two through four. V is positive by nonconstant motion and \(\sum\xi_i=0\). The verifier expands the fourth derivative to obtain
\[
 \frac{M^{(4)}}{(r-1)M}
 =12V\left(m+\frac{(2-r)B}{3V}\right)^2
 +(1+r)(3-2r)V^2+(2-r)(3-r)(C-V^2-B^2/V)
 +\frac{(1+r)(2-r)B^2}{3V}.
\]
The slack is the mean square of \(Y^2-V-BY/V\) for centered Y. Thus \(M^{(4)}<0\). If a symmetry preserving the charges moved a minimum to a distinct image, their common value of M/J would be c. Along the joining chord, \(G=M-cJ\) has zero first derivatives and nonnegative second derivatives at both endpoints. But \(G''\) is strictly concave and hence positive throughout the open chord. Integrating contradicts equal endpoint slopes. Every minimum is fixed by every charge-preserving symmetry.

**L3. Why this pyramid polynomial?** The base has circumradius one and center zero, the apex height h>0, \(H=h^2\). At \(t=z/h\in(0,1)\) the base barycentrics are \((1-t)/3\) each. The two horizontal eigenvalues are \(b=(1-t)/(2(1+Ht^2))\), the axial eigenvalue \(Z=1-2b\). Thus
\[
 2Ht^2+3t-1=0,\qquad t_*=2/(3+\sqrt{9+8H}).
\]
This is the unique isotropic point for adjustable charges. For a prescribed balanced point t the physical threshold is
\[
 \alpha_{\rm crit}(H,t)=
 \max\{2t(1+Ht)/(1-t),\ (1-2t-Ht^2)/(t+Ht^2)\}.
\]
It is one at isotropy. At H=5 the isotropic fraction is 1/5 and at t=1/2 the threshold is 7. In this calculation the charges vary with the exponent to retain equilibrium.

**L4. Why does positive definiteness decide the pyramid boundary?** With equal base charges all minima are axial by L2. At a horizontal null direction towards a base vertex the cubic is nonzero because the projected base abscissas sum to zero and their cubes sum to 3/4. At an axial null, the third derivative divided by the positive gradient normalization and s is
\[
 \frac{t(s-1)}{h(1-t)}
 +\frac{(1-t)ht}{1+Ht^2}\left(3-(s+2)\frac{Ht^2}{1+Ht^2}\right)>0.
\]
Indeed \(Ht^2/(1+Ht^2)<Z=1/s\). Thus equality cannot give a minimum. For fixed apex-to-single-base charge ratio Q, no minimum exists at s≤3. For s>3 let \(t_v,t_b\) solve \(Z=1/s,b=1/s\) respectively. The strict interval is \(t_v<t<t_b\), since Z increases and b decreases. The exact existence criterion is
\[
 Q_s(t_b)<Q<Q_s(t_v),\qquad
 Q_s(t)=\frac{3t}{1-t}\left(\frac{H(1-t)^2}{1+Ht^2}\right)^{s/2}.
\]
This is the equilibrium ratio and its logarithmic derivative is \((1-sZ)/(t(1-t))\). This implicit phase condition distinguishes fixed charges from the algebraic balanced-point threshold.

**L5. Why is the disphenoid threshold global?** At the four sign-product-positive vertices \((\pm1,\pm1,\pm h)\) with equal charges the half-turn symmetries have common fixed set the origin. By L2 every minimum must be there. It is the circumcenter, with \(S=\operatorname{diag}(1,1,H)/(2+H)\). L1 therefore permits isotropy only for H=1, even allowing arbitrary positive charges. For equal charges the unique minimum exists exactly for
\[
 \alpha>\alpha_{\rm crit}(h)=\max\{h^2,2/h^2-1\}.
\]
At equality rescale the common radius to one and move by x along a coordinate of least eigenvalue. The normalized potential is the average of \((1\pm2x/\sqrt{s}+x^2)^{1-s/2}\). Its second derivative at zero vanishes and the fourth is \(-2(s-2)(s-1)(s+4)/s<0\). This excludes equality and proves a strict gap above the physical trace threshold one whenever H differs from one.

**U-1.** Physical Coulomb is the trace boundary. In squared-distance units it is 1/2.  
**U-2.** The Gram identity addresses isotropy for arbitrary charges. The chord argument uses charge-preserving symmetries.  
**U-3.** At H=1/2 and H=3 both disphenoid thresholds are 3 despite different kernel dimensions.  
**U-4.** The cubic and quartic checks prevent a semidefinite Hessian from being counted as a strict minimum.  
**U-5.** The fixed-ratio pyramid criterion does not give an elementary algebraic formula for the crossing exponent at arbitrary fixed Q. A general asymmetric tetrahedron need not have these symmetries.

## FUTURE_BACK_UNLOCKS

For Foundation-0/math0 the finite targets are the disk polynomial sign certificate, the ternary puncturing recurrence, carry tables and power-mean derivative identity. The two independent seven-state computations support a finite extremum statement for mgpai22/math. For Foundation-0/quotient-lp-bounds the moment dual supplies a necessary inequality. Integer multiplicities and sharp harmonic rounding remain an additional task. No repository changes outside this pilot are implied.
