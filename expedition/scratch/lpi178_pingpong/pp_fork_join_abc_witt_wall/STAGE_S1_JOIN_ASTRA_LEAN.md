# Stage S1_JOIN_ASTRA_LEAN — synthesis and proof audit

## Disposition

I staged the standalone package in `scratch/pr_stage/pr_math0_abc_witt_rank_wall/pkg` on `feat/witt-jet-rank-wall-and-sub7-abc-slope`. The designated repository was absent at inspection. I initialized a local staging repository with that branch and made root commit `7793cf2bc0b59f1868d24b0f7acbed47217069f1`. It has no remote and no inherited upstream history. Both identities are Ahraz Arifuddin <ahraz.arifuddin@gmail.com>. No push or PR creation occurred.

* **Rank.** The count parameter 512 is avoidable. The universal line obstruction still has exponential order in the Witt length. I proved the integer simplex inequalities directly, with an explicit prime cutoff and finite determinant budget. The square three-centre rank defect has exact dual and span certificates for 3, 5 and 7. The all-odd-prime proof is mathematical.
* **Slope.** The second fork's fixed-point lower bound is false for its stated untruncated objective. The corrected fixed-retention integer crossing is 11776 at both tested points. Charging the second degree separately in each slice gives a new feasible cost at **11733/1600**, with a rigorous finite-size reserve for ℓ ≥ 13 and p > m. The two limiting cost models exclude slopes through **7.12** and **7.02**, respectively. The rational envelopes have exact attained minima. I have not identified the exact continuous infimum or a universal lower bound over all choices of auxiliary form.
* **Cutoffs.** The original parameters with revised determinant give 85, 109, 389. The new parameters give **85, 109, 388**. The exact minima in the revised determinant inequalities and necessary lower bounds under weaker degree coupling are Lean theorems. The targets E(2) < 70, E(42) < 300 and a slope below 7 are not achieved.
* **Proof scope.** All 58 declared theorems pass kernel replay. The new finite-field matrices, cardinality obstructions, finite determinant estimates, rational budgets, finite minimax statements and height-parameter implications are formal. The analytic comparison, Witt ideal and valuation arguments, and transfer to the rational abc inequality are paper proofs using the existing external theory. There is no claim of a standalone formalization of that theory or of the resulting logarithmic inequality. No source changes were made to the pinned checkout.

## Source and fork audit

The source checked was `scratch/lpi178_pingpong/pp5_mistral_opus_pr211/scratch_r1/abc-lean`, HEAD `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`. I also used `scratch/lpi173_blitz/neon_duo_sub765_abc/build/{DiscreteGumbelProjective,Sub74ProjectiveAbc}.lean`, the binary report's separate WittBounds module, and the supplied portal and threshold reports. The external developments were read as inputs. I did not rerun their large dependency builds.

### First fork

1. The source of 512 is `New/Vojta/Abc/AuxiliaryPolynomial.lean` at the count and existence statements, and `SlopeOne.lean` at the FormBounds instantiation. With A = p^m, B = 512A, g = (ℓ+3)B, the low count is through g+256A, the input bound is strictly below g+2640A, and M = D+2900. The old loss 2997/r is rounded to 3000/r. In `WittVanishingOnLine` the base is X = 64(r+me+D+j), Y = X^(2m+7), with exponent 2^35·25·160re·(m+1) and field factor (1+log [F:ℚ])^(2^21·(m+1)). The chart estimate uses the power X² and degree budget X³. The one-denominator graph construction uses forms and integral closure in successive rounds. Its line test takes degree multiplier 6k³, error ratio k^(4s+11) and a grid side (errorRatio²)^(n+2). Substitution of this line's N back into an external k bound would be circular. The distinct maps are described below. The stock elimination degree in `JetElimination/Defs` is (bN+2)^(b+2).
2. All 20 small grid rows, the outside ranks, the three-centre trichotomy through prime 13, and all 16 length-two pole ranks agree. The direct length-two forbidden test at each translated coefficient x^i y^j is p(D−min(Dk,Mk))+k(i+pj)−pj < 0 for some 0 < |k| < p. The leading term in u₁ has degree j and the companion power of w₀ is i+pj, distinguishing equal minimum exponents. For p=2 only k=−1 binds, giving i+4j ≤ 2(M+D). A free constant already satisfies those charts when M ≥ D. The two forced orders in the separate binary experiment materially change the problem. The binary threshold tests were extended to g=36. At g=12,24,36 the pairs are (16,17), (32,34), (48,51).
3. For binary stripping the three generators are y(y+x+x²), y+x²+x³, x(x+1). Restriction to y=x²+x³ forces the middle factor if d<2g. Restriction to y=0 and y=x+x² forces the first factor when 2T<3g, since the two ordinary orders are at least g and ceil(g/2) in opposite orientations. Removing it preserves 3T−4g and 4T+d−8g. The remaining branch follows from 2T≥3g and d≥2g. Products realize the region by the generator theorem below. The Lean proof covers the cone and ceilings, leaving the polynomial restrictions to this argument.
4. The line lower proof is strengthened below with the explicit p−1 ≥ (q+1)m condition at order A. At fixed positive integer δ the dimension ratio actually tends to (sum from i=1 to Nδ of i^m) divided by **sum from i=1 to δ of i^m**, for m≥1. The first fork's denominator δ^m omits the other top-digit layers of the strict local count. For m=1 the exact ratio at δ=1 is N(N+1)/2+(N+1)/p as reported. The fixed-order theorem here only uses δ=1. For uniform δ the obstruction and the one-point gap survive.
5. The homogeneous-power obstruction also survives with its more limited scope. Give the first m digits of Z the costs (j+1)p^j in a polynomial of budget MA. Imposing ordinary weighted jets through weights below ceil(A/K) at q centres leaves a kernel for q < (KM)^m/m! at sufficiently large p by the simplex bounds. Homogenize via Y₀^(MA)F(X/Y). Multiplication in digit j has leading term Y₀^(p^j)Z_j and lower Z terms homogeneous of weight p^j. Induction bounds the denominator by Y₀^((j+1)p^j). Division near (a,1) sends displacements to (U−aV)/(1+V) with digit j of order at least p^j. Raising to K gives order A on the scalar rays, each forcing a distinct linear factor in any first-coordinate relation. Since N>40mr≥80m, this gives the 80^m floor, hence E≥73 and ≥369 at the older indices 2 and 42. The refined ℓ floor at 42 gives ≥367 by this weaker argument. No auxiliary chart constraint was imposed on this counterexample.
6. For the determinant I checked the admissible-row exchange, the retained-ring expansion and the earlier descent interfaces in `JetElimination/{Eliminant,Main}`. The free parameter N in `WittVanishing/Main.lean` lines 228–235 really is an independent prime cutoff. In the projective proof the specialized ratio call is at lines 1640–1647. The modified prime cutoff and determinant argument are required. The old dyadic certificate alone does not imply the new determinant bound. The old table reproduces exactly below.

### Affine reduction

Take $D\ge2,\ \ell=4D-2,\ m=2^\ell,\ r=256D,\ M=D+1,\ p>r$. Use $B=A/4,\ i=\lceil B/3\rceil,\ t=DA+i+1,\ u=MA-i$. Count unknown weights below $u$ and kill weights below $t$ at both centres. On the rest, positive $k\ge2$ costs two families and negative $k$ costs one. Indeed in the negative chart translate the companion by the polynomial $U^{|k|}$, keeping the same clearing exponent. Positive one and zero are free. The slice cutoffs are $DA+k(d-DA)$ or $DA+|k|(MA-d)$. Level preservation and the slice implication apply with real inverse temperature. For the latter use the exponent $A+k$ prime to $p$ and invert it modulo $A$. The remaining $A$th Witt power is Teichmüller, and localization at the independent companion first digit preserves divisibility by $U_0$. 

For $z=2^{-1/3}$ the exponential maximum tail bound and summation over distances above $i$ give normalized pole charge at most $[3(-\log(1-z))-2z]/(4\log2)$. Cubing gives $79/100<z<4/5$ and $5^3<2^7$. For the mean omit the last digit and use $1/(e^x-1)\ge1/x-1/2$. With the harmonic bound below this gives $\mu/B\ge\ell+0.57/L_+-1/(64L_-)-2/256>\ell+0.79$. Here $L_-,L_+$ bound $\log 2$ within 0.69 and 0.694. The excess tail twice costs at most $(2/5)/L_-$. From $2t-u\le(\ell-1)B+5$ and $B>10000$ the normalized signed cost is below $(5+5798+11809-10000-7900)/10000<0$. The tighter first-fork slack using its own eight-term bounds was $415745922992206431651791633/12132160185273600877955584000$. This gives the affine auxiliary by level filtration. The common height step, with its discriminant and height hypotheses, loses $1/D+97/r=353/[64(\ell+2)]$, better than the old rounded expression on the progression from 18. The leading coefficient of **D** drops by 2048 and the chart range drops by more than eight. Truncating to the previous progression point and raising by the normalizing prime power works at intermediate lengths. None of these arguments proves a minimal D or shrinks m itself.

### Second fork

I inspected the recovered memo, both search scripts specified there and the failed output. I preserved the original artifacts and replaced the affected calculations in the independent verifier.

* The archived six-block rational margin is correct, 40121/12500 versus 256863/80000, difference 443/400000. The transfer to another C requires controlling finite rounding and the changed trim and pole costs.
* At w=7/25, c=2w, separate outward rounding of twice w gives a negative lower endpoint for a width which is exactly zero. The corrected calculation forms c−2w before interval multiplication. In the old trim quadrature the argument exp(−(2a+b−g)) increases with g, so the old interval endpoints are reversed. For minimum saving the integration extends to infinity, since Gumbel variables can be negative. Stopping at a supplies only a lower bound. The old lower-endpoint bisection cannot certify feasibility. The global queue also excluded 0<w<1/64, with no proof for that strip. The exploratory floating search supplies no certificates.
* The corrected continuous constant-retention crossings at (69/32,9/32) and (43/20,7/25) respectively lie between 12058359/1638400 and 301459/40960, and between 12058319/1638400 and 24116639/3276800 in slope units. The reported lower bound 4047007233543/549755813888 exceeds even the first upper endpoint by 4465135139/2748779069440. At both points 11775 fails and 11776 succeeds. For uniqueness, differentiate the normalized strip in its width. Its boundary alone contributes at least exp(−2q), and the normalized low derivative is at most q exp(q) h₀. Here q<1/5 and h₀<3/2, so the difference is strictly positive. The normalized static pole term is independent of width. Thus endpoint sign certificates locate the first crossing.
* The improved varying-retention certificate uses the actual second degree from `DiscreteGumbelProjective.lean` lines 1594–1700 before replacing it by the uniform maximum in the pole sum. Use the actual geometric distribution at that point, before the older coarse rounding inequality. The following development details the new proof and its limits.

## Detailed mathematical synthesis



The package proves integer theorems about weighted jet dimensions, explicit finite-field matrices, rational projective cost estimates and height parameters. It uses Lean 4.36.0 with only Init. The accompanying mathematical argument connects these results to Witt polynomials, exponential distributions and the existing projective abc argument. The formal statements stop at the certificates. There is no formal theorem here about real logarithms of radicals.

| Family | Differential power D | Excess C in M = 2D+C | Slope 2C/3200 | E(2), E(5), E(42) |
|---|---|---|---|---|
| Original parameters, revised determinant | 3200ℓ+6900 | 11799 | 11799/1600 | 85, 109, 389 |
| Varying second-coordinate cost | 3200ℓ+6880 | 11733 | 11733/1600 | 85, 109, 388 |

The last column gives exact minima within the specified revised determinant inequalities. With the weaker requirement of paying for any universal degree bound the corresponding necessary exponents are 84, 108, 388 and 84, 108, 387. These lower bounds concern a proof method. They impose no lower bound on the truth of abc. The new slope is below 22/3. For the two explicit limiting product-distribution cost tests below, slopes through 178/25 and 351/50 respectively are impossible. The exact optimizers of the continuous problems remain undetermined.

## The rank question

Write $A=p^m$, $n=m+1$ and $|\alpha|=\sum_{j=0}^m p^j\alpha_j$. The affine choice $512(\ell+3)$ sets a differential power and a chart range. The auxiliary coefficient equations, interpolation jets, and the determinant for elimination have distinct dimensions.

For a list of positive weights write $H(g)$ for the number of monomials of weight strictly below $g$. The matrix on a line is
$$
J_{(a,I),\alpha}=[U^I](a+_W U)^\alpha,\qquad |I|<g,\quad |\alpha|\le T .
$$
It has $qH(g)$ rows at $q$ centres, and $H(T+1)$ columns. Polynomial coordinates remain independent even over finite fields. For $T\ge qg-1$ and distinct first digits the map is surjective. Interpolate successively, multiplying the next correction by the product of the preceding first-coordinate linear factors to power $g$. This product is a unit in the new local quotient. Divide by it there and translate the representative of weight below $g$ back. Weighted translation preserves the filtration.

The list entries in Count are weights minus one. For $h$ weights, sum $W$, and $P=h!\prod w_j$, the finite-difference theorem gives
$$
g^h\le P H(g)\le(g+W)^h \quad(g>0).
$$
The recursion separates monomials divisible by the leading variable. Thus $q<N^n$ precludes injectivity at $T=Ng$ for some $g=\delta A$. One explicit choice is $\delta=(q+1)nW+1$. The formal collision theorem encodes coefficient strings as integers below $p^{H(T+1)}$ and works even for nonlinear tests. Subtraction gives a nonzero kernel vector for linear jets. Extension of scalars preserves ranks by minors.

At $g=A$, split off the top digit. At least $\sum_{j=1}^N H_{<m}(jA)$ columns remain, where the subscript keeps the lower digits. The weights below $A$ sum to $(A-1)/(p-1)$. The theorem witt_fixed_order gives collisions for every $q<\sum_{j=1}^N j^m$ once $p-1\ge(q+1)m$. For $m\ge1,\ N\ge2$ one may take $q=N^m$. Distinct first digits force degree at least $q$ in any nonzero univariate eliminant. The example extends to several vectors by allowing their other entries to vary freely over the infinite base field.

### A square matrix with a defect

For $g=p$, $T=2p-1$, and three consecutive centres, only $x=X_0,y=X_1$ occur. Rank supplies explicit duals for the first $3p-1$ columns and an expansion of the last column for $p=3,5,7$. Both identities are checked against the integer carry law. The verifier uses independent Gaussian elimination on the full matrix.

Here is the general odd-prime argument. Translate to $-1,0,1$. Vanishing at zero leaves $x^p C(x)+y B(x)$ with both ordinary degrees below $p$. Modulo $(x-a)^p$ the second coordinate becomes $(a+(x-a)^p-x^p)/p$, computed integrally before reduction. At 1 this is $\sum_{i=1}^{p-1}x^i/i$ and at minus one it is the negative reflection. Use $x^p=a$ in the two quotients. Eliminating $C$ gives a skew matrix with diagonal zero and off-diagonal entries $(1-(-1)^{i-j})/(i-j)$ for $0\le i,j<p$. Each opposite-parity block is Cauchy and has all square minors nonzero. Indeed a sum of $s$ simple fractions vanishing at $s$ distinct nonpoles has numerator of degree below $s$, forcing all residues to vanish. There is one extra even column. The one-dimensional kernel has every even entry nonzero. This proves rank $3p-1$. Removing the last column kills the kernel. Adding $x^{2p}$ supplies the missing direction by skew symmetry and the nonzero constant entry. Four consecutive centres would force translation invariance of the leading $y$ coefficient up to scalar, impossible for degree $p-1$ by comparing the top two terms.

For the independent binary support cap $d$ the region is $4g\le3T,\ 2g\le d,\ 8g\le4T+d$. The package proves the equivalence to the integer cone of the three generators with cost triples $(3,4,8),(2,3,4),(1,2,2)$ and the ceilings $\lceil4g/3\rceil,\lceil7g/5\rceil$ for free $d$ and $d=T+g$. The polynomial stripping argument is separate. The verifier checks orders 1 through 36.

## From determinant dimensions to elimination

For retained lower coordinates $S$, the columns are all outside exponents $\beta$ of weight at most $d$. Rows are the coefficients of $Y^\alpha u(X+_W Y)$ at these exponents. There is an identity submatrix from $u=1,\alpha=\beta$. The unshifted outside monomials also give a unitriangular matrix by weight. Full rank of the allowed family does not ensure that every selected determinant survives specialization.

Here is the additional argument needed to interpret the determinant budget. Use the standard Witt disc convention in which type $(y,z)$ means weight at most $y$ and log norm at most $y\sigma-z\rho$ on every specified disc. Suppose an ideal generated by type $(\gamma,\gamma/R)$ polynomials meets the retained ring nontrivially, with $R\ge1$. Fix a nonzero witness $F=\sum v_i g_i$ and put $L=\gamma+\max_i\mathrm{wt}(g_i)$. Take $d>L$ and rows as above with $u$ of type $(y,y/R)$ and $y+|\alpha|\le d$. Choose a basis minimizing the sum of the pairs $(d-y,|\alpha|)$ lexicographically over the fraction field. Exchange shows that every cheaper row is spanned by selected rows no dearer than itself.

Replacing shifts by the unshifted polynomials $uX^\alpha$ changes rows by earlier rows only, by the leading displacement term. Expansion in outside monomials factors the new matrix through the unitriangular matrix above, so its nonzero determinant is retained. Each row has $y+|\alpha|\ge d-L$. Otherwise multiply by $F$, constant in these displacements, and expand the $g_i$ in Taylor series. Every resulting row of $u v_i$ is cheaper and still fits the cutoff, contradicting independence.

The derivative in a column of weight $b$ costs $b-|\alpha|$ when nonzero. Hence the entry has weight at most $d-b$ and log norm at most
$$d\sigma-((d-L)/R-b)_+\rho.$$
Use the ordinary weight bound when the positive part vanishes. At integer $z=(d-L)/R$ the determinant gains order $U(z)=\sum_\beta(z-|\beta|)_+$. This is precisely the strict count with one extra unit weight. Its exact weight costs at most $U(d)$ and the disc estimate costs $d H(d+1)$ on the outside list. Theorems cutoff and determinant_budget show that for $R=N+1/a$ with $a>2(N^{h+1}+1)(h+1)$, $h$ outside digits, one can take $x=L+1+W,\ z=ax,\ d=Nz+x+L$. The two costs are strictly below
$$
(N^{h+1}+1)U(z),\qquad (h+1)(N^{h+1}+1)U(z)
$$
respectively. For the disc application one can instead use integer $R=N+1$ and take $z$ large. The same volume inequalities give cost ratio tending to $(h+1)R^{h+1}$.

To supply the ideal witness for a nonzero $Q$ of weight at most $\gamma=N\theta$, reserve $\lambda=1-N/R$ of the order. Retain one extra minimal missing digit, invoke the standard lower-set eliminant theorem with $N_0=\lceil hN/\lambda\rceil$ and $p>(N_0+2)^{h+1}$, then apply its derivative-ideal consequence. The resulting ideal uses derivatives of weight below $h\gamma/N_0\le\lambda\theta$. They have the required type by the Hasse derivative estimate. This uses the lower-set and ideal theorems of the underlying Witt theory, outside the standalone development.

On a line $h=m$ and exact roots have multiplicity at least $z$ in the determinant. For $p>N^n$ this gives at most $N^n$ projected roots. Combined with the obstruction the least consecutive-centre count for all positive normalized orders lies in $[N^n,N^n+1]$ at sufficiently large primes. For $m=0$ ordinary multiplicity gives $N+1$. The general one-point gap remains open.

For two vectors $h=2m$ and $N>2m$, choose $R=N+1$ and $C_*=(N+1)^{2m+2}$. The ratio is strictly below $C_*$. At a valuation of positive size $\sigma$ use $\theta=A,\rho=Y^2\sigma$. The low-coefficient decay bound and the ordinary high-weight bound supply the disc condition also after constant simultaneous Teichmüller scaling, by homogeneity. Interpolate in the scaling constant over the infinite constant field. A nonzero homogeneous component of the retained determinant has degree at most $C_* z$ and log value at most $(C_*-Y^2)z\sigma$. Divide by the second first digit to that degree. Its inverse costs at most $\sigma$ per power. If $Y^2>2C_*$ the resulting nonzero univariate polynomial has strictly negative log value at the ratio. A ratio of norm above one would give a unique dominant leading term. At zero size the ratio bound is immediate. This replaces the ratio argument and uses the free prime cutoff of the atlas theorem, enlarged to include the earlier descent.

## Projective calculation

Let $L=\log 2$, $B=3200 A$, $\beta=L/B$, $m=2^\ell$, $D=3200(\ell+d)$ and $M=2D+3200c$. Trim each component to have both weights at least $H=(D+3200w)A$. Use
$$
q=2^{-d-w},\quad z=2^{-w},\quad t=(c-2w)L,\quad b=e^{-t},\quad v=qb.
$$
Here $d\ge0,\ w>0,\ t\ge0$. In the limiting product model each centred higher weight has distribution $F(s)=\exp(-e^{-s})$. Integrating feasible first-coordinate allocations gives the available strip $I$ and middle-puncture low cost $J$ in natural units
$$
I=\int_0^t e^{-q e^{-s}-v e^s}\,ds,\qquad
J=\int_0^\infty e^{-q e^s-v e^{-s}}\,ds .
$$
Indeed the two-coordinate unknown count fixes the sum of the first exponents and their individual lower bounds. At a fixed split the two higher weights must independently fit. For the middle low set integrate the split below the left endpoint, with the entire negative tail. Equivalently $I/L$ is the width minus twice the mean excess plus the trim saving, and $J/L$ is mean deficit minus the minimum saving.

For $a_k=q z^{k-1}$ the older constant-retention pole estimate is
$$P_0=e^{-v}\sum_{k\ge2}\operatorname{Ein}(a_k)/k.$$
The improved test uses the actual second degree at each split, keeping the first coordinate between the two trim endpoints,
$$P_1=\int_0^t e^{-v e^s}\sum_{k\ge2}(1-e^{-a_k e^{-ks}})\,ds.$$
Here $\operatorname{Ein}(x)=\sum_{j\ge1}(-1)^{j+1}x^j/(j\,j!)$. The margin is $I-J-3P$. The multiplier 3 pays all punctures. The transforms at zero and infinity preserve the trim up to exchange. At the middle puncture the second degree stays at least $H$ and the low tests remove first degrees below $H$. After those tests each pole slice has a definite second weight $MA-H-j$ for first degree $H+j$. The slice map preserves that second degree. For $k\ge2$ the first higher-weight cutoff is $DA+k(3200wA+j)$. This gives exactly the varying argument above with $s=\beta j$. The charts 0 and 1 cost nothing. The slice cost may be imposed conditionally on low tests by applying it to each multihomogeneous component. This is the same sufficient pullback criterion as in the existing two-variable construction.

### Finite certificate

Take $d=43/20,\ w=7/25,\ c=11733/3200$. The relevant exponents of two for $q,z,v,b$ have magnitudes $243/100,7/25,17717/3200,9941/3200$. Integer powers enclose each to one part in $10^9$ in absolute error. To enclose $L$ sum $2\operatorname{atanh}(1/3)$ through degree 19 and use the geometric tail. For Euler's constant use
$$
1/(2(n+1))<H_n-\log n-\gamma<1/(2n).
$$
Indeed successive differences are the integral of $(1-s)/((n+s)(n+1))$ on $[0,1]$. Bound the first factor of the denominator by either endpoint and sum, using the integral lower bound on the sum of inverse squares. The formal arithmetic uses $n=64$.

Write $A_j=(1-b^j)/j$ for $j>0$ and $A_0=t$. Reflecting about the strip midpoint, the moment of order $j$ for the trim integrand before exponentiation is
$$\sum_{i=0}^j {j\choose i} q^{\max(i,j-i)}v^{\min(i,j-i)} A_{|j-2i|}.$$
Use the Taylor lower polynomial through degree five for $I$. For $J$ put $h_j=\int_0^\infty e^{-q e^s-js}ds$. Substitution and integration by parts give
$$
h_0=-\gamma-\log q+\operatorname{Ein}(q),\qquad
j h_j=e^{-q}-q h_{j-1}.
$$
The identity for $h_0$ follows by differentiation with the integration constant from the mean of the standard Gumbel law. That mean is $\gamma$ by representing the maximum of $m$ independent exponentials by its independent spacings and using the coupling below. Use $J\le h_0-v h_1+v^2h_2/2$, increasing in $h_0$ after substitution. Truncate Ein at degree five from above.

For $P_1$ use the nonnegative upper polynomials $1-e^{-a}\le a-a^2/2+a^3/6$ and $e^{-y}\le1-y+y^2/2$. Integrating against $e^{-ns}$ in the second estimate gives $A_n-v A_{n-1}+v^2 A_{n-2}/2$ for $n\ge2$. Use $k=2,\ldots,40$ and bound the rest by $qz^{40}/(41(1-z))$. These estimates and outward integer rounding give
$$
10^6 I\ge1849545,\qquad 10^6 J\le1271782,\qquad 10^6 P_1\le192371.
$$
The certified remaining margin is at least $650/10^6>5/8192$. The independent rational verifier uses longer alternating series for the first two integrals. Its varying-retention interval encloses a conservative margin after charging the cubic pole estimate.

### Transfer to finite digits

Here is a bound on the errors for $\ell\ge13$ and $p>m$. Normalize the higher weight by multiplying by $\beta$ and subtracting $\log m$. Under exponential level weights the $j$th contribution before centering is an independent rate-$j$ exponential rounded down to a multiple of $\beta p^j$. The unrounded sum has the law of the maximum of $m$ unit-rate exponentials by ordering the sample and using memorylessness. Its centred version can be coupled to $G=-\log Z$ for a unit-rate exponential $Z$ by taking
$$
G+\log\frac{Z/m}{1-e^{-Z/m}} .
$$
The increment lies between zero and $Z/(2m)$, since $2\sinh(u/2)\ge u$. The expected rounding loss is at most $1/m+\epsilon$, where $\epsilon=\beta A/(p-1)<1/(100m)$. Charge the entire last digit by its mean and the others by their mesh. Both comparisons hold in a common coupling by taking the uniform quantile of the unrounded sum.

* The strip length loses at most $1/m$ by the separate one-sided Lipschitz bounds in both variables. The inclusive lattice count times $\beta$ dominates the length.
* The low length increases by at most $2/m+2\epsilon$. Counting integer splits strictly below $H$ costs at most an extra $\beta$.
* For the pole tail let $y=a_k e^{-ks}\le1/5$. Ignoring rounding gives probability at most $1-(1-y/m)^m\le (1+1/(4m))(1-e^{-y})$. This follows from $\log(1-u)\ge-u/(1-u)$ and concavity of $1-e^{-y}$. For retention discard the last digit, using the maximum law with $m-1$ samples and rounding loss at most $\epsilon$ in the others. For $u=v e^s\le1/5$ the probability is at most $\exp(-(1-1/m)e^{-\epsilon}u)\le(1+1/(4m))e^{-u}$. The latter inequality follows from $\exp(x)\le1/(1-x)$ for $0\le x<1$. The product increases by at most a factor $1+1/m$. Each summand decreases in $s$, so the two-endpoint-inclusive rectangle sum costs at most its integral plus $\beta a_k$. Here $\sum a_k=qz/(1-z)<1$ and $\beta<1/(100m)$. Thus the extra cost over three punctures is at most $3(P_1/m+2\beta)$.

The sum of errors is below $5/m$. Strict weighted excess implies an actual nonzero polynomial. The linear tests preserve level filtration, so sum cumulative integer dimension differences with weights $(1-e^{-\beta})e^{-\beta j}$ over levels $j$. A positive sum forces a positive level difference. At that level all higher tests vanish automatically. This last step uses the Witt pullback filtration, rather than an assumption of independence of equations.

### Two minimax obstructions

The following proof explains the continuous scope of the finite envelopes. Normalize the margin by dividing by $e^{-v}$. The low cost is at least
$$
h_0\ge-\log q-\gamma+q-q^2/4 .
$$
For a proposed upper bound $c_*$ let $T=c_*L+2\log z$. Feasibility implies $0\le t\le T$. For constant retention, $I/e^{-v}$ increases with strip width and $P_0/e^{-v}$ is fixed. For varying retention write the normalized strip minus its three pole charges as
$$
\int_0^t \exp[-q e^{-t}(e^s-1)]\,
\left(e^{-q e^{-s}}-3\sum_{k\ge2}(1-e^{-a_k e^{-ks}})\right)\,ds .
$$
If positive, this increases on extending the width. The bracket increases and is positive at the right endpoint. On the old interval the ratio of new to old weights is increasing and at least one. Split at the possible sign change to see the old integral does not decrease. Thus both tests may use width $T$ for the upper estimate on the surplus before the low charge.

At $T$ the normalized unknown integrand is $e^{-q f(s)}$ with $f=e^{-s}+e^{s-T}-e^{-T}$ between 0 and 1. Its integral is at most
$$T-q(1-q/2)B,\qquad B=2-(2+T)e^{-T}.$$
The constant pole charge after normalization is at least $q(1-q/4)\sum_{k\ge2}z^{k-1}/k$. For the varying charge write $h=e^{-T}$. Using $1-e^{-y}\ge y-y^2/2$ and keeping the full quadratic loss, the normalized term for $k$ is at least
$$
\frac{a_k}{k}\big(1-h^2-qh(1-h)^2-q/4\big).
$$
Indeed the expectation of the decreasing function $\mathbf1_{s\le T}(1-qh(e^s-1))$ under a rate-$k$ exponential is smallest at $k=2$. Direct integration there gives $1-h^2-qh(1-h)^2$. The quadratic loss is at most $a_k^2/(4k)$.

Use $c_*=89/25$ or $351/100$ respectively. Divide $z$ into cells $[i/80,(i+1)/80)$ starting at $i=22$, sufficient by $T\ge0$. In a cell put $u=i/80$, $h'=100/(1131u^2)$. Since $B$ increases for nonnegative width, it is bounded below by
$$
\max(0,2-(243/100+2u)h').
$$
Use width $(7/2)L+2\log u$, $\log u\le u-1$ and $2^{7/2}>1131/100$. When that reference width is negative the displayed lower bound is zero. For $q\in[l,r]$ retain a fraction
$$
\eta=\max(0,1-((h')^2+r h'(1-h')^2)/(1-r/4))
$$
of the constant pole lower bound in the varying case. This follows since $h\le h'$ and $h^2+r h(1-h)^2$ increases on $[0,1]$ for $0\le r\le1$. If $h'>1$ take zero. In the constant case take $\eta=1$.

Let $A'=1+3\eta\sum_{k=2}^{24}u^{k-1}/k$, rounding the terms and coefficients down as in the code. Feasibility requires
$$
-\log q + (A'+B)q -(A'+2B)q^2/4 < T+\gamma .
$$
The chord of this quadratic part on $[l,r]$ is $Cq+O$ with $C=A'+B-(A'+2B)(l+r)/4$ and $O=(A'+2B)lr/4$. Since $C>0$, the minimum of $-\log q+Cq$ on positive arguments is $1+\log C$. Hence the score
$$
C(1+O+O^2/2)/((i+1)/80)^2
$$
must be strictly less than $2^{c_*} e^{\gamma-1}$. The checked exact minima after flooring scores in units of $1/10000$ are 77456 and 74854. The upper guards are $(11795/1000)(656/1000)$ and $(114/10)(656/1000)$ respectively. Both contradict feasibility. For varying retention the code skips cells with $l\ge(i+1)/80$ since $q\le z$. The results concern the displayed product models with a common symmetric trim, and allow all real parameters in that domain. They do not exclude other level profiles, stronger rank estimates, or other auxiliary families.

## Threshold interpretation

For an index $s$ corresponding to the multiplier $1+1/(s+1)$, use
$$
D=3200\ell+d_0,\quad M=2D+C,\quad
r=\left\lceil\frac{8D(s+2)}{D-C(s+2)}\right\rceil,\quad
K=\left\lceil\frac{(20(r+m)+1)r}{D}\right\rceil ,
$$
requiring $D>C(s+2)$. Put $N=KM$, $u=\lceil\log_2(N+1)\rceil$, $y=1+(m+1)u$, $Y=2^y$, and $b_*=2^{35}\cdot25(15r+18)(m+1)$. The sufficient exponent is $\lceil\log_2(b_* y)\rceil$. The formal theorem sufficient checks depth, width, multiplier, clearing, determinant and height inequalities from each short witness.

The lower comparison only needs $Y^2>N^m$ and $Y^{b_*}\le2^{2^E}$, hence $2^{E+1}>b_* m v_0$ for $2^{v_0}\le N$. For $Y^2>(N+1)^{2m+2}$ one gets an extra bit. The six floor theorems cover all integers $\ell$ with positive gap, treating initial values separately and using $r\ge8(s+2)$ on the entire tail. The weaker homogeneous floor uses $Y^2>80^m$ and forces $E>2\ell+46$. In particular the two requested point targets cannot be met under that condition. For the asymptotic upper bound choose the least admissible $\ell\ge13$. The positive integer gap gives $r=O((s+2)^2)$ and $u=O(\ell+\log(s+2))$. The other degree tests hold eventually because $Y$ dominates every fixed power of $m+r+D$. Thus $E=2\ell+O(\log(s+2))$. The lower comparison gives the same leading coefficient.

To apply the arithmetic argument for coprime positive integers with $a+b=c_{\rm abc}$, use the two-vector auxiliary with power $K$, and the ratio proof above. The chart multiplier uses $K(D-Dk)+(r+m)$. The local rounding estimate, averaged, costs at most $6D h/r+2D$ beyond the radical and local order terms, where $h=\log c_{\rm abc}$. With $a\le b$ the order sum is $\log b+2h\ge3h-1$. Under the contradictory height assumption, $3D\le D h/r$ and the slope inequality leaves at least $Dh/r$ per power beyond $Mh$. The scale-height loss is at most $20(r+m)h$. The condition on $K$ leaves surplus at least $h$. The existing direct projective atlas argument with height parameter $Y^2h$ then gives the contradiction for
$$
h>(1+1/(s+1))\log\operatorname{rad}(abc_{\rm abc})+2^{2^E}.
$$
This inference uses the existing arithmetic and Witt theory and the mathematical extensions described above. The result in Lean is sharp_boundaries for the parameter inequalities.

## Reproduction

Run the following from this directory.

~~~sh
lake build --wfail
lake env leanchecker -v WittWall
for module in Count Rank Budget Envelope Retained Threshold
do
  lake env leanchecker --fresh "WittWall.$module" || exit 1
done
lake env leanchecker --fresh WittWall
python3 -I -B verify_abc_witt_wall.py
python3 -I -O -B verify_abc_witt_wall.py
python3 -I -B -W error verify_abc_witt_wall.py
~~~

The verifier builds translations by integer ghost recursion and uses one bitmap per residue in Gaussian elimination. Each jet row of the report gives $p,m,g,T$, dimension, rows per centre, ranks for consecutive centre counts and outside rank. Each threshold row gives $C,s,E,\ell,r,K,u$, the previous dyadic schedule at that tuple and the universal floor. The verifier has no package dependency or input data files.

## Verification receipt

The default Lake package has no dependencies, its toolchain is pinned to 4.36.0, and warningAsError is true. The final build with --wfail passed all 16 jobs. Verbose replay covered WittWall and all six imported modules. Individual fresh replays of Count, Rank, Budget, Envelope, Threshold, Retained and the final WittWall root passed. The saved fresh logs are work/replay.log and work/lastfresh.log. The standalone checker must receive a module name. An exploratory invocation with --help before the package was built exited 139. All module replays used explicit targets and succeeded.

The axiom queries in work/Audit.lean were generated from every declared theorem and run with -DwarningAsError=true. Of 58 declarations, 12 use no axioms, 5 use only propext, 24 use propext and Quot.sound, and 17 use those two and Classical.choice. There are zero custom axioms, proof placeholders or native proof shortcuts. The matrix rank statements use explicit dual and dependence identities in place of an imported linear algebra library. The envelope minima refer to the integer scores, and the real-variable proof is above.

The three independent verification runs completed with exit code zero. Pairwise byte comparisons passed. The verifier SHA-256 is 739f7b879bb3db25ee9d742ffc6f94095c531b207ae47adb86f474c969fa1d6b. The common stdout SHA-256 is fbe2fb77ec17196ec6808dbaeb1ce635e9d6cd8b16e145356a58c7777cfeed4a. Arithmetic uses integers and fractions. The source checks its syntax tree for disallowed literals and bare assertions. The script reads no Lean declarations, prior scripts or generated tables. Separate bitmap and dictionary elimination implementations agreed byte for byte during development.

The local commit contains 13 files. Whitespace, identity, tracked build artifacts and leak scans passed. No object files are tracked. The pre-existing exploratory scripts remain outside the staging repository.

### All theorem names and axiom dependencies

~~~text
'WittWall.affine_budget' does not depend on any axioms
'WittWall.affine_progression' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittWall.boundary_of' depends on axioms: [propext, Quot.sound]
'WittWall.sharp_boundaries' depends on axioms: [propext, Quot.sound]
'WittWall.Budget.log_and_harmonic' does not depend on any axioms
'WittWall.Budget.exponential_inputs' does not depend on any axioms
'WittWall.Budget.moment_tail' does not depend on any axioms
'WittWall.Budget.moment_bounds' does not depend on any axioms
'WittWall.Budget.projective_budget' depends on axioms: [propext, Quot.sound]
'WittWall.count_zero' depends on axioms: [propext, Quot.sound]
'WittWall.power_step' depends on axioms: [propext, Quot.sound]
'WittWall.volume' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittWall.gap' depends on axioms: [propext, Quot.sound]
'WittWall.dimension_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittWall.collision' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittWall.line_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittWall.slices' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittWall.fixed_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittWall.digit_length' depends on axioms: [propext]
'WittWall.digit_mass' depends on axioms: [propext, Quot.sound]
'WittWall.witt_fixed_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittWall.residual_step' depends on axioms: [propext, Quot.sound]
'WittWall.determinant_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittWall.cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittWall.Envelope.all_cells' does not depend on any axioms
'WittWall.Envelope.lookup' depends on axioms: [propext, Quot.sound]
'WittWall.Envelope.minimum' depends on axioms: [propext, Quot.sound]
'WittWall.Envelope.attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittWall.Envelope.minimax' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittWall.Envelope.bin_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittWall.Envelope.chord' depends on axioms: [propext, Quot.sound]
'WittWall.Envelope.calibration' does not depend on any axioms
'WittWall.Envelope.slope_barrier' depends on axioms: [propext, Quot.sound]
'WittWall.Jets.rank_three' depends on axioms: [propext]
'WittWall.Jets.rank_five' depends on axioms: [propext]
'WittWall.Jets.rank_seven' depends on axioms: [propext]
'WittWall.Jets.square_defect' depends on axioms: [propext]
'WittWall.Jets.ceilings' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittWall.Jets.generators' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittWall.Retained.checked' does not depend on any axioms
'WittWall.Retained.minimax' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittWall.Retained.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittWall.Retained.calibration' does not depend on any axioms
'WittWall.Threshold.parameters' depends on axioms: [propext, Quot.sound]
'WittWall.Threshold.floor_at' depends on axioms: [propext, Quot.sound]
'WittWall.Threshold.tower_floor' depends on axioms: [propext, Quot.sound]
'WittWall.Threshold.floor_11799_2' depends on axioms: [propext, Quot.sound]
'WittWall.Threshold.floor_11799_5' depends on axioms: [propext, Quot.sound]
'WittWall.Threshold.floor_11799_42' depends on axioms: [propext, Quot.sound]
'WittWall.Threshold.floor_11733_2' depends on axioms: [propext, Quot.sound]
'WittWall.Threshold.floor_11733_5' depends on axioms: [propext, Quot.sound]
'WittWall.Threshold.floor_11733_42' depends on axioms: [propext, Quot.sound]
'WittWall.Threshold.sufficient' depends on axioms: [propext, Quot.sound]
'WittWall.Threshold.original_witnesses' does not depend on any axioms
'WittWall.Threshold.refined_witnesses' does not depend on any axioms
'WittWall.Threshold.slope_floor' depends on axioms: [propext, Quot.sound]
'WittWall.Threshold.homogeneous_floor' depends on axioms: [propext, Quot.sound]
'WittWall.Threshold.slope_comparison' does not depend on any axioms

~~~

### Complete verifier output

~~~text
constant 69/32 9/32 11775 -298520605279/2000000000000000 -1492303885523/10000000000000000
constant 69/32 9/32 11776 103949361983/2000000000000000 8125717977/156250000000000
constant 69/32 9/32 11779 1639245762473/2500000000000000 3278641094869/5000000000000000
constant 69/32 9/32 11799 46812371276349/10000000000000000 4681267041113/1000000000000000
slope bracket 69/32 9/32 12058359/1638400 301459/40960
constant 43/20 7/25 11775 -1413137000289/10000000000000000 -14128378471/100000000000000
constant 43/20 7/25 11776 11969538027/200000000000000 14969401357/250000000000000
constant 43/20 7/25 11779 663350618123/1000000000000000 6633805333393/10000000000000000
constant 43/20 7/25 11799 4687421364433/1000000000000000 46874512791377/10000000000000000
slope bracket 43/20 7/25 12058319/1638400 24116639/3276800
varying retention certificate (Fraction(1362620749323, 2000000000000000), Fraction(7140576196877, 10000000000000000)) reserve 5/8192
affine slack 33662144348462437227547753300754143/1002810200478892715077217346528464000
constant retention envelope 290 (77456, 64, 20, 30)
varying retention envelope 294 (74854, 63, 20, 30)
threshold 11799 0 68 6 167 30 21 68 67
threshold 11799 1 77 10 267 178 24 77 76
threshold 11799 2 85 13 1191 4609 29 86 84
threshold 11799 3 93 17 1064 45871 33 94 92
threshold 11799 5 109 24 4235 16981947 42 110 108
threshold 11799 11 156 47 4181 74815440410822 65 157 155
threshold 11799 15 187 61 18119 4134544233937976152 81 187 186
threshold 11799 41 382 157 90170 646885934803296270049215891252833496379223946816 179 383 381
threshold 11799 42 389 161 62425 6989790439408666130539362243425701398354460137424 183 390 388
threshold 11733 2 85 13 1003 3805 29 85 84
threshold 11733 5 109 24 3026 12135998 41 110 108
threshold 11733 42 388 160 69500 3915138906664267376470709831706046479574750098948 182 389 387
jets 2 1 2 4 9 2 [2, 4] 3
jets 2 1 4 8 25 6 [6, 12] 5
jets 2 2 4 4 10 6 [6, 10] 4
jets 2 2 4 8 35 6 [6, 12] 9
jets 2 4 8 16 202 26 [26, 52] 36
poles 2 1 1 4 0
poles 2 1 2 9 1
poles 2 2 2 9 0
poles 2 2 3 16 1
jets 3 1 3 6 12 3 [3, 6, 9] 3
jets 3 1 6 12 35 9 [9, 18, 27] 5
jets 3 2 9 9 23 18 [18, 23, 23] 5
jets 3 2 9 18 93 18 [18, 36, 54] 12
jets 3 4 8 16 72 15 [15, 30, 45] 9
poles 3 1 1 5 4
poles 3 1 2 12 5
poles 3 2 2 12 10
poles 3 2 3 22 11
jets 5 1 5 10 18 5 [5, 10, 15, 18, 18] 3
jets 5 1 10 20 55 15 [15, 30, 45, 55, 55] 5
jets 5 2 25 25 82 75 [75, 82, 82, 82, 82] 7
jets 5 2 25 50 368 75 [75, 150, 225, 300, 368] 18
jets 5 4 8 16 38 11 [11, 22, 33, 38, 38] 4
poles 5 1 1 7 7
poles 5 1 2 18 9
poles 5 2 2 18 18
poles 5 2 3 34 25
jets 7 1 7 14 24 7 [7, 14, 21, 24, 24, 24, 24] 3
jets 7 1 14 28 75 21 [21, 42, 63, 75, 75, 75, 75] 5
jets 7 2 49 49 205 196 [196, 205, 205, 205, 205, 205, 205] 9
jets 7 2 49 98 955 196 [196, 392, 588, 784, 955, 955, 955] 24
jets 7 4 8 16 30 9 [9, 18, 27, 30, 30, 30, 30] 3
poles 7 1 1 9 9
poles 7 1 2 24 13
poles 7 2 2 24 24
poles 7 2 3 46 37
jets 3 1 3 4 7 3 [3, 6, 7] 2
jets 3 1 3 5 9 3 [3, 6, 8] 2
jets 3 1 3 6 12 3 [3, 6, 9] 3
jets 5 1 5 8 13 5 [5, 10, 13, 13, 13] 2
jets 5 1 5 9 15 5 [5, 10, 14, 15, 15] 2
jets 5 1 5 10 18 5 [5, 10, 15, 18, 18] 3
jets 7 1 7 12 19 7 [7, 14, 19, 19, 19, 19, 19] 2
jets 7 1 7 13 21 7 [7, 14, 20, 21, 21, 21, 21] 2
jets 7 1 7 14 24 7 [7, 14, 21, 24, 24, 24, 24] 3
jets 11 1 11 20 31 11 [11, 22, 31, 31, 31, 31, 31, 31, 31, 31, 31] 2
jets 11 1 11 21 33 11 [11, 22, 32, 33, 33, 33, 33, 33, 33, 33, 33] 2
jets 11 1 11 22 36 11 [11, 22, 33, 36, 36, 36, 36, 36, 36, 36, 36] 3
jets 13 1 13 24 37 13 [13, 26, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37] 2
jets 13 1 13 25 39 13 [13, 26, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] 2
jets 13 1 13 26 42 13 [13, 26, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42] 3
binary thresholds checked through order 36
all exact checks passed
~~~
