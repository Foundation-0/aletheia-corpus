# What the Witt rank measures and what it costs

## Findings

* The pinned `abc-lean` tree is `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, clean at inspection, under `pp5_mistral_opus_pr211/scratch_r1/abc-lean` relative to the parent of the working directory. The number \(512(\ell+3)\) comes from a choice in a weighted count. It is used twice, for the differential power \(D\) and chart range \(r\). Neither is a matrix rank.
* **Auxiliary improvement.** For \(\ell=4D-2\ge6\), \(m=2^\ell\), take \(j=1\), \(r=64(\ell+2)=256D\), \(e=1\). A nonzero two-centre auxiliary exists for every prime \(p>r\). The coefficient of \(\ell\) in the differential degree drops from \(512\) to \(1/4\), the chart range falls by more than a factor of eight, and the general-field height loss is at most \(353/[64(\ell+2)]\). Section 5 proves this using the actual pole constraints.
* **Line obstruction.** Put \(n=m+1\). For a single vector and fixed integer \(N\ge1\), let \(B_*\) be the least number of consecutive integer centres forcing injectivity for every positive normalized order \(\delta\), with degree at most \(N\delta\). For all sufficiently large primes,
  \[
                 N^n\le B_*\le N^n+1.
  \]
  Thus the exponent is sharp, up to one point in the threshold. For arbitrary one-vector first-coordinate eliminants the analogous degree is between \(N^n-1\) and \(N^n\) for exact vanishing. At order \(p^m\) alone, degree at least \(\sum_{i=1}^N i^m-1\) is necessary. These results use arbitrary high primes and do not extrapolate from experiments.
* **Exact rank defect.** At three consecutive centres, \(g=p,\ T=2p-1,\ m\ge1\), the square matrix has rank \(3p-1\) for each odd prime. This is a genuine dependency missed by the raw dimension count.
* **Projective consequences.** Keeping the existing two-vector auxiliary and atlas, a more efficient determinant estimate gives sufficient exponents \(85,109,389\) at \(t=2,5,42\) respectively. For the same parameter inequalities with even an optimal universal degree bound in place of the stock one, the respective necessary exponents are at least \(84,108,388\). A weaker obstruction survives even when one only asks for a universal eliminant for homogeneous powers. The distinction between degree and valuation loss matters. These bounds do not rule out a direct proof of integrality.
* The new proofs here are mathematical arguments with an independent finite arithmetic check. No Lean certification of these improvements is claimed. The staging repository was left alone. Appendix A records the complete computed output. Appendix B gives verbatim definitions and theorem interfaces.

## 1. Three different linear maps

Write \(w_j=p^j,\ A=p^m,\ |\alpha|=\sum_j w_j\alpha_j\). Degrees normalized as in `JetElimination/Line` are weights divided by \(A\). All coordinates of a vector are independent polynomial variables, even over a finite field. No quotient by \(X^p-X\) is taken. Integer centres denote ring integers in the Witt ring, so for example \(2\) can have nonzero higher digits. The base field of the theorem is infinite and perfect. The experimental matrices have entries in \(\mathbb F_p\), and extension to its algebraic closure preserves their rank by minors.

### Auxiliary construction

The affine input at `New/Vojta/Abc/AuxiliaryPolynomial.lean` lines 53 and 92 uses \(B=512A,\ \beta=\log(2)/B,\ g=(\ell+3)B=DA\), margin \(256A\), unknown weights \(<(D+2640)A\) and maximum weight \(MA=(D+2900)A\). For each centre \(c=0,1\), the translate is \(P(c+X)\). The linear tests include coefficients of weights \(\le g+256A\) and high-weight slice coefficients for the other terms. For weight \(d\) and \(0<|k|<p\), put
\[
 a(k)=D-\min(Dk,Mk),\qquad L_k(d)=a(k)A+kd .
\]
For the weight-\(d\) component \(F\) of the translate, the slice is \(F(u^{A+k})\). Forbid its monomials of higher-coordinate weight \(>L_k(d)\). This is the sufficient test in `hasPoleOrderLE_of_slicePullback`. Its columns are the original monomials, its rows are coefficient functionals composed with the stated maps. Section 5 changes the budget of these tests. `CostLE` counts repeated conditions in a level filtration, even if they are dependent. There is no fixed size matrix in `exists_isAuxiliary_two_pow`.

### Interpolation on a line

For \(q\) centres \(a=0,\ldots,q-1\), write \(J(q,g,T)\) for the actual linear map with entries
\[
 J_{(a,I),\alpha}=[Y^I](a+_W Y)^\alpha,\qquad |I|<g,\quad|\alpha|\le T.
\]
Here the exponent denotes a product of powers of Witt coordinates. The kernel is exactly the intersection of the vanishing order spaces restricted to the degree bound. For `eq_zero_of_forall_mem_vanishingOrderGE` take \(g=\delta A,\ T=Ng\). For a polynomial image of a line, first pull back along the image. This multiplies the degree bound by at most the degree of the image map. In `OneDenominator/Negligible` lines 385–414, \(d=6k^3,\ N_{\rm line}=d\,\mathrm{errorRatio},\ \delta=\mathrm{unit}\). In `OneDenominator/Main` the choice is \(\mathrm{errorRatio}=k^{4s+11}\). The proof uses a side length \((\mathrm{errorRatio}^2)^{n+2}\), larger than the stock degree bound. The duality degree ratio before rounding up is \(\mathrm{errorRatio}/2^{30}\). More precisely, `OneDenominator` first uses the two graphs with matching copies and common special numerator. The remaining graph components are zero on one and homogenized relations on the other. At round zero the ideal is generated by forms of weight \(k^3\) of order at least one on either graph. In later rounds a form enters when its product with \(\delta^3\upsilon\) belongs to the integral closure of the previous ideal enlarged by \(\bar T\delta^4\), with \(\delta,\upsilon\) here the denominator and multiplier forms. This nonlinear ideal operation explains why there is no single finite matrix encoding the full vanishing chain. The system has exactly \((s+2)(\#\iota+1)n\) Witt coordinates. These are distinct from the \(n\) coordinates on the pulled-back line. The lower bounds below apply to the universal line lemma. A special graph could restrict the image space of pullback.

### Elimination determinant

With \(v\) vectors, \(b=vn\), a lower set \(S\) of retained coordinates and \(t'=|S^c|\), the columns of `exponentsOutside` are \(\beta\) supported outside \(S\) with \(|\beta|\le d\). A row \((u,\alpha)\) is
\[
 [Y^\beta]Y^\alpha u(X+_W Y)
 ={\bf1}_{\alpha\le\beta}D_{\beta-\alpha}u(X).
\]
The entries are polynomials. There are exactly
\[
 C_{\rm out}(d)=[z^d](1-z)^{-1}\prod_{i\notin S}(1-z^{w_i})^{-1}
\]
columns. The rows with \(u=1,\alpha=\beta\) give the identity, so the entire allowed-row family has this exact rank over the fraction field and at every specialization. The unshifted rows \(u=X^\beta\) give a unitriangular matrix by weight, since the highest displacement term of a Witt sum is the displacement itself. Its rank survives every specialization. The useful part of `exists_det_heavy_rows` is the ability to take rows of high combined weight, with nonzero determinant supported in \(S\). It does not assert nonvanishing of that determinant after arbitrary specialization.

Stock \(\kappa=(bN+2)^{b+2}\) bounds the resulting degree and the loss in the disc estimate. For the affine application `coeff_zero_le_one` uses \(X=64(r+me+D+j),\ Q=P^{X^2},\ N=X^3,\ \theta=A,\ k_{\rm chain}=Y^2\), with \(Y=X^{2m+7}\). For the ground field \(F\),
\[
 \mathrm{threshold}=Y^{2^{35}\,25\,(160re)(m+1)}
 (1+\log [F:\mathbb Q])^{2^{21}(m+1)} .
\]
Over \(\mathbb Q\) the second factor is one. The two-vector projective application has its own \(Y\), and the atlas width plus room is \(15r+18\). `WittBounds.lean` belongs to the separate binary report. There is no upstream namespace by that name in this pinned tree.

## 2. Exact finite-field tomography

### Construction and checks

For a centre \(a\) and \(Z=a+_W Y\), the program solves over \(\mathbb Z\)
\[
 p^j Z_j=a+\sum_{i=0}^j p^iY_i^{p^{j-i}}
                -\sum_{i<j}p^i Z_i^{p^{j-i}} .
\]
Each integer ghost of \(a\) equals \(a\). The positive-weight cutoff is a monomial ideal with torsion-free additive quotient. Thus multiplication and coefficientwise exact division in the recursion commute with truncation. Every division is checked before reducing modulo \(p\). For \(a=1,\ j=1\), this yields \(Z_1=Y_1-\sum_{i=1}^{p-1}\binom piY_0^i/p\). Products produce all columns. The program eliminates by field inverses, with a packed row implementation for the prefix ranks. Its bytes cannot carry since \(p(p-1)\le42\) here. A separate sparse implementation is used for the pole and determinant checks. The initial sparse grid computation and packed version agreed byte for byte on the common tables.

Let \(C(T)=\#\{|\alpha|\le T\}\), \(H(g)=C(g-1)\). One centre has rank \(\min(C(T),H(g))\) since Witt translation is an invertible filtered map. More generally, if first coordinates are distinct and \(T\ge qg-1\), the rank is \(qH(g)\). To see this, prescribe the jets one centre at a time. At the \(a\)-th centre (numbered from zero), multiply by \(\prod_{b<a}(X_0-b)^g\) to preserve earlier values. In the weight-\(<g\) local quotient this factor is a unit. Divide the required correction there by the unit, choose its representative of weight \(<g\), and translate back. The result has weight \(\le ag+g-1\). This proves surjectivity. The program checks these cases. When \(g=A\), \(H(g)\ge (p^m)^m/(m!\,p^{m(m-1)/2})=p^{m(m+1)/2}/m!\) by the simplex argument below. Even the one-centre rank grows faster than \(2^\ell\) for \(m=2^\ell\) and fixed \(p\). This raw dimension alone says little about the ratio of degree to order.

### A sharp three-centre defect

Let \(p\) be odd and \(m\ge1\). At \(g=p\), the ranks for three consecutive integers and \(T=2p-2,2p-1,2p\) are respectively \(3p-2,3p-1,3p\). At \(T=2p-1\) a fourth consecutive centre gives full column rank for \(p\ge5\).

**Proof.** Translate to \(-1,0,1\). For \(T=2p-1\), only \(x=X_0,y=X_1\) occur, and order \(p\) at zero leaves \(P=x^p C(x)+y B(x)\) with \(\deg C,\deg B<p\). At \(a=\pm1\) the coordinate \(y\) is replaced modulo \((x-a)^p\) by
\[
 F_a(x)=(a+(x-a)^p-x^p)/p
\]
computed integrally then reduced. The higher displacement has weight \(p\). For \(a=1\), \(F_1(x)=\sum_{i=1}^{p-1}x^i/i\) in the field, and \(F_{-1}(x)=-F_1(-x)\). As \(x^p=a\) in these quotients, both equations prescribe \(-C\) as \(BF_1\) reduced modulo \(x^p-1\) and \(BF_1(-x)\) reduced modulo \(x^p+1\), respectively. With indices \(0,\ldots,p-1\) the difference matrix on \(B\) has zero diagonal and entries
\[
             \frac{1-(-1)^{i-j}}{i-j}\quad(i\ne j).
\]
Indeed the wrapped exponent in the second reduction gains another minus sign. The two opposite-parity blocks are rectangular Cauchy matrices. Every square minor is nonzero, since a combination of \(s\) fractions \(1/(x-b_j)\) vanishing at \(s\) distinct nonpoles has numerator of degree \(<s\) and hence vanishes identically, forcing all residues zero. There is one extra even index. The kernel is one-dimensional on the even columns, with every even entry nonzero. \(C\) is uniquely determined. Lowering \(T\) by one removes \(B_{p-1}\) and kills the kernel. At \(2p\), the added monomial \(x^{2p}\) changes the difference equation by a nonzero multiple of the constant-coordinate vector (divide by \(a\) at each centre). This vector is outside the image by skew symmetry and the nonzero constant entry of the kernel. Hence the row rank is full. For four centres a solution would be proportional to its translate by one by uniqueness for a triple. The \(y\)-coefficient would obey \(B(x+1)=cB(x)\), whence \(c=1\) by leading coefficients. A polynomial of degree \(p-1\) cannot be invariant, by the coefficient of \(x^{p-2}\). This proves all assertions.

### What the binary pole cap tests

For length two and \(0<|k|<p\), put \(u=(u_0,u_1),\ w=(w_0,w_1)\). The coordinates of \(u^k w\) are \(u_0^k w_0\) and
\[
 k u_0^{p(k-1)}u_1w_0^p+u_0^{pk}w_1 .
\]
This follows from the first two product laws, with inversion giving negative exponents. The smallest \(u_0\) exponent of a cleared monomial \(x^iy^j\) is \(p a(k)+k(i+pj)-pj\). Among terms with this exponent, the pairs \((j,i+pj)\) distinguish the initial monomials in \(u_1,w_0\). No cancellation occurs. Thus for each centre the full pole map at \(m=1\) forbids precisely the translated coefficients violating at least one of these inequalities. At \(k=0\) there is no restriction. In Appendix A the second pole table uses this exact test with \(M\) the auxiliary degree and \(D\) the differential power.

For \(p=2\) the only nontrivial negative exponent is \(-1\), giving \(i+4j\le 2(M+D)\). The \(+1\) chart imposes no zero. Translation by one preserves the cap \(i+4j\) as a filtration. The separate binary model sets \(T=2M,\ g=2D\) when compared on this scale and adds order \(\ge g\) at both centres. It is a stricter support model. In particular \(P=1\) already passes the actual binary charts for \(M\ge D\). The small prime also violates \(p>r\) in the slope application.

For completeness the independent cap \(d\) and two orders are feasible exactly when
\[
       4g\le3T,\qquad 2g\le d,\qquad 8g\le4T+d .
\]
**Proof.** In characteristic two use \(G=y(y+x+x^2),\ H=y+x^2+x^3,\ X=x(x+1)\). Their two minimum weights, maximum weight and pole degree are \((3,3,4,8),(2,2,3,4),(1,1,2,2)\) by substitution of \((1+x,y+x)\). Extremal weights add by the domain property. If the actual pole degree is \(<2g\), restriction to \(y=x^2+x^3\) vanishes identically, having degree below \(2g\) and zeros of order \(g\) at 0 and 1 (the ordinate near 1 is \(t+t^3\)). Divide by \(H\) to preserve the strict violation with \(g-2\), impossible by descent since for \(g\le1\) the factor cannot fit. Next, if \(2T<3g\), the restrictions to \(y=0\) and \(y=x+x^2\) have degree at most \(T\) and orders at least \(g,\lceil g/2\rceil\) in opposite orders. Both vanish. The distinct prime factors divide, so remove \(G\), subtracting \(3,4,8\) from \(g,T,d\). For \(g<3\) the factor cannot fit. The differences \(3T-4g,\ 4T+d-8g\) are invariant. At termination \(2T\ge3g\) and \(d\ge2g\) imply both inequalities. Conversely in the strict case take \(G^{3g-2T}H^{3T-4g}\), otherwise take \(H^{\lfloor g/2\rfloor}X^{g\bmod2}\). Their weights verify the three bounds. Hence the least \(T\) is \(\lceil4g/3\rceil\) without the cap and \(\lceil7g/5\rceil\) with \(d=T+g\). This calculation agrees with the referenced report. Its `WittBounds.lower` assumes stripping and the pole bound. Neither ceiling improves general jet elimination.
## 3. Necessary elimination degree, independent of the stock formula

For positive weights \(w_1,\ldots,w_h\) and \(W=\sum w_i\), lattice-point counts at radius \(R>0\) satisfy
\[
 \frac{R^h}{h!\prod w_i}\le C_{<}(R)\le C_{\le}(R)
 \le\frac{(R+W)^h}{h!\prod w_i}.
\]
Indeed the half-open unit cubes based at lattice points cover the open simplex by taking floors and lie inside the enlarged simplex. Rescale coordinates and integrate the ordinary simplex, whose volume is \(R^h/h!\) by successive integration.

A \(qH(g)\)-by-\(C(T)\) matrix cannot be injective for \(qH(g)<C(T)\). This gives the exact finite necessary condition \(q\ge\lceil C(T)/H(g)\rceil\). All the following arguments are dimension arguments, so any further row dependencies only help the obstruction.

**Uniform normalized order.** Fix \(p,n,N\) and let \(g=\delta p^{n-1}\). The ratio \(C(Ng)/H(g)\) tends to \(N^n\) by the cube bounds. Thus for any \(q<N^n\), taking \(\delta\) sufficiently large gives a nonzero kernel at any \(q\) centres. In fact \(C(Ng)/H(g)\ge [N g/(g+W)]^n\), with \(W<2p^{n-1}\), so the choice can be uniform in \(p\). With \(q=N^n-1<p\) the integer first coordinates are distinct. A nonzero univariate eliminant vanishing on them has degree at least \(q\). Trivial valuation, \(\sigma=0,\rho=1\), makes this an obstruction to the universal `jet_elimination` conclusion too. For \(N=1\) the single monomial \(X_0^g\) gives the additional lower bound one on degree. For \(n=1\) the product of \(N\) linear factors each to power \(g\) shows that \(N+1\) points are necessary and ordinary multiplicity gives sufficiency.

**Order fixed at the abc value.** For \(m\ge1,\ g=A\), the last digit has exponent zero in the lower quotient. In the domain its exponent ranges from 0 to \(N\). Thus
\[
 \frac{C(NA)}{H(A)}=
 \frac{\sum_{i=0}^{N} C_{\le}^{(m)}(iA)}{C_{<}^{(m)}(A)}
 \longrightarrow S_m(N)=\sum_{i=1}^{N} i^m\quad (p\longrightarrow\infty),
\]
where the superscript keeps only \(1,p,\ldots,p^{m-1}\). The sum of these weights divided by \(A\) is below \(1/(p-1)\), and the zero summand contributes only one monomial. Therefore the degree is at least \(S_m(N)-1\) for every sufficiently large prime. In particular this is at least \(N^m\) for \(N\ge2\). At \(m=1\) the exact ratio is \(S_1(N)+(N+1)/p\), giving one more. The same proof at fixed \(\delta\) gives limit \(\delta^{-m}S_m(N\delta)\). A polynomial depending on just one vector also obstructs a universal degree bound for several vectors. For each first-coordinate root the other vectors can vary freely, so every coefficient in the other first variables must vanish on that root over an infinite field.

**Homogeneous powers.** There is also an obstruction for the smaller class of all \(Q=P^K\) with \(P\) weighted homogeneous of weight \(MA\) in two vectors. Set \(N=KM\). For every integer \(q<N^m/m!\), and all sufficiently large primes, there is such a nonzero \(Q\) whose order is at least \(A\) on \(q\) distinct projective directions. Consequently every nonzero first-coordinate polynomial vanishing there and on their scalar rays has degree at least \(q\).

To prove it, take a polynomial \(F\) in digits \(0,\ldots,m-1\) of a single vector \(Z\) with monomial budget \(\sum_{j<m}(j+1)p^j\alpha_j\le MA\). Impose jets at \(q\) integer points to ordinary Witt weight \(g=\lceil A/K\rceil\). By the cube bounds the ratio of available columns to rows per point tends to \(N^m/m!\), since the numerator weights acquire the product \(m!\) relative to the denominator weights. There is a nonzero solution. Put
\[
                    P(X,Y)=Y_0^{MA}F(X/Y)
\]
with Witt division. The rational digit \((X/Y)_j\) has denominator a power of \(Y_0\) of exponent at most \((j+1)p^j\). Indeed Witt multiplication in digit \(j\) is \(Y_0^{p^j}Z_j\) plus terms in lower \(Z\)-digits homogeneous of \(Z\)-weight \(p^j\) in characteristic \(p\). This follows from the ghost identity by isolating the term containing \(Z_j\) and reducing modulo \(p\). Induction bounds the lower terms' denominator exponents by \(j p^j\). Thus \(P\) is polynomial, nonzero at the polynomial specialization \(Y=1\), and homogeneous by simultaneous Teichmüller scaling. At \((a,1)\) the displacement of the quotient is \((U-aV)/(1+V)\) in Witt notation. Its digit \(j\) has displacement weight at least \(p^j\) as a power series. Addition is weighted homogeneous, multiplication is weighted homogeneous in either input, and the inverse denominator is regular there. Hence \(P\) has order at least \(g\) and \(Q\) order at least \(Kg\). Scaling preserves this on the rays. Each entire first-coordinate line forces its distinct linear factor by restriction, giving the asserted degree. This example respects homogeneity and the power but does not impose auxiliary chart conditions.

## 4. A matching determinant estimate on the line and a disc improvement

The key is to use every column's residual order, and to allow an arbitrarily large determinant cutoff. The prime can be chosen independently of the height bound. Here \(K_0\) is infinite perfect of characteristic \(p\); use \(h\) for the number of omitted coordinates. Write \(\gamma=N\theta>0\), \(\theta\) a positive integer. A polynomial of type \((y,z)\) has weight \(\le y\) and disc log norm \(\le y\sigma-z\rho\) on each specified disc. For exact points one may use trivial valuations with \(\sigma=0,\rho=1\).

### Determinant lemma

Let \(R\ge1\) be real and suppose the ideal generated by the type \((\gamma,\gamma/R)\) space contains a nonzero polynomial \(F\) in a lower set \(S\) of coordinates. For every
\[
      C>(h+1)R^{h+1}
\]
there exists a nonzero polynomial in \(S\) of type \((C\eta,\eta)\) for some \(\eta>0\). For exact points the same holds for **every \(C>R^{h+1}\)**.

**Proof.** Fix a finite expression \(F=\sum v_i g_i\) in the indicated ideal, write \(c=\max\mathrm{wt}(g_i)\), \(L=\gamma+c\), and take an integer \(d>L\). Use all outside columns \(s_d\) of weight \(\le d\). Allow rows \(Y^\alpha u(X+_W Y)\) of type \((y,y/R)\) for \(u\), with integer \(y\ge0,\ y+|\alpha|\le d\). Over the fraction field select a basis of rows minimizing total cost lexicographically, first \(\sum(d-y)\), then \(\sum|\alpha|\). The identity rows ensure existence. Each cheaper row lies in the span of selected rows of no greater cost than itself, by exchanging any more expensive basis vector with nonzero coefficient in its expansion.

Replace each selected row by the unshifted row of \(u X^\alpha\). The difference is a combination of cheaper rows of the same \(y\) with lighter shifts by the leading term of the Witt sum. The change is unitriangular in cost, preserving the determinant. Expand these polynomials over \(K_0[S]\) in the outside monomials. Setting the displacements in \(S\) to zero fixes every coordinate in \(S\) by lower closure. Thus the matrix is the coefficient matrix over \(K_0[S]\) times the unitriangular Taylor matrix of outside monomials. The determinant belongs to \(K_0[S]\).

Every selected row has \(y+|\alpha|\ge d-L\). Otherwise multiply it by \(F\), which is constant in these displacements. Expanding the \(g_i\) in Taylor series expresses the multiple as a combination of rows of \(u v_i\), with \(y\) increased by \(\gamma\), shifts increased in weight by at most \(c\), and still within \(d\). Product types add, so all those rows are cheaper, contradicting independence and \(F\ne0\). This is the heavy-row proof with real \(R\). It uses no integrality of that ratio.

For a column of weight \(b\), its entry is zero unless \(\beta\ge\alpha\). Otherwise the derivative costs \(b-|\alpha|\) in order. This follows by expanding a second displacement using associativity of Witt addition and its weighted homogeneity, or `hasseDeriv_mem_smallOn`. The entry has weight \(\le y-(b-|\alpha|)\le d-b\). Its disc log norm is bounded by
\[
          d\sigma-\left((d-L)/R-b\right)_+\rho .
\]
Indeed \(y/R-b+|\alpha|\ge(d-L)/R-b\). When this is negative use the ordinary weight estimate on the disc. For exact points the same order holds with no cost in \(\sigma\). Define
\[
         U(z)=\sum_{\beta\ \mathrm{outside}}(z-|\beta|)_+ .
\]
The determinant has order budget \(\eta=U((d-L)/R)\) by addition over its columns, and disc weight budget \(d\,\#s_d\). Its actual polynomial weight is at most \(U(d)\), which suffices in the exact case. For fixed \(p\), \(\#s_d\sim d^h/(h!\prod w_i)\) and \(U(z)\sim z^{h+1}/((h+1)!\prod w_i)\) by integrating the cube bounds, including \(h=0\) with \(U(z)=z\). Hence the ratios tend respectively to \((h+1)R^{h+1}\) and \(R^{h+1}\). For each strict target a finite \(d\) suffices. No limiting polynomial is required.

### Making the ideal meet the retained ring

Let \(Q\ne0\) have weight \(\le\gamma\), and retain at least all first coordinates. For \(h\ge1\) and any \(0<\lambda<1\), put \(N_0=\lceil hN/\lambda\rceil\). A sufficient prime condition is
\[
                  p>(N_0+2)^{h+1}.
\]
Add to \(S\) one lowest omitted coordinate \(y\), so the enlarged set is lower and misses \(h-1\) coordinates. Apply upstream `exists_eliminant_of_isLowerSet` with \(N_0\) to this enlarged set. It gives ratio \(<p\) at order \(h\gamma/N_0\le\lambda\theta\). Then `HasEliminant.exists_mem_supported_mem_span_hasseDeriv` supplies a nonzero \(F\in K_0[S]\) in the ideal generated by \(D_I Q,\ |I|<h\gamma/N_0\).

Here is the reason for that last implication. If the ideal missed the nonzero elements of \(K_0[S]\), localize there and take a prime containing it. At its generic point the \(S\) coordinates are independent, while \(Q\) has the required order. A polynomial in \(S,y\) vanishing there to order \(\eta>0\) has weight at least \(p\eta\) by `mul_order_le_weight`. Indeed the kernel in these variables is generated by a single irreducible by clearing the minimal polynomial over the fraction field. Strip its multiplicity \(k\) and the remaining nonvanishing factor. A violation would give an irreducible \(f\) of weight \(<p\eta/k\) with order at least \(\eta/k\). Every nonconstant derivative of weight below \(\eta/k\) vanishes there and belongs to the same ring, so is divisible by \(f\) and hence zero by strict weight drop. For any constant translation \(\tau\), \(\tau-1\) then lowers weight by at least \(\eta/k\) on \(f\) and its successive differences, since translations commute with derivatives. Thus \(\tau^p-1=(\tau-1)^p\) kills \(f\). Over a perfect field the Witt multiples of \(p\) fill the vectors with zero first coordinates. Invariance along these fibres forces dependence only on first coordinates by infinitude. This contradicts independence. The earlier upstream descent follows by repeating the same ideal argument from \(Q\), allocating \(\gamma/N_0\) order per step and applying the stock heavy-row bound \((N_0+2)^{j+2}\) for \(j\) omitted coordinates. In that bound one sets \(d=(N_0+2)L\), uses order \(L/N_0\) for columns of weight \(\le L\), and bounds the column ratio by \((N_0+2)^j\) by dividing each exponent by \(N_0+2\) with remainder.

On the original discs where \(Q\) has type \((\gamma,\theta)\), each such derivative has type \((\gamma,(1-\lambda)\theta)\). The determinant lemma applies with \(R=N/(1-\lambda)\). This spends an arbitrarily small proportion of the order on the earlier eliminations at the cost of a larger lower bound on \(p\), independent of \(\theta,Q\). The same argument works on exact points alone.

### Consequences

For one vector \(h=m\), take \(\lambda=1/(4nN^n)\). Bernoulli's inequality gives \((1-\lambda)^n\ge1-1/(4N^n)\), so \(R^n<N^n+1\). Choose an intermediate strict \(C<N^n+1\) above \(R^n\). The exact determinant in \(X_0\) has degree \(\le C\eta\) and multiplicity \(\ge\lceil\eta\rceil\) at each projected root. There are at most \(N^n\) such first coordinates. Their distinct linear factors give an eliminant of degree at most \(N^n\) over the algebraic closure, or use the squarefree product of the corresponding irreducibles over the perfect field. This proves the upper bound on \(B_*\) once \(p>N^n\) as well. For \(m=0\) use ordinary root counting. The possible one-point gap for general \(n\) is left open.

For the projective problem take \(h=2m,\ N=KM,\ \lambda=1/(N+1)\). Then \(R=N+1\). If \(2m+1<N+1\) put \(C=(N+1)^{2m+2}\), which strictly exceeds the disc target. It suffices to take
\[
                 Y^2>2C .
\]
Indeed on any valuation with size parameter \(\sigma>0\), the projective proof gives `HasOrderAt` at \(\theta=A\) with log bound \(\theta(N\sigma-Y^2\sigma)\). All simultaneous Teichmüller rescalings by nonzero constants have the same property by homogeneity, since displacement weights are preserved and constants have trivial valuation. At radius parameter \(\rho=Y^2\sigma\) the disc bound follows directly for low terms and for high terms from the weight estimate. The same determinant \(H\ne0\) in the first two variables has degree \(\le C\eta\) and log value at most \((C-Y^2)\eta\sigma\) at every such scaled centre. Interpolate on enough distinct constants to isolate a nonzero homogeneous component \(H_d\) with that same bound (the inverse Vandermonde entries are constants). Divide by \(Y_0^d\), here \(Y_0\) denotes the second vector's first coordinate. Its inverse has log value at most \(\sigma\). The nonzero univariate polynomial \(H_d(Z,1)\) at \(Z=X_0/Y_0\) has log value at most \((2C-Y^2)\eta\sigma<0\). If \(|Z|>1\) its leading term uniquely dominates, impossible. At \(\sigma=0\) integrality follows from the given bounds on \(X_0,Y_0^{-1}\). This proof avoids lowering the determinant to order one, which would have required an extra factor. It uses the free prime cutoff in `Atlas.affineAbsLogHeight_lt`, taking the maximum of \(Y^2\) and the earlier descent bound. The old prime threshold \(p>Y^2\) alone is not used for the new argument.
## 5. Removing the factor 512 from the affine count

**Theorem.** Let \(D\ge2,\ \ell=4D-2,\ m=2^\ell,\ M=D+1,\ p>256D\) prime. In any characteristic-\(p\) field there is a nonzero polynomial of weight \(\le MA\) satisfying `IsAuxiliary p M (poleOrder D D M)` after each of the translations by 0 and 1. In particular one may set \(r=256D\). The gap \(j=1\) is the smallest positive integer gap. No optimality of \(D\) for the full pole problem is asserted.

**Linear conditions.** Use real \(B=A/4,\ \beta=\log(2)/B,\ i=\lceil B/3\rceil\), so \(DA=(\ell+2)B\). This uses the real parameter of `CostLE` and the slice theorem directly. The integer-margin lemma with preselected factor \(3/4\) is unnecessary. Let
\[
        t=DA+i+1,\qquad u=MA-i,\qquad z=2^{-1/3}.
\]
Take unknowns of weight \(<u\), and forbid weights \(<t\) at both centres. Translation preserves the upper weight bound. On every remaining component \(t\le d<u\), impose the slice conditions for \(k\ge2\) at both centres and \(k\le-1\) just at zero, always with \(|k|<p\). Positive one has \(a=0\), so the pullback is polynomial already. Zero is automatic. For \(k=-h<0\) use the polynomial substitution \(w\mapsto w+u_{\rm Witt}^{h}\) in the cleared pullback at zero to obtain that at one, with the same clearing exponent. Here \(u_{\rm Witt}\) denotes the Witt scale, distinct from the cutoff \(u\).

For clarity, the single-vector slice implication can be proved directly. Put \(s=A+k>0\), prime to \(p\). The polynomial \(F(u_{\rm Witt}^s)\) is homogeneous of weight \(sd\). Forbidding higher weight \(>aA+kd\) forces divisibility by \(u_0^{A(d-a)}\) when the exponent is positive. In a polynomial ring localized at \(w_0\), choose \(b\ge1\) with \(sb=1+Ac\). Substitute \(u_{\rm Witt}w^b\) into the slice. The resulting \(F(u_{\rm Witt}^s w^{sb})\) differs from \(F(u_{\rm Witt}^s w)\) by \(w_0^{Acd}\), a unit there, since in length \(m+1\) a power \(A\) in characteristic \(p\) is Teichmüller. Divisibility by \(u_0\) descends since \(w_0\) is an independent variable. Finally \(F(u_{\rm Witt}^s w)=u_0^{Ad} F(u_{\rm Witt}^k w)\) on units. This gives precisely the required cleared polynomial. The power identity also follows by writing a unit as its Teichmüller factor times \(1+v\) in the Verschiebung ideal, whose \(p\)-power moves one step deeper in the filtration in characteristic \(p\). Equivalently use `truncate_pow_prime_pow_eq_teichmuller` upstream.

**Counting.** Give a term of higher exponents \(\alpha_j\) level \(\sum_{j\ge1}j p^j\alpha_j\), with no level charge on the first digit. Under normalized exponential weighting the \(\alpha_j\) are independent geometrics of ratios \(\exp(-\beta j p^j)\). Put \(U=\sum p^j\alpha_j,\ \mu=\mathbb E U,\ E(x)=\mathbb E(x-U)_+\). There are \(E(u)\) weighted unknowns and \(2E(t)\) weighted low conditions, since for each higher tuple one counts first exponents. For a slice of fixed \(d,k\), there is at most one first exponent per higher tuple by homogeneity. The cost is bounded by \(\Pr(U\ge aA+kd)\le m\exp[-\beta(aA+kd)]\). Indeed couple each \(p^j\alpha_j\) to an independent exponential of rate \(\beta j\) rounded down to multiples of \(p^j\). Their unrounded sum has the law of the maximum of \(m\) exponential variables of rate \(\beta\), since successive spacings of the ordered sample have rates \(m\beta,\ldots,\beta\) by memorylessness. Use the union bound.

All functionals used here do not raise level. For the slice and the two translations this is `pullback_mem_weightLE_levelWeight`, also seen from the ghost recursion since the coordinate of index \(j\) uses only indices \(\le j\) and each input copy has weighted degree \(\le p^j\) for addition. For multiplication the needed filtration follows by induction. If the digits of two vectors have levels bounded by \(p^j(c+jt)\) and \(p^j(c'+jt)\), the product has bound \(p^j(c+c'+jt)\) for \(t\ge0\). Indeed split the first vector as \([x_0]+Vx'\). The Teichmüller term gives \(x_0^{p^j}y_j\). For \(V(x'\operatorname{Frob}(y))\), apply induction with offsets \(p(c+t),pc'\) and increment \(pt\), since Frobenius raises each digit to its \(p\)-th power. The shift gives the claimed bound, and addition preserves it. Taking \(c=c'=0,t=1\) proves the assertion for every polynomial pullback. A strict excess of weighted unknowns gives an actual kernel by summing the ordinary counts up to integer level \(s\) with weights \((1-e^{-\beta})e^{-\beta s}\) and cancelling the fixed normalization. At some \(s\) the truncated dimensions favor the unknowns. Higher conditions vanish automatically by the filtration. All supports involved can be taken finite, since each slice is from a finite-dimensional domain and a finite list of exponents.

For \(k>0\) the slice cutoff is \(DA+k(d-DA)\), and for \(k=-h<0\) it is \(DA+h(MA-d)\). Each distance is an integer \(>i\). Since \(m e^{-\beta DA}=1/4\) and \(\sum_{a>i}e^{-\beta h a}\le z^h/(\beta h)\) by integration, the sum of all pole costs divided by \(B\) is at most
\[
     \frac{3[-\log(1-z)]-2z}{4\log 2}
       < \frac{7-2(79/100)/(694/1000)}4 .
\]
Here \(79/100<z<4/5\) by cubing, \(-\log(1-z)<\log5\), and \(5^3<2^7\).

For the mean keep the first \(m-1\) digits and use \(1/(e^x-1)\ge1/x-1/2\) for \(x>0\), from \((2+x)e^{-x}\ge2-x\) by differentiation. The sum of discarded rounding allowances is at most \(A/(2(p-1))\) on those digits. Hence
\[
 \mu/B\ge(H_m-1/m)/\log2-2/(p-1)\ge\ell+c_0,
 \qquad c_0=\frac{57/100}{L_+}-\frac1{64L_-}-\frac2{256}>\frac{79}{100}.
\]
Here \(H_m\) is the harmonic sum, \(L_-=\sum_{j=0}^7 2/((2j+1)3^{2j+1})\), \(L_+=L_-+18/(8\cdot17\cdot3^{17})\). The series of \(2\operatorname{atanh}(1/3)\) gives \(69/100<L_-<\log2<L_+<694/1000\). Also \(H_m-\log m-1/(2m)\) is increasing because the trapezoidal bound on \(\int_m^{m+1}dx/x\) is \((1/m+1/(m+1))/2\). At 64 the lower bound \(H_{64}-6L_+-1/128>57/100\) is an exact rational check.

Finally \(E(x)=x-\mu+\mathbb E(U-x)_+\), and \(\mathbb E(U-t)_+\le m e^{-\beta t}/\beta\le z/(4\beta)\) by integrating the tail. We have \(2t-u=DA-A+3i+2\le(\ell-1)B+5\). Therefore \(2E(t)+\mathrm{poles}-E(u)\), divided by \(B\), is at most
\[
  -1+\frac5{10000}-c_0+\frac{2/5}{L_-}
       +\frac{7-2(79/100)/(694/1000)}4
   =-\frac{415745922992206431651791633}{12132160185273600877955584000}<0 .
\]
We used \(B>10000\). This proves existence for every prime in the stated range. The script prints the positive slack and the cost with four added back. The shared negative charts and omission of positive one are material to this certificate.

**Transfer.** In `SlopeOne.exists_imitatesDifferential` the conversion from a cleared pullback to the chart size bound uses \(e=1,\ |k|\le r<p\), and the bound \(X=64(r+m+D+j)\). It works unchanged for these \(D,j,r\). The two integral summands recover \(w\), and the cleared weight bound is \(|\nu|+(r+1)(D+j)\le X^2\). With the same interpolant and discriminant hypotheses as in `SlopeOne`, in particular \(h\ge r(m+1)^2\log\operatorname{rootDiscr}\) and \(h\ge\mathrm{threshold}\), the differential-order average is at most \(h/r\). The common form inequality gives
\[
 h-\operatorname{rad}<\left(\frac1D+\frac{97}r\right)h
                  =\frac{353}{64(\ell+2)}h .
\]
On the progression \(\ell\ge18\) this is strictly smaller than the stock \(3000/[512(\ell+3)]\), by cross multiplication. For smaller \(\ell\) only the direct displayed estimate is claimed. For every \(\ell\ge6\) one may also use \(D=\lfloor(\ell+2)/4\rfloor\) by taking the construction at \(\ell'=4D-2\), viewing it in the lower digits and raising to \(p^{m-2^{\ell'}}\). This multiplies both weights and the clearing exponent by the required normalization factor, since truncation commutes with the ring operations. Then use \(r=256D\) and the loss \(353/(256D)\). The gap in the affine loss still implies a larger asymptotic outer slope than the referenced projective construction. Shrinking a degree coefficient by itself does not make \(m=2^\ell\) smaller.

## 6. Effect on the threshold and limits of the obstruction

### Dependence on the two costs

The earlier scale argument uses \(k^{160(s+3)^2an}\le e,\ k^3e\le W,\ W=L^{32n},\ J\ge L^{2^{21} n}\). Combining gives
\[
           J\ge k^{2^{16}(3+160(s+3)^2an)} .
\]
Whenever \(k\) dominates a universal elimination degree for order \(A\), section 3 replaces the stock value by a necessary \(N^m\) even if the universal degree bound were optimized. Thus
\[
         \log J\ge 2^{16}(3+160(s+3)^2an)\,m\log N \quad(N\ge2).
\]
This isolates the quadratic growth independently of the crude \((bN+2)^{b+2}\). The premise connecting \(k\) and an eliminant is essential. The grid *inside* the one-denominator proof uses its own \(N_{\rm line}\) depending on \(k\), and is bounded by \(W\), not by \(k\). Substituting \(N_{\rm line}\) into this last inequality without that premise would be circular. The bare `HeightScales` bound is just \(\log J\ge2^{21}n\log(1000n)\).

### Point cutoffs with the earlier projective polynomial

Here \(t\) indexes \(1+1/(t+1)\). Use the exact local `Sub74ProjectiveAbc.lean` `projective_abc_of_params_core` proof with the following change at its `projAtlas_ratio_le_one` call. Use the determinant estimate of section 4 in place of the original ratio lemma, and instantiate the free prime cutoff of `Atlas.affineAbsLogHeight_lt` at the larger bound specified there. In that proof the old elimination hypothesis is used to get a prime large enough, to ensure nonzero \(N\) fits the chain degree, and for the ratio step. Positivity and the chart degree inequalities give \(N\le Y^2\) separately. All chart estimates, the six-block auxiliary existence theorem, the arithmetic surplus argument, and the final comparison are the cited prior results. The numerical changes below require this replacement and are not applications of the old theorem statement with its hypothesis omitted.

Explicitly, let
\[
 \begin{aligned}
 D&=3200\ell+6900,&M&=2D+11799,& \Delta&=D-11799(t+2)>0,\\
 r&=\max(2,\lceil8D(t+2)/\Delta\rceil),&
 K&=\lceil(20(r+m)+1)r/D\rceil,&N&=KM,\\
 u&=\lceil\log_2(N+1)\rceil,&y&=1+(m+1)u,&Y&=2^y,\\
 b&=2^{35}\cdot25(15r+18)(m+1),&&&E&=\lceil\log_2(by)\rceil .
 \end{aligned}
\]
Thus \(Y^2\ge4(N+1)^{2m+2}\) and \(N>40mr\). The verifier checks the four remaining size inequalities directly by bit lengths, even checking the clearing-degree expression against \(Y\) instead of the allowed \(Y^2\). Then \(Y^b=2^{by}\le2^{2^E}\). These are sufficient exponents for \(\log c\le(1+1/(t+1))\log\operatorname{rad}(abc)+2^{2^E}\) for coprime positive \(a+b=c\), using the prior projective proof with the stated substitution.

| \(t\) | \(\ell\) | \(r\) | \(u\) | earlier dyadic calculation at this tuple | revised sufficient \(E\) | necessary \(E\) for universal degree coupling |
|---:|---:|---:|---:|---:|---:|---:|
|0|6|167|21|68|68|67|
|1|10|267|24|77|77|76|
|2|13|1191|29|86|85|84|
|3|17|1064|33|94|93|92|
|5|24|4235|42|110|109|108|
|11|47|4181|65|157|156|155|
|15|61|18119|81|187|187|186|
|41|157|90170|179|383|382|381|
|42|161|62425|183|390|389|388|

**Lower column.** Retain the same inequalities including \(Y^2\ge2\kappa+2\), with \(\kappa\) any universal degree bound for all nonzero jet polynomials of weight \(\le NA\) and order threshold \(A\). Section 3 gives \(\kappa\ge N^m\), hence \(2^E>b(m/2)(u-1)\). The necessary integer \(E\) is at least the bit length of the right side. For each \(\ell\) this expression is nondecreasing in \(r,K\), so take their least values. Start at \(\ell_0=\max(6,\lfloor(11799(t+2)-6900)/3200\rfloor+1)\). The verifier enumerates \(\ell_0,\ldots,\ell_0+8\), and from \(\ell_0+9\) on checks the increasing lower bound from \(15r+18\ge48,\ N>80m,\ u-1\ge\ell+6\). This proves the lower column for the entire stated family. The earlier dyadic column uses \(y_{\rm old}=1+(m+2)\operatorname{bitlength}(2(m+1)N+2)\), and is only a sufficient calculation.

Even for the class of all homogeneous powers in section 3 one must allow at least \(80^m\) rays since \(N^m/m!\ge(N/m)^m>80^m\). With the same degree coupling \(\log_2 Y>3m\), so \(2^E>2^{35}25\cdot48\cdot3m^2>2^{46}m^2\). In particular \(E\ge73\) for \(t=2\), and \(E\ge369\) for \(t=42\). The stronger table uses the full universal interface. Neither argument forces identical bounds on an eliminant for the particular auxiliary form selected by the existence proof, or on the minimum disc decay needed just to conclude integrality.

**Asymptotics.** The slope inequality imposes \(\ell>(11799(t+2)-6900)/3200\). The homogeneous lower bound forces \(E>2\ell+46\) in that degree-coupled method. Conversely the least feasible \(\ell\) and the displayed parameter choices have \(r=O((t+2)^2)\) because the positive integer gap is at least one, and \(u=O(\ell+\log(t+2))\). Thus \(E=2\ell+O(\log(t+2))\) is sufficient. The exact asymptotic slope in this specified family is \(11799/1600\). This explains why optimizing the universal elimination degree alone cannot reach sub-7 or the two proposed point targets. A better auxiliary inequality, a special theorem using its actual pole conditions, or separation of degree from chain decay could change that conclusion.

### Integer statements suitable for a standalone formalization

For fixed positive \(N,n,g\) the finite obstruction needs only \(C>qH\) and a bound of \(H\) output coordinates per centre. A sufficient integer test is \(N^n g^n>q(g+W)^n\) by section 3. For \(g=A, m\ge1\) the sharper sufficient test is \((\sum_{i=1}^N i^m)(p-1)^m> q p^m\), by the same cube bounds on the first \(m\) digits. The projective scale implication can be stated entirely with powers as
\[
 Y^2\ge2N^m+2,\quad N\ge2^v,\quad Y^b\le2^{2^E}
     \quad\Longrightarrow\quad bmv<2^{E+1}
\]
for \(b>0\), by raising to \(b\) and comparing powers of two. The sufficient size certificate uses \(N+1\le2^u\), \(2m+1<N+1\), \(y=1+(m+1)u\) and \(by\le2^E\). These discrete implications are useful independent targets. Certifying them alone does not formalize the finite-field rank, analytic count or determinant proofs.

## Appendix A. Computation record

The program `work/fp_jet_rank_exact.py` is standalone. The three invocations used `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error` followed by that path. All exited successfully and pairwise byte comparisons passed. It uses integers and rational arithmetic only, with explicit failures independent of optimization. The runs check finite rank and budget claims. They cannot by themselves certify an asymptotic argument or the earlier Lean developments.

* Script SHA-256 is `d6b228457dbc9272665ad50d0c9b8446aee01b46835f3706bc4acd6b56a699a3`.
* Common output SHA-256 is `822d9a90d796ff8b651a8882533b61adc395367fb89c7b1147feff62da58a1ba`.

In the first table `C` is the number of columns, `H` the number of rows per centre and the list gives ranks for \(q=1,\ldots,p\). `Wr` is the rank of the outside monomial Taylor matrix at the integer 1 with \(S\) the first coordinate and \(d=T\). The \(m=4,g=8\) row is an unnormalized diagnostic. The next table takes \(m=1,g=p\). The `p D M` table tests all allowed chart exponents in length two. For the binary thresholds `C-,R-` refer to \(T-1\), with the cap recomputed there, and `C,R` refer to \(T\). Monotonicity makes these pairs sufficient. The last table uses the formulas of section 6.

```text
p l m g T C H ranks(1..p) Wr
2 0 1 2 4 9 2 2,4 3
2 0 1 4 8 25 6 6,12 5
2 1 2 4 4 10 6 6,10 4
2 1 2 4 8 35 6 6,12 9
2 2 4 8 16 202 26 26,52 36
3 0 1 3 6 12 3 3,6,9 3
3 0 1 6 12 35 9 9,18,27 5
3 1 2 9 9 23 18 18,23,23 5
3 1 2 9 18 93 18 18,36,54 12
3 2 4 8 16 72 15 15,30,45 9
5 0 1 5 10 18 5 5,10,15,18,18 3
5 0 1 10 20 55 15 15,30,45,55,55 5
5 1 2 25 25 82 75 75,82,82,82,82 7
5 1 2 25 50 368 75 75,150,225,300,368 18
5 2 4 8 16 38 11 11,22,33,38,38 4
7 0 1 7 14 24 7 7,14,21,24,24,24,24 3
7 0 1 14 28 75 21 21,42,63,75,75,75,75 5
7 1 2 49 49 205 196 196,205,205,205,205,205,205 9
7 1 2 49 98 955 196 196,392,588,784,955,955,955 24
7 2 4 8 16 30 9 9,18,27,30,30,30,30 3
p T columns ranks(1..p) critical
3 4 7 3,6,7
3 5 9 3,6,8
3 6 12 3,6,9
5 8 13 5,10,13,13,13
5 9 15 5,10,14,15,15
5 10 18 5,10,15,18,18
7 12 19 7,14,19,19,19,19,19
7 13 21 7,14,20,21,21,21,21
7 14 24 7,14,21,24,24,24,24
11 20 31 11,22,31,31,31,31,31,31,31,31,31
11 21 33 11,22,32,33,33,33,33,33,33,33,33
11 22 36 11,22,33,36,36,36,36,36,36,36,36
13 24 37 13,26,37,37,37,37,37,37,37,37,37,37,37
13 25 39 13,26,38,39,39,39,39,39,39,39,39,39,39
13 26 42 13,26,39,42,42,42,42,42,42,42,42,42,42
p D M columns rank
2 1 1 4 0
2 1 2 9 1
2 2 2 9 0
2 2 3 16 1
3 1 1 5 4
3 1 2 12 5
3 2 2 12 10
3 2 3 22 11
5 1 1 7 7
5 1 2 18 9
5 2 2 18 18
5 2 3 34 25
7 1 1 9 9
7 1 2 24 13
7 2 2 24 24
7 2 3 46 37
g free(T,C-,R-,C,R) capped(T,C-,R-,C,R)
1 2,2,2,4,2 2,2,2,3,2
2 3,4,4,6,4 3,4,4,6,4
3 4,6,6,9,8 5,8,8,11,8
4 6,12,12,16,12 6,12,12,15,12
5 7,16,16,20,18 7,15,15,19,18
6 8,20,20,25,24 9,24,24,28,24
7 10,30,30,36,32 10,29,29,34,32
8 11,36,36,42,40 12,40,40,46,40
9 12,42,42,49,48 13,47,47,53,50
10 14,56,56,64,60 14,54,54,61,60
11 15,64,64,72,70 16,69,69,76,72
12 16,72,72,81,80 17,78,78,86,84
13 18,90,90,100,96 19,95,95,104,98
14 19,100,100,110,108 20,106,106,115,112
15 20,110,110,121,120 21,116,116,126,125
16 22,132,132,144,140 23,138,138,148,144
17 23,144,144,156,154 24,150,150,161,159
18 24,156,156,169,168 26,174,174,186,180
19 26,182,182,196,192 27,188,188,200,197
20 27,196,196,210,208 28,202,202,215,214
21 28,210,210,225,224 30,230,230,243,239
22 30,240,240,256,252 31,246,246,260,258
23 31,256,256,272,270 33,276,276,291,285
24 32,272,272,289,288 34,294,294,309,306
25 34,306,306,324,320 35,311,311,327,326
t E l r u stock_dyadic necessary_at_tuple global_lower
0 68 6 167 21 68 67 67
1 77 10 267 24 77 76 76
2 85 13 1191 29 86 84 84
3 93 17 1064 33 94 92 92
5 109 24 4235 42 110 108 108
11 156 47 4181 65 157 155 155
15 187 61 18119 81 187 186 186
41 382 157 90170 179 383 381 381
42 389 161 62425 183 390 388 388
mu_lower 384337887562523603981338681/485286407410944035118223360 cost_upper 48112894818102197080170544367/12132160185273600877955584000 slack 415745922992206431651791633/12132160185273600877955584000
```

## Appendix B. Source declarations

All numbered excerpts below use the pinned checkout, relative to its root. Definition bodies are verbatim. For long theorems the excerpt stops at the proof delimiter. Local proof fragments retain indentation. Namespace openings, ambient variables and attributes can be checked in the named files. The separate binary arithmetic file and projective parameters follow the upstream excerpts.

### `src/Lib/Analysis/Integral/Tonelli.lean`

L82–83

```lean
noncomputable def geometricProb (t : ℝ) (n : ℕ) : ℝ≥0∞ :=
  (1 - ofReal (exp (-t))) * ofReal (exp (-t)) ^ n
```

### `src/Lib/WittJet/Basic.lean`

L48

```lean
abbrev WittIndex (ι : Type*) (n : ℕ) : Type _ := Σ _ : ι, Fin n
```

L52–53

```lean
abbrev JetRing (K : Type*) [CommSemiring K] (ι : Type*) (n : ℕ) : Type _ :=
  MvPolynomial (WittIndex ι n) K
```

L58–60

```lean
def coordWeight {M : Type*} [AddCommMonoid M] (p : ℕ) (n : ℕ) (ω : ι → M) :
    WittIndex ι n → M :=
  fun v => p ^ (v.2 : ℕ) • ω v.1
```

L64–66

```lean
abbrev totalWeightLE (p : ℕ) (K : Type*) [CommSemiring K] (n : ℕ) (d : ℕ) :
    Submodule K (JetRing K ι n) :=
  weightLE K (coordWeight p n (1 : ι → ℕ)) d
```

L99

```lean
abbrev monomialWeight : (WittIndex ι n →₀ ℕ) →+ ℕ := Finsupp.weight (coordWeight p n (1 : ι → ℕ))
```

L132–133

```lean
def multidegree (I : WittIndex ι n →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.weight (coordWeight p n fun l => Finsupp.single l 1) I
```

L183–184

```lean
def genericWittPoint : ι → WittVector p (JetRing K ι n) := fun l =>
  WittVector.mk p fun j => if h : j < n then X ⟨l, j, h⟩ else 0
```

L189–191

```lean
def eval {S : Type*} [CommRing S] [Algebra K S] (z : ι → WittVector p S) :
    JetRing K ι n →ₐ[K] S :=
  aeval fun v => (z v.1).coeff v.2
```

### `src/Lib/WittJet/Normalized.lean`

L31–32

```lean
abbrev normalizedWeight (ω : ι → ℝ) : WittIndex ι n → ℝ :=
  coordWeight p n (ω / (p : ι → ℝ) ^ (n - 1))
```

### `src/Lib/WittJet/Hasse.lean`

L38–40

```lean
def translate {S : Type*} [CommRing S] [Algebra K S] (y : ι → WittVector p S) :
    JetRing K ι n →ₐ[K] JetRing S ι n :=
  pullback n fun l => C (y l) + X l
```

L46–48

```lean
def hasseDeriv (I : WittIndex ι n →₀ ℕ) : Module.End K (JetRing K ι n) :=
  (lcoeff (JetRing K ι n) I).restrictScalars K ∘ₗ
    (translate n (genericWittPoint p K n)).toLinearMap
```

### `src/Lib/WittJet/Order.lean`

L61–62

```lean
def vanishingOrderGE (θ : ℝ) : Submodule K (JetRing K ι n) :=
  (weightGE K w θ).comap (translate n y).toLinearMap
```

### `src/Lib/WittJet/Ball.lean`

L55

```lean
abbrev WittSizeLE (n : ℕ) (c : ℝ) (x : WittVector p S) : Prop := x.IsIsobaricBelow (v.ball K) n c
```

L330–331

```lean
def HasSmallTerms (c : ℝ) (F : JetRing S σ n) : Prop :=
  ∀ I : WittIndex σ n →₀ ℕ, I.weight (coordWeight p n ω) ∈ A → F.coeff I ∈ v.ball K c
```

### `src/Lib/WittJet/Disc.lean`

L41–42

```lean
def wittDiscNorm : Valuation (JetRing K ι n) ℝ≥0 :=
  (v.polydiscNorm p n fun _ ↦ ρ).comap (translate (K := K) n x : JetRing K ι n →+* JetRing S ι n)
```

L90–91

```lean
abbrev HasOrderAt (t : ℕ) (c : ℝ) (F : JetRing K ι n) : Prop :=
  v.HasSmallTerms K p (1 : ι → ℕ) (.Iio t) c (translate n x F)
```

L137–138

```lean
abbrev weightValuation : Valuation (JetRing K ι n) ℝ≥0 :=
  wittDiscNorm (1 : Valuation K ℝ≥0) (0 : ι → WittVector p K) 1
```

### `src/New/WittVanishing/Atlas/Basic.lean`

L82–96

```lean
structure ChartFamily (A : Type) [CommRing A] (η : Type) where
  /-- The index sets of the charts and of the coordinates of a chart. -/
  (ChartIndex CoordIndex : Type)
  [fintypeChartIndex : Fintype ChartIndex]
  [fintypeCoordIndex : Fintype CoordIndex]
  /-- The coordinates `z` of a chart. -/
  coord : ChartIndex → CoordIndex → MvPolynomial η A
  /-- The weights `τ`: the logarithmic sizes allowed to the coordinates at infinite places, and
  their weights in weighted degrees. -/
  coordWeight : CoordIndex → ℝ
  /-- The multiplier `λ` of a chart. -/
  multiplier : ChartIndex → MvPolynomial η A
  /-- The bound for the `τ`-weighted degree of the polynomials in `z` with which `λ G` is compared.
  -/
  γ : ℝ
```

L101–108

```lean
structure Atlas (A : Type) [CommRing A] (ι δ : Type) where
  /-- The index set of the chart families. -/
  J : Type
  [fintypeFamilyIndex : Fintype J]
  /-- The inverted polynomials. -/
  den : δ → MvPolynomial ι A
  /-- The families, in the variables and the inverses. -/
  chartFamily : J → ChartFamily A (ι ⊕ δ)
```

L142–147

```lean
def ClearsPoles : Prop :=
  ∀ chart : ρ.ChartIndex, ∀ α ≥ (0 : ℝ), ∀ r ≥ (0 : ℝ),
    (∀ i, v.WittSizeLE 𝔽̄_[p] n (α * ρ.coordWeight i + r)
      (eval₂ (baseChange S σ) x (ρ.coord chart i))) →
      ghostComponent (n - 1) (eval₂ (baseChange S σ) x (ρ.multiplier chart)) * G ∈
        v.ball 𝔽̄_[p] ((α * ρ.γ + k * r) * p ^ (n - 1))
```

L172–173

```lean
def IsPoint {B : Type*} [CommRing B] (σ : A →+* B) (x : ι ⊕ δ → B) : Prop :=
  ∀ j, eval₂ σ (x ∘ Sum.inl) (𝒜.den j) * x (Sum.inr j) = 1
```

L209–230

```lean
structure VanishingChain where
  /-- The characteristic. -/
  p : ℕ
  [prime : Fact p.Prime]
  /-- The ring of functions. -/
  S : Type
  [commRing : CommRing S]
  [algebra : Algebra 𝔽̄_[p] S]
  /-- The map of the coefficients of the atlas to Witt vectors over `𝔽̄_p`. -/
  σ : A →+* WittVector p 𝔽̄_[p]
  /-- The point, with the inverses of the inverted polynomials. -/
  x : ι ⊕ δ → WittVector p S
  isPoint : 𝒜.IsPoint (baseChange S σ) x
  /-- The sets of valuations with a bound on `x`; only `cleared` constrains them. -/
  T : ℕ → Set (BoundedValuation n x)
  /-- An `𝔽̄_p`-point of `S`: the common zero of the functions cleared on some `T a`, `a < s`. -/
  π : S →ₐ[𝔽̄_[p]] 𝔽̄_[p]
  /-- If `G` has degree at most `k` (`valuesDegreeLE`) and the family `j` clears its poles at every
  member of `T a`, then `G` decays to order `k` on `T (a + 1)`, and `π G = 0` if `a < s`. -/
  cleared : ∀ j a, ∀ G ∈ valuesDegreeLE n k x,
    (∀ V ∈ T a, (𝒜.chartFamily j).ClearsPoles n k σ x V.v G) →
      (∀ V ∈ T (a + 1), G ∈ V.decayGE k) ∧ (a < s → π G = 0)
```

L241–243

```lean
abbrev VanishingChain.value (𝒯 : 𝒜.VanishingChain n s k) :
    MvPolynomial (ι ⊕ δ) A → WittVector 𝒯.p 𝒯.S :=
  eval₂ (baseChange 𝒯.S 𝒯.σ) 𝒯.x
```

L270–272

```lean
def width [Fintype ι] [Fintype δ] : ℕ :=
  card δ + card ι + card 𝒜.J + 2 +
    ∑ j, card (𝒜.chartFamily j).ChartIndex * (card (𝒜.chartFamily j).CoordIndex + 2)
```

L277–280

```lean
structure SizeLE (C : Set A) : Prop where
  den : ∀ j, 𝒜.den j ∈ smallPolysOver Y C ι
  coord : ∀ j f i, (𝒜.chartFamily j).coord f i ∈ smallPolysOver Y C (ι ⊕ δ)
  mult : ∀ j f, (𝒜.chartFamily j).multiplier f ∈ smallPolysOver Y C (ι ⊕ δ)
```

L294–308

```lean
structure HasLargeMultipliers (𝒜 : Atlas (𝓞 F) ι δ) (x : ι ⊕ δ → F) : Prop where
  isPoint : 𝒜.IsPoint (algebraMap (𝓞 F) F) x
  /-- The bound for absolute logarithmic heights is for the coordinates, not for the inverses. -/
  height_le : ∀ l, absLogHeight₁ (x (.inl l)) ≤ H
  abs_coordWeight_le : ∀ j i, |(𝒜.chartFamily j).coordWeight i| ≤ H
  abs_γ_le : ∀ j, |(𝒜.chartFamily j).γ| ≤ H
  /-- Each place `v` has a chart of the family `ρ` whose coordinates are near `R`: congruent to
  elements of `R` modulo its modulus at a prime, at most `exp (τ i)` at infinity. Its multiplier
  `λ(x)` is not zero. The mean of `log |λ(x)|_v`, with the weights `[F_v : ℚ_v] / [F : ℚ]` of the
  product formula, is at least `γ + g`. -/
  exists_chart : ∀ j, let ρ := 𝒜.chartFamily j
    ∃ chart : Place F → ρ.ChartIndex,
      (∀ v i, R.IsNear (ρ.coordWeight i) (aeval x (ρ.coord (chart v) i)) v) ∧
      (∀ v, aeval x (ρ.multiplier (chart v)) ≠ 0) ∧
      ρ.γ + g ≤ placeAverage fun v ↦ Real.log (v.abs (aeval x (ρ.multiplier (chart v))))
```

### `src/New/WittVanishing/Range.lean`

L101–119

```lean
structure InVanishingRange (R : OrderWithModulus F) (a s n Y : ℕ) (Λ H : ℝ) : Prop where
  /-- The Witt vectors have positive length (depth) `n`. -/
  depth_pos : 0 < n
  /-- The bound `Y` is large against the depth. -/
  mul_depth_le : 256 * n ≤ Y
  /-- The bound `a` for the width exceeds the length of the chains and is at most `Y`. -/
  width_mem : a ∈ Set.Ioc s Y
  /-- The bound `Λ` for a log house is not negative. -/
  coeffSize_nonneg : 0 ≤ Λ
  /-- `H ≥ Y ^ (2 ^ 35 N) ℓ ^ (2 ^ 21 n)`, so that the scales of the proof exist. -/
  degree_le : Y ^ (2 ^ 35 * ((s + 3) ^ 2 * a * n)) * (1 + log (finrank ℚ F)) ^ (2 ^ 21 * n) ≤ H
  /-- `R` has small interpolants above a threshold `E ≥ 1` with `H ≥ Y ^ (2 ^ 13 N) (Λ + E)`, so
  that the constants and the factor `m` of the interpolants are small against `H`. The condition
  reads only the numbers `L`, `W`, `U`, `J` of `HeightScales`, not its cone of filtrations. -/
  exists_threshold : ∃ E, 1 ≤ E ∧ SmallInterpolantsAbove n E R.toSubring ∧
    Y ^ (2 ^ 13 * ((s + 3) ^ 2 * a * n)) * (Λ + E) ≤ H
  /-- Half of the surplus `H / Y ^ 2` that the theorem asks of the multipliers pays for the mean log
  radius from which adelic boxes meet the modulus of `R`. -/
  minkowskiThreshold_le : R.minkowskiThreshold ≤ H / Y ^ 2 / 2
```

### `src/New/WittVanishing/DigitHeight/Scales.lean`

L43–57

```lean
structure HeightScales extends FiltrationCone F where
  /-- A bound for `n`, `log [F : ℚ]` and `√(log J)`. -/
  L : ℕ
  /-- The unit for the sizes of integers and for heights. -/
  J : ℝ
  /-- There is at least one digit. -/
  depth_pos : 0 < n
  /-- The bound `L` is large against the number of digits. -/
  le_L : 1000 * n ≤ L
  /-- The number `L` bounds the logarithm of the degree of `F`. -/
  log_finrank_le : log (finrank ℚ F) ≤ L
  /-- The number `L²` bounds `log J`. -/
  J_le_exp : J ≤ exp (L ^ 2)
  /-- The unit is at least `U ^ 4096 = L ^ (2 ^ 21 n)`, in the notation below. -/
  le_J : L ^ (2 ^ 21 * n) ≤ J
```

L91

```lean
def W : ℕ := S.L ^ (32 * n)
```

L96

```lean
def U : ℕ := S.W ^ 16
```

### `src/New/WittVanishing/FiltrationLiouville/Points.lean`

L43–68

```lean
structure JetScales {F : Type} [Field F] [NumberField F] (R : Subring (𝓞 F)) (n : ℕ) (C : Type)
    [Fintype C] extends HeightScales F n where
  /-- The base of the denominators. -/
  t₀ : ℕ
  /-- The size of the base: `J ≤ W⁴ log t₀ ≤ 2 J`, as the fraction height bound asks
  (`SmallInterpolants.ht_sub_pair_le`). -/
  log_mem : toHeightScales.W ^ 4 * Real.log t₀ ∈ Set.Icc J (2 * J)
  /-- The largest exponent of `t₀` in a denominator. -/
  maxExponent : ℕ
  /-- Exponents are within the range of the fraction height bound. -/
  maxExponent_le : maxExponent ≤ toHeightScales.W ^ 5
  /-- The error ratio `ρ`, a large number: the duality matches degrees and orders of vanishing up to
  a relative error of order `1 / ρ`. Numbers of steps are bounded by powers of `ρ`. -/
  errorRatio : ℕ
  /-- Multiples `m x` of the `x ∈ R`, with one `m ≠ 0`, are values of small polynomials over `ℤ`
  with vanishing derivatives (`SmallInterpolants`). -/
  interpolants : toHeightScales.SmallInterpolants R
  /-- There is at least one block. -/
  nonempty_wittIndex : Nonempty (WittIndex C n)
  /-- The ratio `ρ` is large against the number of Witt coordinates and digits
  (`Margins.mul_le_ρ`). -/
  mul_le_errorRatio : 2 ^ 113 * (Fintype.card (WittIndex C n) * n) ≤ errorRatio
  /-- Errors are `ρ ^ j J` with `j + 2 ≤ 10 b`, and the largest denominator has logarithm at least
  `ρ ^ (20 b) J`. So relative errors are at most `ρ ^ (-10 b - 2)`, below the bound
  `ρ ^ (-10 b) / (8 ρ)` of jet duality (`Margins.relLowerBound`, `NearlyContains.relVal_lt`). -/
  pow_le : errorRatio ^ (20 * Fintype.card (WittIndex C n)) * toHeightScales.W ^ 4 ≤ maxExponent
```

### `src/New/WittVanishing/FiltrationLiouville/ModPrimes.lean`

L54

```lean
abbrev N : ℝ := X.errorRatio / 2 ^ 30
```

### `src/New/WittVanishing/OneDenominator/Defs.lean`

L89–90

```lean
def homogenizedDen (o : Option η) (I : Finset δ) : MvPolynomial (Option η) A :=
  X o * homogenize none some m (∏ i ∈ I, den i)
```

L120–143

```lean
structure PolynomialSystem (n s k : ℕ) where
  /-- The weight `c_l` of the variable `l`: its value at the solution is at most about `t ^ c_l`,
  and the proof divides it by `t ^ c_l`. -/
  denomExponent : ι → ℕ
  /-- The variable with the value `t` at the solution. -/
  u : ι
  /-- The index sets of the coordinates of `x` and of the inverted polynomials. -/
  (PointIndex DenIndex : Type)
  [fintypeDenIndex : Fintype DenIndex]
  /-- The variables for `Γ`, at `none`, and for the `Γ x_l`. -/
  proj : Option PointIndex → ι
  /-- The inverted polynomials in `x`. -/
  den : DenIndex → MvPolynomial PointIndex (𝓞 F)
  /-- A bound `m` for the degree of their product. -/
  denDegree : ℕ
  /-- The relations, polynomials in the variables, `x` and the inverses that vanish at the
  solution. -/
  relation : ι → MvPolynomial ((ι ⊕ PointIndex) ⊕ DenIndex) (𝓞 F)
  denomExponent_pos : ∀ l, 0 < denomExponent l
  denomExponent_u : denomExponent u = 1
  denomExponent_proj : ∀ o, denomExponent (proj o) = denomExponent (proj none)
  /-- The product of a variable with a form of degree `1 + m` in `(Γ : Γ x)` has weight at most
  `k`. -/
  add_le : ∀ l, denomExponent l + (1 + denDegree) * denomExponent (proj none) ≤ k
```

L152

```lean
abbrev Entry : Type := (ι ⊕ D.PointIndex) ⊕ D.DenIndex
```

L155

```lean
abbrev denWeight : ℕ := (1 + D.denDegree) * D.denomExponent (D.proj none)
```

L171–180

```lean
abbrev atlas : Atlas (𝓞 F) (ι ⊕ D.PointIndex) D.DenIndex where
  J := Unit
  den i := rename .inr (D.den i)
  chartFamily _ :=
    { ChartIndex := Unit
      CoordIndex := ι
      coord _ l := X (.inl (.inl l))
      coordWeight l := D.denomExponent l + n
      multiplier _ := X (.inl (.inl D.u)) ^ k
      γ := k - 1 }
```

L193–195

```lean
def HasVanishingChain (N : ℕ) : Prop :=
  ∃ 𝒯 : D.atlas.VanishingChain n s k, N < 𝒯.p ∧ ∀ l i, ∀ V ∈ 𝒯.T i,
    V.v.WittSizeLE 𝔽̄_[𝒯.p] n (-(k * V.bound)) (𝒯.value (D.relation l))
```

L200–216

```lean
structure IsSolution (R : Subring (𝓞 F)) (t : ℕ) (Λ : ℝ) (M : 𝓞 F) (y : ι → 𝓞 F)
    (z : D.Entry → F) : Prop where
  /-- The products of inverted polynomials come from integer polynomials of degree at most `m` and
  `l¹`-norm at most `2 ^ m` in `x` and in members of `R` of size at most `Λ` (`smallPolysOver`). -/
  den_mem : ∀ I, ∏ i ∈ I, D.den i ∈ smallPolysOver D.denDegree (R.logHouseBall Λ) _
  /-- So do the relations, with `k` for `m`. -/
  relation_mem : ∀ l, D.relation l ∈ smallPolysOver k (R.logHouseBall Λ) _
  /-- The integer `y l` lies in `R`, and its house is at most `exp 1 * t ^ c_l`. -/
  mem : ∀ l, y l ∈ R.logHouseBall (D.denomExponent l * Real.log t + 1)
  isPoint : D.atlas.IsPoint (algebraMap _ F) z
  /-- The first entries are the integers. -/
  apply_inl : ∀ l, z (.inl (.inl l)) = y l
  /-- The entry `x_l` is the ratio of the integers `Γ x_l` and `Γ`. -/
  apply_proj : ∀ l, y (D.proj (some l)) = z (.inl (.inr l)) * y (D.proj none)
  eval_den : eval (y ∘ D.proj) (homogenizedDen D.denDegree D.den none .univ) = M
  aeval_relation : ∀ l, aeval z (D.relation l) = 0
  apply_u : y D.u = t
```

L235–237

```lean
def HasVanishing (M : 𝓞 F) (t : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (D : PolynomialSystem F ι n s k), Fintype.card ι ≤ a →
    ∀ y z, D.IsSolution R t Λ M y z → ∀ N, D.HasVanishingChain N
```

### `src/New/WittVanishing/OneDenominator/SolutionAtPrime.lean`

L54

```lean
abbrev varWeight : Option ι → ℕ := (·.elim 1 D.denomExponent)
```

L61–64

```lean
def paddedDen (o : Option ι) (o' : Option D.PointIndex) (I : Finset D.DenIndex) :
    MvPolynomial (Option ι) (𝓞 F) :=
  X o * X none ^ (k - D.denWeight - D.varWeight o) *
    rename (some ∘ D.proj) (homogenizedDen D.denDegree D.den o' I)
```

L73–77

```lean
def projCoord : Option D.Entry → MvPolynomial (Option ι) (𝓞 F)
  | none => D.paddedDen none none .univ
  | some (.inl (.inl l)) => D.paddedDen (some l) none .univ
  | some (.inl (.inr l)) => D.paddedDen none (some l) .univ
  | some (.inr i) => D.paddedDen none none (.erase .univ i)
```

L82

```lean
abbrev formDegree (_ : PolynomialSystem F ι n s k) : ℕ := k ^ 3
```

L95

```lean
abbrev Coordinate (_ : PolynomialSystem F ι n s k) : Type := Fin (s + 1) × Option ι ⊕ Option ι
```

L99

```lean
abbrev copy (a : Fin (s + 1)) (o : Option ι) : D.Coordinate := .inl (a, o)
```

L109–113

```lean
def graph (b : Bool) : D.Coordinate → MvPolynomial (Option ι) (𝓞 F)
  | .inl (_, o) => X o
  | .inr none => X (some D.u) ^ D.formDegree + D.projCoord none ^ k ^ 2
  | .inr (some l) =>
    if b then bind₁ D.projCoord (homogenize none some (k ^ 2) (D.relation l)) else 0
```

L117–119

```lean
def graphPoint [NumberField F] (v : PadicIntPoint F) (b : Bool) (z : Option ι → ℤ_[v.p])
    (c : D.Coordinate) :=
  eval₂ v.toPadicInt z (D.graph b c)
```

L123

```lean
def activeFrom : D.Coordinate → ℕ := Sum.elim (·.1) 0
```

L127

```lean
def weight : D.Coordinate → ℕ := Sum.elim (D.varWeight ·.2) fun _ ↦ D.formDegree
```

L134–135

```lean
def activePoleWeight (i : ℕ) : D.Coordinate → NNReal :=
  {c | D.activeFrom c ≤ i ∧ c ≠ D.copy 0 D.u}.indicator (D.weight · / D.formDegree)
```

L172–173

```lean
theorem card_wittIndex :
    Fintype.card (WittIndex D.Coordinate n) = (s + 2) * Fintype.card (Option ι) * n := by
```

L181

```lean
abbrev activeBlocks (i : ℕ) : Finset (WittIndex D.Coordinate n) := {β | D.activeFrom β.1 ≤ i}
```

L191–215

```lean
structure ScaledSolution (R : Subring (𝓞 F)) extends JetScales R n D.Coordinate where
  /-- The exponent in `t = t₀ ^ e`. -/
  e : ℕ
  /-- The degree `k` is large against the number `𝔟` of Witt components; `2 ^ 12` is a crude factor
  for the comparisons of `k` and `k²` with `n` and `𝔟`. -/
  mul_card_le : 2 ^ 12 * Fintype.card (WittIndex D.Coordinate n) ≤ k
  /-- So `t₀ ^ maxExponent = t ^ β`, with `β = formDegree`. -/
  exponent_eq : maxExponent = D.formDegree * e
  /-- The duality between polynomials and filtrations (`JetDuality`) serves degrees up to
  `errorRatio / 2 ^ 30` units. This is enough for `s` rounds, each of which multiplies degrees by
  `20 β + 3 ≤ k⁴` (`roundExponent`): of the further `k ^ 11`, the part `k⁵ = k² β` is the order of
  the first degree, and `k⁶ ≥ 2 ^ 36` absorbs the constants (`roundExponent_mul_add_le_N`). -/
  le_errorRatio : k ^ (4 * s + 11) ≤ errorRatio
  /-- The integers that solve the system. -/
  y : ι → 𝓞 F
  /-- The values of the entries: `y`, the point `x` and the inverses of the `den i` at it. -/
  z : D.Entry → F
  /-- The value `M = d(y)` of the common denominator `d`. -/
  denValue : 𝓞 F
  ne_zero : denValue ≠ 0
  coprime : IsCoprime (t₀ : 𝓞 F) denValue
  /-- The house of `M` is at most `exp (-1) * t ^ k`. -/
  denValue_mem : denValue ∈ R.logHouseBall (k * Real.log (t₀ ^ e : ℕ) - 1)
  /-- The constants in the polynomials have `log⁺` house at most `J / errorRatio`. -/
  isSolution : D.IsSolution R (t₀ ^ e) (J / errorRatio) denValue y z
```

L231

```lean
abbrev t : ℕ := S.t₀ ^ S.e
```

L254

```lean
abbrev smallPolys (g : ℕ) := smallPolysOver g (R.logHouseBall (S.J / S.errorRatio)) (Option ι)
```

L364–366

```lean
def numerator : D.Coordinate → 𝓞 F
  | .inl (_, o) => o.elim 1 S.y
  | .inr o => o.elim (S.t ^ D.formDegree + S.denValue ^ k ^ 2) 0
```

L405–406

```lean
def solutionPoint (st : FiltrationCone.Stage F) (c : D.Coordinate) : ℤ_[st.2.p] :=
  Ring.inverse (S.t : ℤ_[st.2.p]) ^ D.weight c * st.2.toPadicInt (S.numerator c)
```

L515–521

```lean
structure SolutionAtPrime where
  /-- The exponent and the prime. -/
  stage : FiltrationCone.Stage F
  isUnit_t : IsUnit (S.t : ℤ_[stage.2.p])
  isUnit_denValue : IsUnit (stage.2.toPadicInt S.denValue)
  /-- The prime does not divide `t ^ β + M ^ k²`. -/
  isUnit_numerator : IsUnit (stage.2.toPadicInt (S.numerator (.inr none)))
```

L538

```lean
abbrev prime : PadicIntPoint F := Y.stage.2
```

L541

```lean
abbrev ConstantField : Type := 𝔽̄_[Y.prime.p]
```

L552–553

```lean
abbrev forms := weightedHomogeneousSubmodule 𝕜
  (normalizedWeight Y.prime.p (n := n) (D.weight ·))
```

L576–577

```lean
abbrev genericCoord : D.Coordinate → WittVector Y.prime.p (JetRing 𝕜 D.Coordinate n) :=
  genericWittPoint Y.prime.p 𝕜 n
```

L588–589

```lean
abbrev evalCopy (a : Fin (s + 1)) :=
  eval₂Hom (baseChange _ Y.prime.toWittVector) (Y.genericCoord ∘ D.copy a)
```

L594–595

```lean
def toJetRing : MvPolynomial (Option ι) (𝓞 F) →+* JetRing 𝕜 D.Coordinate n :=
  (ghostComponent (n - 1)).comp (Y.evalCopy 0)
```

L661–662

```lean
def orderAlongGraph (i : ℕ) (r : ℝ) : Submodule 𝕜 (JetRing 𝕜 D.Coordinate n) :=
  ⨅ z, orderGEAt _ (D.graphPoint Y.prime b z) (D.activeBlocks i) r
```

L675

```lean
abbrev graphError (a c) := Y.genericCoord c - Y.evalCopy a (D.graph b c)
```

L713–714

```lean
abbrev poleLE (i : ℕ) : ℝ → Submodule 𝕜 (JetRing 𝕜 D.Coordinate n) :=
  weightLE 𝕜 (normalizedWeight Y.prime.p (D.activePoleWeight i ·))
```

### `src/New/WittVanishing/OneDenominator/ReductionToForms.lean`

L72

```lean
abbrev multiplierForm := Y.toJetRing (X (some D.u)) ^ β
```

L76

```lean
abbrev denominatorForm := Y.toJetRing (D.projCoord none) ^ k ^ 2
```

L82

```lean
abbrev numeratorForm := ghostComponent (n - 1) (Y.genericCoord (.inr none))
```

L118

```lean
abbrev pointIdeal := Ideal.comap (padicEval 𝕜 n (S.solutionPoint Y.stage)) ⊥
```

L122

```lean
abbrev JetLocalization : Type := Localization.AtPrime Y.pointIdeal
```

L135

```lean
def homogeneousVar (o : Option ι) := φ𝒲 (Y.genericCoord (D.copy 0 o))
```

L181–184

```lean
def universalPoint : D.Entry → WittVector 𝐩 Y.JetLocalization :=
  let z := Sum.elim (fun l ↦ Ring.inverse (𝐱 none ^ D.denomExponent l) * 𝐱 (some l))
    fun l ↦ 𝐱 (D.proj (some l)) * Ring.inverse (𝐱 (D.proj none))
  Sum.elim z fun i ↦ Ring.inverse (eval₂ κ z (D.atlas.den i))
```

L253–256

```lean
def clearedIdeal : ℕ → Ideal (JetRing 𝕜 D.Coordinate n)
  | 0 => span {f ∈ 𝒜 β | ∃ b, f ∈ Y.orderAlongGraph b 0 1}
  | i + 1 =>
    span {f ∈ 𝒜 β | δ ^ 3 * υ * f ∈ (clearedIdeal i ⊔ span {T̄ * δ ^ 4}).integralClosure}
```

L295

```lean
abbrev dependenceIdeal (i : ℕ) := 𝔳 i ⊔ span {T̄ * δ ^ 4}
```

L301

```lean
abbrev clearingFactor := ζ ^ 6 * (δ ^ 3 * υ)
```

L372–376

```lean
structure Tube (i : ℕ) where
  /-- The valuation. -/
  v : Valuation Y.JetLocalization ℝ≥0
  le_one (f) : v (φ f) ≤ 1
  le_pow {f} : f ∈ 𝔳 i → v (φ f) ≤ v (φ δ) ^ 3
```

L412

```lean
abbrev divisionCost : ℝ := k * -Real.log (w.v ((𝐝).coeff 0))
```

L431–438

```lean
def boundedValuation : BoundedValuation n Y.universalPoint where
  v := w.v
  bound := .mk 𝗁 w.divisionCost_nonneg
  le o := by
    have numerator : w.v.WittSizeLE 𝕜 n 0 (𝐝 ^ 1 * Y.universalPoint o) := by
      simpa only [pow_one, eval₂_projCoord_some, mul_comm] using
        w.wittSizeLE_zero (D.projCoord (some o))
    simpa using w.wittSizeLE_of_pow_mul (m := 1) (by lia [S.depth_pos, S.mul_n_le]) numerator
```

L531–532

```lean
theorem hasVanishingChain_of_eval_eq_zero (zero : 𝔳 s ≤ Y.pointIdeal) {N : ℕ}
    (hN : N < Y.prime.p) : D.HasVanishingChain N := by
```

### `src/New/WittVanishing/OneDenominator/Rounds.lean`

L130

```lean
abbrev powerIdeal (i : ℕ) := (.span {Y.clearingFactor} * 𝔳 i) ^ m[i]
```

L336–337

```lean
theorem ScaledSolution.hasVanishingChain (S : ScaledSolution D R) (N : ℕ) :
    D.HasVanishingChain N := by
```

### `src/New/WittVanishing/OneDenominator/Negligible.lean`

L67

```lean
def roundExponent (i : ℕ) : ℕ := (20 * D.formDegree + 3) ^ i * (2 * k ^ 2)
```

L109–119

```lean
structure SolutionWithDuality extends SolutionAtPrime S where
  /-- The unit of degrees; each use of duality loses ten for each Witt coordinate. Orders and
  weights `θ` of filtrations correspond to orders and degrees `θ * unit` of polynomials. -/
  unit : ℕ
  unit_pos : 0 < unit
  /-- At most `unit` factors are lost in passing from the integral closure of the ideal
  `𝔳 i + (T̄ δ⁴)` (`dependenceIdeal`) to this ideal. -/
  integralClosure_pow_le : ∀ i < s, letI W := toSolutionAtPrime.dependenceIdeal i
    ∀ l : ℕ, W.integralClosure ^ (l + unit) ≤ W ^ l
  /-- Duality holds for polynomials of degree up to `N * unit`. -/
  jetDuality : JetDuality unit (S.distributionFiltrations stage) (S.solutionPoint stage)
```

L150

```lean
abbrev topDegree : ℝ := (D.roundExponent s * Y.unit) • (11 * D.formDegree)
```

L157

```lean
def graphOrder : ℕ := k ^ 2 * Y.unit
```

L161

```lean
abbrev graphIdeal (b i) := coreIdeal 𝒜 L (Y.orderAlongGraph b i Y.graphOrder)
```

L167–168

```lean
abbrev liouvilleIdeal (I) (i G : ℕ) :=
  (I ⊔ coreIdeal 𝒜 L (Y.poleLE i (G - Y.graphOrder))) ⊓ (I ⊔ .span {Y.numeratorForm ^ G})
```

L172

```lean
abbrev killedIdeal (U) := coreIdeal 𝒜 L (Y.jetDuality.annihilator U)
```

L291–293

```lean
def IsNegligible : Prop :=
  ∃ U, S.NearlyContains S.solutionPoint (D.activeBlocks i) j U ∧
    ∀ Y, I Y ≤ Y.killedIdeal (U Y.stage)
```

L385–386

```lean
variable {B : ℕ} (many : (n * (6 * D.formDegree * S.errorRatio) + 2) ^ (n + 2) < B)
  (le_prime : B ≤ Y.prime.p)
```

L393–396

```lean
theorem distributionsAt_le_of_line (b) {y l T θ U} (heavy : (P Y.stage).weightGE 1 S.N ≤ U)
    (line : ∀ a : Fin B, (P Y.stage).distributionsAt
      (D.graphPoint _ b (Function.update y l (a : ℕ))) T (θ + 2) ≤ U) :
    (P Y.stage).distributionsAt (D.graphPoint _ b y) T θ ≤ U := by
```

L476

```lean
  let B := (S.errorRatio ^ 2) ^ (n + 2)
```

### `src/New/WittVanishing/OneDenominator/Main.lean`

L66–72

```lean
theorem hasVanishing_of_smallInterpolants {F : Type} [Field F] [NumberField F]
    {R : Subring (𝓞 F)} {a s n k e : ℕ} {Λ : ℝ} {S : DigitHeight.HeightScales F n}
    (interpolants : S.SmallInterpolants R) (hk : 2 ^ 13 * (s + 3) * a * n ≤ k)
    (le_e : k ^ (160 * ((s + 3) ^ 2 * a * n)) ≤ e) (le_W : k ^ 3 * e ≤ S.W)
    (Λ_le : Λ ≤ S.J / (k ^ 3 * e : ℕ))
    {M : 𝓞 F} (M_mem : M ∈ R.logHouseBall (k * (e * S.J) - 1)) (ne_zero : M ≠ 0) :
    ∃ t : ℕ, Real.log t ∈ Set.Icc (e * S.J) (2 * (e * S.J)) ∧ HasVanishing R a s n k Λ M t := by
```

L98–106

```lean
  let ε := k ^ (4 * s + 11)
  have ε_pos : 0 < ε := pow_pos k_pos _
  have pow_le : ε ^ (20 * w) ≤ k ^ 3 * e := calc
    _ ≤ k ^ (160 * ((s + 3) ^ 2 * a * n)) := by
      -- Here `4 s + 11 ≤ 4 (s + 3)` and `4 · 20 · 2 = 160`.
      grw [← pow_mul, w_le]
      exact Nat.pow_le_pow_right k_pos (by lia)
    _ ≤ e := le_e
    _ ≤ k ^ 3 * e := Nat.le_mul_of_pos_left e (pow_pos k_pos 3)
```

### `src/New/WittVanishing/JetElimination/Defs.lean`

L57–71

```lean
structure Disc where
  /-- The ring of the coordinates of the centre. -/
  {S : Type}
  [commRing : CommRing S]
  [algebra : Algebra K S]
  /-- The valuation that measures sizes. -/
  v : Valuation S ℝ≥0
  [isTrivialOn : v.IsTrivialOn K]
  /-- The centre. -/
  x : ι → WittVector p S
  /-- A bound for the size of the centre. -/
  σ : ℝ≥0
  /-- The radius is `exp (-ρ)`. -/
  ρ : ℝ≥0
  size_le l : v.WittSizeLE K n σ (x l)
```

L77–78

```lean
abbrev Disc.ofType (D : Disc p ι K n) (c : ℝ × ℝ) : Submodule K (JetRing K ι n) :=
  (D.v.wittDiscNorm D.x (-D.ρ)).ball K (c.1 * D.σ - c.2 * D.ρ)
```

L83

```lean
abbrev discsOfType (c : ℝ × ℝ) : Set (Disc p ι K n) := {D | F ∈ D.ofType c}
```

L94–98

```lean
def smallOn : Submodule K (JetRing K ι n) where
  carrier := {F | F ∈ (weightValuation p K ι n).ball K c.1 ∧ ∀ D ∈ 𝒟, F ∈ D.ofType c}
  zero_mem' := by simp
  add_mem' := by simp +contextual [add_mem]
  smul_mem' := by simp +contextual [Submodule.smul_mem]
```

L142–143

```lean
def HasEliminant (S : Set (WittIndex ι n)) (C : ℝ) : Prop :=
  ∃ η > 0, ∃ R ∈ supported K S, R ≠ 0 ∧ R ∈ smallOn 𝒟 (C * η, η)
```

L151

```lean
def eliminationDegree (b N : ℕ) : ℕ := (b * N + 2) ^ (b + 2)
```

### `src/New/WittVanishing/JetElimination/Eliminant.lean`

L61–62

```lean
def taylorRow (α : WittIndex ι n →₀ ℕ) : JetRing K ι n →ₗ[K] s → JetRing K ι n :=
  .pi fun β ↦ (lcoeff _ β.1).restrictScalars K ∘ₗ .mulRight K (monomial α 1) ∘ₗ (T).toLinearMap
```

L117–118

```lean
def wronskian (u : s → JetRing K ι n) : JetRing K ι n :=
  (Matrix.of fun k ↦ taylorRow p K s 0 (u k)).det
```

L131–133

```lean
def exponentsOutside : Finset (WittIndex ι n →₀ ℕ) :=
  Set.Finite.toFinset (s := {β | monomialWeight p β ≤ d ∧ ∀ v ∈ S, β v = 0}) <|
    (Finsupp.finite_of_nat_weight_le _ coordWeight_one_ne_zero d).subset fun _ ↦ And.left
```

L199–209

```lean
structure AllowedRow (𝒟 : Set (Disc p ι K n)) (N d : ℕ) where
  /-- The bound for the weight of `u`. The larger it is, the higher is the order of `u`. -/
  y : ℕ
  /-- The polynomial whose Taylor expansion is taken. -/
  u : JetRing K ι n
  /-- The shift. -/
  α : WittIndex ι n →₀ ℕ
  /-- The polynomial has weight at most `y`, and order `y / N` on `𝒟`. -/
  mem : u ∈ smallOn 𝒟 (y, y / N)
  /-- The polynomial and the shift together have weight at most `d`. -/
  le : y + monomialWeight p α ≤ d
```

L217–221

```lean
theorem exists_det_heavy_rows [DecidableEq ι] (hγ : 0 < γ) (hS : IsLowerSet S)
    (hFS : F ∈ supported K S) (hF₀ : F ≠ 0) (hF : F ∈ V γ * A c) :
    ∃ W : Matrix 𝐬 𝐬 (JetRing K ι n), W.det ≠ 0 ∧ W.det ∈ supported K S ∧
      ∀ k, ∃ x : AllowedRow 𝒟 N d,
        W k = taylorRow p K 𝐬 x.α x.u ∧ d ≤ x.y + monomialWeight p x.α + (γ + c) := by
```

L290–292

```lean
theorem exists_eliminant (hN : 0 < N) (hγ : 0 < γ) (hS : IsLowerSet S) {t : ℕ}
    (ht : Sᶜ.ncard = t) (hFS : F ∈ supported K S) (hF₀ : F ≠ 0) (hF : F ∈ Ideal.span (V γ)) :
    HasEliminant 𝒟 S ((N + 2) ^ (t + 2)) := by
```

### `src/New/WittVanishing/JetElimination/Main.lean`

L43

```lean
abbrev firstCoords : Set (WittIndex ι n) := {v | (v.2 : ℕ) = 0}
```

L136

```lean
noncomputable abbrev orderValuation : Valuation (JetRing K ι n) ℝ≥0 := wittDiscNorm 1 x (-1)
```

L155–158

```lean
theorem mul_order_le_weight (misses : ∀ G ∈ supported K S, eval K n x G = 0 → G = 0)
    (first : firstCoords ι n ⊆ S) (hy : y ∉ S) (hS : IsLowerSet (insert y S)) (hF : F ≠ 0)
    (hFS : F ∈ supported K (insert y S)) (weight_le : F ∈ (weightValuation p K ι n).ball K w)
    (order_ge : F ∈ (orderValuation x).ball K (-η)) : p * η ≤ w := by
```

L206–210

```lean
theorem HasEliminant.exists_mem_supported_mem_span_hasseDeriv {γ θ C : ℝ}
    (h : HasEliminant (discsOfType p Q (γ, θ)) (insert y S) C) (lt : C < p)
    (first : firstCoords ι n ⊆ S) (hy : y ∉ S) (hS : IsLowerSet (insert y S)) :
    ∃ G ∈ supported K S, G ≠ 0 ∧
      G ∈ Ideal.span {D | ∃ I, monomialWeight p I < θ ∧ hasseDeriv p K I Q = D} := by
```

L241–244

```lean
theorem exists_eliminant_of_isLowerSet [Finite ι] {γ N t : ℕ} (hQ : Q ∈ totalWeightLE p K n γ)
    (hQ₀ : Q ≠ 0) (hN : 0 < N) (hγ : 0 < γ) (hp : (N + 2) ^ (t + 2) < p)
    (first : firstCoords ι n ⊆ S) (hS : IsLowerSet S) (ht : Sᶜ.ncard = t) :
    HasEliminant (discsOfType p Q (γ, (t + 1) * (γ / N))) S ((N + 2) ^ (t + 2)) := by
```

L330–332

```lean
theorem HasEliminant.exists_mem_smallOn_order_one {𝒟 : Set (Disc p ι K n)} {κ : ℝ}
    (h : HasEliminant 𝒟 (firstCoords ι n) κ) :
    ∃ H ≠ 0, H ∈ smallOn 𝒟 ((Nat.card (WittIndex ι n) + 2) * κ, 1) := by
```

L360–366

```lean
variable {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] {m : ℕ} {Q : JetRing K ι (m + 1)}
  [CharP K p] [PerfectField K] [Infinite K] [Fintype ι] [Nonempty ι] {N θ : ℕ} (hN : 0 < N)
  (hθ : 0 < θ) (hQ : Q ≠ 0) (hp : eliminationDegree (Fintype.card ι * (m + 1)) N < p)
  (degree : Q ∈ totalWeightLE p K _ (N * θ))
include hN hθ hQ hp degree

local notation "κ" => eliminationDegree (Fintype.card ι * (m + 1)) N
```

L375–376

```lean
theorem exists_mem_smallOn_eliminationDegree :
    ∃ H ≠ 0, H ∈ smallOn (discsOfType p Q ((N * θ : ℕ), θ)) (κ, 1) := by
```

L410–415

```lean
theorem jet_elimination :
    ∃ h : MvPolynomial ι K, h ≠ 0 ∧ h.totalDegree ≤ κ ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (v : Valuation S ℝ≥0) [v.IsTrivialOn K]
        {x : ι → WittVector p S} {σ ρ : ℝ}, 0 ≤ σ → 0 ≤ ρ → (∀ l, v.WittSizeLE K (m + 1) σ (x l)) →
          v.HasOrderAt x θ (θ * (N * σ - ρ)) Q →
          aeval (fun l ↦ (x l).coeff 0) h ∈ v.ball K (κ * σ - ρ) := by
```

### `src/New/WittVanishing/JetElimination/Line.lean`

L38–43

```lean
theorem eq_zero_of_forall_mem_vanishingOrderGE {N δ : ℕ} (hN : 0 < N) (hδ : 0 < δ)
    (hp : eliminationDegree n N < p) {Q : JetRing K Unit n}
    (degree : Q ∈ weightLE K (normalizedWeight p 1) (N * δ : ℕ))
    (order : ∀ a ≤ eliminationDegree n N,
      Q ∈ vanishingOrderGE (fun _ ↦ (a : WittVector p K)) (normalizedWeight p 1) δ) :
    Q = 0 := by
```

L77–83

```lean
theorem eval_eq_zero_of_vanishingOrderGE_on_line {ι κ : Type} [DecidableEq ι] {d e δ : ℕ}
    (pos : 0 < d * e) (hδ : 0 < δ) (hp : eliminationDegree n (d * e) < p)
    {Ξ : κ → MvPolynomial ι (WittVector p K)} (degree_le : ∀ c, (Ξ c).totalDegree ≤ d)
    {P : JetRing K κ n} (degree : P ∈ weightLE K (normalizedWeight p 1) (e * δ : ℕ))
    {x : ι → WittVector p K} {l : ι} (order : ∀ a ≤ eliminationDegree n (d * e),
      P ∈ vanishingOrderGE (fun c ↦ (Ξ c).eval (Function.update x l a)) (normalizedWeight p 1) δ) :
    eval K _ (fun c ↦ (Ξ c).eval x) P = 0 := by
```

### `src/New/WittVanishing/Main.lean`

L166–169

```lean
theorem Atlas.exists_vanishingChain (range : InVanishingRange R a s n Y Λ H)
    (width_le : 𝒜.width ≤ a) (size : 𝒜.SizeLE Y (R.logHouseBall Λ))
    (large_multipliers : 𝒜.HasLargeMultipliers R H (H / Y ^ 2) x)
    (N : ℕ) : ∃ 𝒯 : 𝒜.VanishingChain n s (Y ^ 2), N < 𝒯.p := by
```

L228–235

```lean
theorem Atlas.affineAbsLogHeight_lt [Fintype κ] {N : ℕ}
    (range : InVanishingRange R a (s + 1) n Y Λ H)
    (size : 𝒜.SizeLE Y (R.logHouseBall Λ)) (room : 𝒜.width + 2 * Fintype.card κ + 3 ≤ a)
    (large : 𝒜.HasLargeMultipliers R H (H / Y ^ 2) x) {μ : κ → MvPolynomial (ι ⊕ δ) (𝓞 F)}
    (μ_mem : ∀ c, μ c ∈ Size.smallPolysOver Y (R.logHouseBall Λ) _)
    (integral : ∀ 𝒯 : 𝒜.VanishingChain n (s + 1) (Y ^ 2), N < 𝒯.p →
      ∀ V ∈ 𝒯.T s, ∀ c, V.v ((𝒯.value (μ c)).coeff 0) ≤ 1) :
    affineAbsLogHeight (fun c ↦ aeval x (μ c)) < H / Y ^ 2 := by
```

### `src/New/Vojta/AuxiliaryPolynomial/Gibbs.lean`

L69

```lean
def gibbsProb (a : σ → ℕ) : ℝ≥0∞ := ∏ v with ω v ≠ 0, geometricProb (ω v * β) (a v)
```

L95

```lean
def higherWeight (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, p ^ (j + 1 : ℕ) * α j
```

L102–103

```lean
def gibbsMean (f : ℕ → ℝ≥0∞) : ℝ≥0∞ := ∑' α : Fin m → ℕ,
  gibbsProb (fun j : Fin m ↦ (j + 1) * p ^ (j + 1 : ℕ)) β α * f (higherWeight p α)
```

L109

```lean
def meanDeficit (c : ℕ) : ℝ≥0∞ := gibbsMean p m β fun n ↦ (c - n : ℕ)
```

L115

```lean
def tailBound (c : ℝ) : ℝ≥0∞ := ofReal (m * exp (-β * c))
```

### `src/New/Vojta/AuxiliaryPolynomial/SiegelLemma.lean`

L50

```lean
def expectedCard (B : Set (σ →₀ ℕ)) : ℝ≥0∞ := ∑' a : B, gibbsProb ω β a.1
```

L59–62

```lean
def CostLE (Q : MvPolynomial σ K → Prop) (c : ℝ≥0∞) : Prop :=
  ∃ (κ : Type) (L : κ → Module.End K (MvPolynomial σ K)) (a : κ → σ →₀ ℕ),
    (∀ k s, Set.MapsTo (L k) (weightLE K ω s) (weightLE K ω s)) ∧ ∑' k, gibbsProb ω β (a k) ≤ c ∧
    ∀ P, (∀ k, a k ∉ (L k P).support) → Q P
```

L147–148

```lean
theorem CostLE.exists_ne_zero_of_lt_expectedCard (h : CostLE ω β Q c) (hβ : 0 < β)
    {S : Set (σ →₀ ℕ)} (lt : c < expectedCard ω β S) : ∃ P ∈ restrictSupport K S, P ≠ 0 ∧ Q P := by
```

### `src/New/Vojta/AuxiliaryPolynomial/Level.lean`

L41–42

```lean
def IsIsobaricWithPole : Prop :=
  ∀ j < n, x.coeff j ∈ 𝒜 (p ^ j • (c + j • t))
```

L108

```lean
def levelWeight (p : ℕ) (n : ℕ) : WittIndex ι n → ℕ := fun v => v.2 * p ^ (v.2 : ℕ)
```

L134–137

```lean
theorem pullback_mem_weightLE_levelWeight {n : ℕ}
    (Ξ : κ → MvPolynomial ι (WittVector p K)) {F : JetRing K κ n} {s : ℕ}
    (hF : F ∈ weightLE K (levelWeight p n) s) :
    pullback n Ξ F ∈ weightLE K (levelWeight p n) s := by
```

### `src/New/Vojta/AuxiliaryPolynomial/Poles.lean`

L43–44

```lean
def scalePullback : JetRing K ι (m + 1) →ₐ[K] JetRing K (Option ι) (m + 1) :=
  pullback (p := p) _ fun l ↦ X none ^ n l * X (some l)
```

L52–56

```lean
def IsClearedPullback (R : JetRing K (Option ι) (m + 1)) : Prop :=
  ∀ ⦃S : Type⦄ [CommRing S] [Algebra K S] [CharP S p] (u : (WittVector p S)ˣ)
    (w : ι → WittVector p S),
    ghostComponent m (u ^ a).val * eval K _ (fun l ↦ (u ^ e l).val * w l) F =
      eval K _ (Option.elim · u.val w) R
```

L65

```lean
def HasPoleOrderLE : Prop := ∃ R, IsClearedPullback p a e F R
```

L81

```lean
def poleOrder (D θ M : ℕ) (e : ι → ℤ) : ℤ := D - ∑ j, min (θ * e j) (M * e j)
```

L196

```lean
def sliceExponent (l : ι) : ι →₀ ℕ := .single i (n l) + .erase i (.single l 1)
```

L201–202

```lean
def slicePullback : JetRing K ι (m + 1) →ₐ[K] JetRing K ι (m + 1) :=
  pullback (p := p) _ fun l ↦ monomial (sliceExponent n i l) 1
```

L332–336

```lean
theorem hasPoleOrderLE_of_slicePullback (hm : m ≠ 0) (he : ∀ l, (e l).natAbs < p) (ne : e i ≠ 0)
    (hn : ∀ l, (n l : ℤ) = p ^ m + e l)
    (low : ∀ α ∈ (slicePullback p n i F).support,
      multidegree p α i ≤ α ⟨i, 0⟩ + (a * p ^ m + d.weight e)) :
    HasPoleOrderLE p a e F := by
```

L395–399

```lean
theorem costLE_hasPoleOrderLE [CharP K p] (hm : m ≠ 0) (he : ∀ l, (e l).natAbs < p) (ne : e ≠ 0)
    {β : ℝ} (hβ : 0 < β) :
    CostLE (levelWeight p _) β (fun F : JetRing K ι (m + 1) ↦
      F.IsWeightedHomogeneous (coordWeight p _ (Finsupp.single · 1)) d → HasPoleOrderLE p a e F)
      (tailBound m β (a * p ^ m + d.weight e : ℤ)) := by
```

### `src/New/Vojta/AuxiliaryPolynomial/Main.lean`

L59–64

```lean
structure IsAuxiliary (a : (ι → ℤ) → ℤ) (F : JetRing K ι (m + 1)) : Prop where
  /-- Each monomial has weight at most `M p ^ m` in each Witt vector. -/
  degree_le : ∀ α ∈ F.support, ∀ j, multidegree p α j ≤ M * p ^ m
  /-- For `|e j| < p` the product `(u₀ ^ p ^ m) ^ a e * F(u ^ e w)`, with `u₀` the
  coordinate `0` of the vector `u`, is a jet polynomial in `u` and `w` (`IsClearedPullback`). -/
  pole : ∀ e, (∀ j, (e j).natAbs < p) → HasPoleOrderLE p (a e) e F
```

L183–184

```lean
def poleFactor (a : ℝ≥0∞) (e : ℤ) : ℝ≥0∞ :=
  if e = 0 then a else ofReal ((3 / 4) ^ e.natAbs / e.natAbs / β)
```

L361–366

```lean
theorem costLE_isAuxiliary :
    CostLE (levelWeight p _) β (fun F : JetRing K ι (m + 1) ↦
      (∀ α ∈ F.support, ∀ j, multidegree p α j + i < M * p ^ m) →
        IsAuxiliary p M (poleOrder D θ M) F)
      (N * ((E (θ * p ^ m + i + 1) + 4 * B * tailBound m β (D * p ^ m : ℕ)) *
        (4 * B + M * p ^ m) ^ (N - 1))) := by
```

L422–428

```lean
theorem exists_isAuxiliary (margin : B ≤ 2 * (i * p ^ m))
    {ψ : σ → ι → MvPolynomial ι (WittVector p K)} {D M : σ → ℕ} {c : ℕ}
    (degree_lt : ∀ s j, c * ∑ k, (ψ s k).degreeOf j + i < M s)
    (few : ∑' s, N * ((E ((θ + i) * p ^ m + 1) + 4 * B * tailBound m β (D s * p ^ m : ℕ)) *
      (4 * B + M s * p ^ m) ^ (N - 1)) < E (c * p ^ m) ^ N) :
    ∃ Q : JetRing K ι (m + 1), Q ≠ 0 ∧
      ∀ s, IsAuxiliary p (M s) (poleOrder (D s) θ (M s)) (pullback (m + 1) (ψ s) Q) := by
```

### `src/New/Vojta/Abc/AuxiliaryPolynomial.lean`

L53–56

```lean
theorem mul_meanDeficit_add_lt (A_eq : p ^ m = A) (B_eq : B = 512 * A) {g : ℕ}
    (hg : g = (l + 3) * B) :
    2 * (meanDeficit p m (log 2 / B) (g + 256 * A + 1) + 4 * B * tailBound m (log 2 / B) g) <
      meanDeficit p m (log 2 / B) (g + 2640 * A) := by
```

L92–94

```lean
theorem exists_isAuxiliary_two_pow [CharP K p] (hD : D = 512 * (l + 3)) (hM : M = D + 2900) :
    ∃ P : JetRing K Unit (m + 1), P ≠ 0 ∧ ∀ c : Fin 2,
      IsAuxiliary p M (poleOrder D D M) (translate _ (fun _ ↦ (c.val : WittVector p K)) P) := by
```

### `src/New/Vojta/Abc/Chart.lean`

L54–66

```lean
structure Chart (r e : ℕ) where
  /-- The centre, the number `0` or `1`. -/
  c : Fin 2
  /-- The exponent of the scale `U`, with `|k| ≤ r`. -/
  k : Set.Icc (-r : ℤ) r
  /-- One less than the degree of the forms in `U` and `b`, so that `U ^ i` is a denominator for
  `dU` and `dw`; `0` serves for `ℚ`. -/
  i : Fin e
  /-- Whether the scale `U` is `u`, not `1`. -/
  scaled : Bool
  /-- The factor `0` or `1` in `a = shifted * y`, so that `w` is expanded about `0` or about `y`;
  `0` serves for `ℚ`. -/
  shifted : Fin 2
```

L79

```lean
def scale (u : Aˣ) : Aˣ := bif f.scaled then u else 1
```

L82

```lean
def coordinate (u : Aˣ) : A := (x - (f.c : ℕ)) * (f.scale u ^ (-f.k.val)).val
```

L87–88

```lean
def localInteger (a U w : A) : Fin 4 → A :=
  ![a, U ^ (f.i.val + 1), U ^ f.i.val * (w - a), (w - a) ^ (f.i.val + 1)]
```

L98–99

```lean
def poleExponent (D j : ℕ) : ℤ :=
  WittJet.poleOrder (D * (f.i + min f.k.val.natAbs 1)) D (D + j) fun _ : Unit ↦ f.k
```

### `src/New/Vojta/Abc/SlopeOne.lean`

L49–56

```lean
abbrev formBounds (l : ℕ) : FormBounds where
  m := 2 ^ l
  D := 512 * (l + 3)
  j := 2900
  r := 512 * (l + 3)
  e := 1
  e_pos := one_pos
  e_le := by omega
```

### `src/New/Vojta/Abc/WittVanishingOnLine.lean`

L60–69

```lean
structure FormBounds where
  /-- The index of the last Witt coordinate. -/
  m : ℕ
  /-- The exponents of the form `dx ^ D x ^ j`. -/
  (D j : ℕ)
  /-- The changes of coordinate `x = c + U ^ k w` (`Chart`) have `|k| ≤ r`, and `U ^ e` lies in the
  modulus of the ring in which their coordinates take values. -/
  (r e : ℕ)
  e_pos : 0 < e
  e_le : e ≤ r
```

L78

```lean
def bound : ℕ := 64 * (B.r + B.m * B.e + (B.D + B.j))
```

L88–101

```lean
structure ImitatesDifferential {p : ℕ} [Fact p.Prime] (P : JetRing 𝔽̄_[p] Unit (B.m + 1)) :
    Prop where
  ne_zero : P ≠ 0
  degree : P ∈ totalWeightLE p 𝔽̄_[p] _ ((B.D + B.j) * p ^ B.m)
  /-- The bound for `P(x)` in the chart `f`, at a valuation `v` of an `𝔽̄_p`-algebra `S`; sizes
  are those of `WittSizeLE`. The first factor, a ghost component, is `U₀ ^ (ν p ^ m)`, the second
  is `P(c + U ^ k w)`, and the logarithm of the value of the product is at most `X ^ 2 s p ^ m`. -/
  value_mem (f : Chart B.r B.e) ⦃S : Type⦄ [CommRing S] [Algebra 𝔽̄_[p] S] [CharP S p]
    (v : Valuation S NNReal) (U : (WittVector p S)ˣ) (a w : WittVector p S)
    {s : ℝ} (hs : 0 ≤ s)
    (size : ∀ l, v.WittSizeLE 𝔽̄_[p] (B.m + 1) s (f.localInteger a U.val w l)) :
    ghostComponent B.m (U ^ f.poleExponent B.D B.j).val *
        WittJet.eval 𝔽̄_[p] _ (fun _ ↦ Nat.cast f.c + (U ^ f.k.val).val * w) P ∈
      v.ball 𝔽̄_[p] (B.bound ^ 2 * s * p ^ B.m)
```

L113–120

```lean
abbrev chartFamily : ChartFamily A (Fin 3 ⊕ Unit) where
  ChartIndex := Chart B.r B.e
  CoordIndex := Fin 4
  coord f := f.localInteger (Nat.cast f.shifted * .X (.inl 1)) (unitVarPow A 2 () f.scaled 1)
    ((.X (.inl 0) - Nat.cast f.c) * unitVarPow A 2 () f.scaled (-f.k))
  coordWeight := 0
  multiplier f := unitVarPow A 2 () f.scaled (B.bound ^ 2 * f.poleExponent B.D B.j + B.bound)
  γ := 0
```

L124–127

```lean
abbrev atlas : Atlas A (Fin 3) Unit where
  J := Unit
  den _ := .X 2
  chartFamily _ := B.chartFamily A
```

L166

```lean
abbrev sizeBound : ℕ := B.bound ^ (2 * B.m + 7)
```

L172

```lean
abbrev widthBound : ℕ := 160 * (B.r * B.e)
```

L213–214

```lean
theorem eliminationDegree_lt :
    eliminationDegree (Fintype.card Unit * (B.m + 1)) (B.bound ^ 3) < B.sizeBound ^ 2 := by
```

L288–290

```lean
def threshold : ℝ :=
  B.sizeBound ^ (2 ^ 35 * ((2 + 3) ^ 2 * B.widthBound * (B.m + 1))) *
    (1 + log (finrank ℚ F)) ^ (2 ^ 21 * (B.m + 1))
```

L511–522

```lean
  let k := B.sizeBound ^ 2
  let x := 𝒯.x (.inl 0)
  let N := B.bound ^ 3
  let κ := eliminationDegree (Fintype.card Unit * (B.m + 1)) N
  have N_pos : 0 < N := B.pow_mono (i := 0)
  have κ_lt : κ < k := B.eliminationDegree_lt
  have N_lt : N < k := (le_eliminationDegree (by simp) N).trans_lt κ_lt
  have r_lt : B.r < 𝒯.p := by grind [B.mul_le_bound, Nat.le_self_pow three_ne_zero B.bound]
  obtain ⟨P, hP⟩ := forms 𝒯.p r_lt
  let Q := P ^ B.bound ^ 2
  let θ := 𝒯.p ^ B.m
  -- The degree of `Q` is at most `X ^ 2 (D + j) ≤ N`, and so is that of its Taylor coefficients.
```

L637–644

```lean
theorem mul_absLogHeight₁_lt_mul_logRadical_add (j_lt : B.j < B.D)
    (supplied : SmallInterpolantsAbove (B.m + 1) 1 R.toSubring)
    {x : F} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) (large : B.threshold F ≤ absLogHeight₁ x)
    (discr_le : (log (rootDiscr F) + placeAverage R.modulusSize) / B.e ≤
      3 * (absLogHeight₁ x / B.r)) :
    (B.D - B.j) * absLogHeight₁ x < B.D *
      (logRadical x + placeAverage (differentialOrder R.modulusSize) +
        96 * (absLogHeight₁ x / B.r)) := by
```

### `WittBounds.lean`

L1–69

```lean
import Init

/- Integer interface to the two restrictions in the report. The divisibility
   input and the pole bound are hypotheses here. -/
namespace WittBounds

def Strip (V : Nat → Nat → Nat → Prop) : Prop :=
  ∀ g t d, V g t d → 2*t < 3*g →
    3 ≤ g ∧ 4 ≤ t ∧ 8 ≤ d ∧ V (g-3) (t-4) (d-8)

theorem lower (V : Nat → Nat → Nat → Prop) (s : Strip V)
    (pole : ∀ g t d, V g t d → 2*g ≤ d)
    (g t d : Nat) (ok : V g t d) : 4*g ≤ 3*t ∧ 8*g ≤ 4*t + d := by
  by_cases h : 2*t < 3*g
  · obtain ⟨_,_,_,v⟩ := s g t d ok h
    have := lower V s pole (g-3) (t-4) (d-8) v
    omega
  · have := pole g t d ok
    omega
termination_by g

theorem poleWall (V : Nat → Nat → Nat → Prop) (s : Strip V)
    (pole : ∀ g t d, V g t d → 2*g ≤ d)
    (g t d : Nat) (ok : V g t d) (support : d ≤ t+g) :
    (7*g + 4)/5 ≤ t := by
  have := lower V s pole g t d ok
  omega

/-- Exponents of G,H,X with the desired bounds. -/
theorem realize (g : Nat) :
    ∃ a b c : Nat, 3*a + 2*b + c = g ∧
      4*a + 3*b + 2*c = (7*g + 4)/5 ∧
      8*a + 4*b + 2*c ≤ (7*g + 4)/5 + g := by
  let q := g / 5
  have : g%5=0 ∨ g%5=1 ∨ g%5=2 ∨ g%5=3 ∨ g%5=4 := by omega
  rcases this with h|h|h|h|h
  · exact ⟨q,q,0,by unfold q; omega⟩
  · exact ⟨q,q,1,by unfold q; omega⟩
  · exact ⟨q,q+1,0,by unfold q; omega⟩
  · exact ⟨q,q+1,1,by unfold q; omega⟩
  · exact ⟨q,q+2,0,by unfold q; omega⟩

theorem realizeFinite (g : Nat) :
    ∃ a b c : Nat, 3*a + 2*b + c = g ∧ 4*a + 3*b + 2*c = (4*g+2)/3 := by
  have : g%3=0 ∨ g%3=1 ∨ g%3=2 := by omega
  rcases this with h|h|h
  · exact ⟨g/3,0,0,by omega⟩
  · exact ⟨g/3,0,1,by omega⟩
  · exact ⟨g/3,1,0,by omega⟩

/-- Complete cap region, with integer witnesses. -/
theorem region (g t d : Nat) :
    (4*g ≤ 3*t ∧ 2*g ≤ d ∧ 8*g ≤ 4*t + d) ↔
      ∃ a b c : Nat, 3*a + 2*b + c = g ∧
        4*a + 3*b + 2*c ≤ t ∧ 8*a + 4*b + 2*c ≤ d := by
  constructor
  · intro h
    by_cases k : 2*t < 3*g
    · exact ⟨3*g-2*t,3*t-4*g,0,by omega⟩
    · exact ⟨0,g/2,g%2,by omega⟩
  · rintro ⟨a,b,c,h⟩
    omega

end WittBounds
#print axioms WittBounds.region
#print axioms WittBounds.lower
#print axioms WittBounds.poleWall
#print axioms WittBounds.realize
#print axioms WittBounds.realizeFinite
```

### `Sub74ProjectiveAbc.lean`

L1659–1673

```lean
theorem projective_abc_of_params {n l r K Y E : ℕ}
    (hl : 6 ≤ l) (hr2 : 2 ≤ r) (hK : 0 < K)
    (hslope : (n + 2) * 11799 < 3200 * l + 6900 ∧
      8 * (3200 * l + 6900) * (n + 2) ≤ r * ((3200 * l + 6900) - (n + 2) * 11799))
    (hK_ge : (20 * (r + 2 ^ l) + 1) * r ≤ K * (3200 * l + 6900))
    (hY_depth : 256 * (2 ^ l + 1) ≤ Y)
    (hY_width : 15 * r + 18 ≤ Y)
    (hY_mult : K * ((3200 * l + 6900) * r) + (r + 2 ^ l) ≤ Y)
    (hY_clear : K * ((3200 * l + 6900) * r + (r + 1) * (2 * (3200 * l + 6900) + 11799)) +
      (r + 2 ^ l) ≤ Y ^ 2)
    (hY_elim : 2 * eliminationDegree (Fintype.card (Fin 2) * (2 ^ l + 1))
      (K * (2 * (3200 * l + 6900) + 11799)) + 2 ≤ Y ^ 2)
    (hE_bound : (Y : ℝ) ^ (2 ^ 35 * (25 * (15 * r + 18) * (2 ^ l + 1))) ≤ 2 ^ 2 ^ E)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b) (add_eq : a + b = c) :
    Real.log c ≤ (1 + 1 / ((n : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ E := by
```

L2252–2259

```lean
theorem threshold_quadratic_m_wall {F : Type} [Field F] [NumberField F] {n a s k e r_v N : ℕ}
    (S : DigitHeight.HeightScales F n)
    (le_e : k ^ (160 * ((s + 3) ^ 2 * a * n)) ≤ e)
    (le_W : k ^ 3 * e ≤ S.W)
    (hk_elim : eliminationDegree (r_v * n) N ≤ k) :
    (2 ^ 21 * n : ℝ) * Real.log (1000 * n : ℕ) ≤ Real.log S.J ∧
    ((2 ^ 16 * (3 + 160 * ((s + 3) ^ 2 * a * n)) * (r_v * n + 2) : ℕ) : ℝ) *
        Real.log ((r_v * n * N + 2 : ℕ) : ℝ) ≤ Real.log S.J := by
```

