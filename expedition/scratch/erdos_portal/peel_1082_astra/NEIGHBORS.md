# SOP-22 · A transfer to Erdős #98

The closest match is [#98](https://www.erdosproblems.com/98). In addition to excluding collinear triples, it excludes four points on a circle. Thus every distance class about a point contains at most three targets. This sets the positive excess \(E\) in [the earlier proof](../full_solve_1082_astra/hull/BOUND.md) to zero. Its weighted argument immediately yields \(k>13n/36-1/3\). Improving the estimate for **three** signed projections gives the following stronger result.

**Proposition.** For \(n\ge4\) distinct planar points with no collinear triple and no distance class about a point containing four or more targets, the number \(k\) of global positive distances satisfies
\[
                    \boxed{k>\frac{29n}{80}-\frac13.}
\]
In particular this holds under the assumptions of #98. Circles with centers outside the set play no role in the proof.

This improves on the explicit coefficient in [McKenna, 28 October 2026](https://aixiv.online/abs/2610.02806), whose stated bound is \(k>43n/120\) for \(n\ge10^4\). The difference of the right sides is \((n-80)/240\). The [#98 discussion](https://www.erdosproblems.com/forum/thread/98) and [aiXiv index](https://aixiv.online/problems/erdos-98) were also checked on 18 December. This comparison does not establish priority. The superlinear growth asked for in #98 remains beyond the argument.

## 1. The immediate transfer

Normalize the diameter to one and the centroid to zero. Use \(G=P\) and write \(\mathbb E\) for uniform averaging, with independent indices when there are two. Define
\[
 z_p=|p|^2,\quad A=\mathbb E_p z_p,\quad
 q=\frac{3k-n+1}{n},\quad
 \lambda=\frac3n\sum_{i=1}^k\ell_i^2-A-q
\]
for the palette \(\ell_1,\ldots,\ell_k\). If \(m_{pi}\) is the count in row \(p\) and column \(i\), then \(m_{pi}\le3\) and \(\sum_i(3-m_{pi})=nq\). In particular \(q\ge0\). The centroid identity \(\mathbb E_x|p-x|^2=z_p+A\) gives
\[
 0\le s_p=z_p-\lambda=\frac1n\sum_i(3-m_{pi})(1-\ell_i^2)\le q.
\]
Consequently \(h=\mathbb E s_p=A-\lambda\ge0\) and \(V=\operatorname{Var}(z_p)\le qh-h^2\). Some diameter endpoint has squared norm at least \(1/4\), so \(\lambda\ge1/4-q\). Below we may assume \(q\le7/80\), hence \(\lambda\ge13/80>0\).

Let \(D\) be the sum over unordered bases of two minus their number of equidistant apices. The bisector bound and \(\binom m2\ge2m-3\) for integral \(m\) give \(0\le D\le qn^2\). The sum \(W\) of squared base lengths over all isosceles triangles with marked apex therefore satisfies
\[
 W/n^2\ge 2A-q,
\]
since the sum of squared lengths over unordered bases is \(n^2 A\).

For each apex \(p\), take a unit vector orthogonal to \(p\), and let \(t_x\) denote the signed component of \(x\) along this vector. Within any class about \(p\),
\[
 |x-y|^2=(t_x-t_y)^2+\frac{(z_x-z_y)^2}{4z_p}.
\]
The second terms sum to at most \(n^2V/(2\lambda)\) by the bisector bound. For the first terms, each class contributes at most \(3\sum t_x^2\) by expansion. Write
\[
 M=\mathbb E_x xx^\top,\quad U=\mathbb E_p pp^\top/z_p,\quad R=M-\lambda U.
\]
Here \(R\) is positive semidefinite of trace \(h\), as its summands are \(s_p pp^\top/z_p\). Write primes for traceless parts and use the Frobenius norm. Then
\[
 \lambda\operatorname{tr}(UM)=\lambda A/2+\|M'-R'/2\|^2-\|R'\|^2/4
 \ge\lambda A/2-h^2/8
\]
because \(\|R'\|^2\le h^2/2\) by its two eigenvalues. Thus
\[
 \mathbb E_{p,x} t_x^2=A-\operatorname{tr}(UM)\le A/2+h^2/(8\lambda).
\]
We can include \(x=p\) because its projection is zero. Combining both estimates for \(W/n^2\) yields
\[
 q\ \ge\ \frac{\lambda}{2}+
 \left(\frac12-\frac{q}{2\lambda}\right)h+\frac{h^2}{8\lambda}. \tag{A}
\]
If \(q\le1/12\), then \(\lambda\ge1/6\ge2q\). This forces \(h=0\), hence all points have the same radius about zero. Each circle about such a point meets the common circle in at most two points, so \(k\ge(n-1)/2\), contradicting \(q\le1/12\). This proves the immediate claim \(k>13n/36-1/3\).

## 2. A stronger estimate for three targets

For one to three real numbers \(t_i\), let \(L=\max_i t_i^2-\min_i t_i^2\). Then
\[
 \sum_{i<j}(t_i-t_j)^2\le\frac{29}{10}\sum_i t_i^2+\frac29 L. \tag{B}
\]
For at most two numbers this follows with coefficient 2 and zero error. For three, sort the absolute values \(a\le b\le c\). The absolute signed sum is at least \(|a+b-c|\), as follows by considering the four sign choices up to global negation. By expansion it suffices to show
\[
 (a+b-c)^2+\tfrac29(c^2-a^2)-\tfrac1{10}(a^2+b^2+c^2)\ge0.
\]
Put \(u=(a+b)/2,\ v=(b-a)/2\). The left side becomes
\[
 \frac{161}{45}u^2-4uc+\frac{101}{90}c^2
 +\frac49uv-\frac{19}{45}v^2.
\]
The quadratic form in \(u,c\) has positive leading term and determinant \(61/4050\). The remaining two terms have nonnegative sum since \(0\le v\le u\).

To control \(L\), fix a nonempty class of radius \(\ell\) about \(p\). Introduce a single reference value
\[
 B_{p,\ell}=\lambda-\frac{(z_p+\lambda-\ell^2)^2}{4z_p}.
\]
Expanding \(t_x^2=z_x-(p\cdot x)^2/z_p\) and \(2p\cdot x=z_p+z_x-\ell^2\) gives
\[
 t_x^2-B_{p,\ell}=s_x\left(1-\frac{p\cdot x}{z_p}+\frac{s_x}{4z_p}\right).
\]
The bracket is at least \(-s_x/(4z_p)\), since \((p\cdot x)/z_p\le\sqrt{1+s_x/z_p}\le1+s_x/(2z_p)\). Therefore
\[
 |t_x^2-B_{p,\ell}|\le s_x\left(1-\frac{p\cdot x}{z_p}+\frac{3s_x}{4z_p}\right).
\]
For each class \(L\le\sum_x|t_x^2-B_{p,\ell}|\) by the two extreme values. Sum the upper bound over all pairs \(p,x\), including the nonnegative diagonal. We have \(\mathbb E s_x^2\le qh\). The mixed term is controlled using the centered coordinates,
\[
 \left|\mathbb E_p\frac{p}{z_p}\right|
 =\left|\mathbb E_p\frac{-s_p p}{\lambda z_p}\right|
 \le\frac h{\lambda^{3/2}},\qquad
 |\mathbb E_x s_x x|\le h\sqrt{\lambda+q}.
\]
Since \((\lambda+q)/\lambda\le20/13<25/16\), this proves
\[
 \frac1{n^2}\sum_{\text{nonempty classes}} L
 \le h+\frac{3qh}{4\lambda}+\frac{5h^2}{4\lambda}. \tag{C}
\]

Applying (B) and (C) in the estimate of \(W\), we obtain
\[
 2A-q\le\frac{29}{10}\left(\frac A2+\frac{h^2}{8\lambda}\right)
 +\frac{qh-h^2}{2\lambda}
 +\frac29\left(h+\frac{3qh}{4\lambda}+\frac{5h^2}{4\lambda}\right).
\]
Equivalently
\[
 0\ge \frac{11}{20}\lambda-q
 +\left(\frac{11}{20}-\frac29-\frac{2q}{3\lambda}\right)h
 +\left(\frac{11}{80}-\frac5{18}\right)\frac{h^2}{\lambda}.
\]
Set \(q_0=7/80,\ \lambda_0=13/80\). Under \(q\le q_0\) we have \(\lambda\ge\lambda_0\) and (A) implies
\[
 0\le h\le h_0=\frac{q_0-\lambda_0/2}{1/2-q_0/(2\lambda_0)}=\frac{13}{480}.
\]
Replacing \(q,\lambda\) on the right by \(q_0,\lambda_0\) can only decrease the expression. Both coefficients of \(h,h^2\) are then negative, so substituting \(h_0\) gives a lower bound. Its exact value is \(823/2073600>0\), a contradiction. Thus \(q>7/80\), as claimed. No optimality is asserted for the coefficient in (B) or the proposition.

**Lean scope.** [Neighbor.lean](Neighbor.lean) checks the signed three-target inequality after sorting, and the deduction of \(87n<240k+80\) from the two estimates for \(W\) and the bounds on the radial and projection terms, in a linearly ordered commutative ring. The arguments named q, l, h, w, m, c in the file are \(80\) times \(q,\lambda,h,W/n^2,\mathbb E_{p,x}t_x^2,\sum L/n^2\) respectively, and v is \(6400V\). All denominators have been cleared assuming \(q\le7/80\), which guarantees \(\lambda>0\). The geometry and the construction of those inputs are proved in prose.

## 3. Other neighboring questions

[Retrieval fingerprints](neighbors/retrievals.tsv) identify the catalogue pages checked on 18 December 2026. The status reports below describe those sources. The cited proof claims on other problems have not been independently verified here.

| Problem | Scope of the transfer |
|---|---|
| [#90](https://www.erdosproblems.com/90) | The catalogue reports a disproof of the proposed unit-distance upper bound. The unrestricted plane permits many points on a bisector. A global palette lower bound also gives no upper bound on the largest single multiplicity. |
| [#93](https://www.erdosproblems.com/93) | For convex polygons [Altman's theorem](UPSTREAM.md#2-the-convex-hull-inequality-with-proof) gives the sharp \(\lfloor n/2\rfloor\), attained by regular polygons. The weighted count gives no stronger conclusion. |
| [#96](https://www.erdosproblems.com/96) | The catalogue reports convex examples with \(\gg n\log\log n\) unit pairs. The all-column argument does not bound a fixed column tightly. Under the extra hypothesis \(E=0\), any one distance occurs at most \(3n/2\) times just by degrees. |
| [#1083](https://www.erdosproblems.com/1083) | In dimension \(d\ge3\) an unrestricted bisector is a hyperplane, and the orthogonal complement used in (B) has dimension \(d-1\). Neither the two-apex cap nor the signed scalar argument transfers. The catalogue links a [claimed sharp-order lower bound](https://github.com/openai/math/blob/main/preprints/The-higher-dimensional-Erdos-distinct-distances-conjecture-September-23-2026/paper.pdf). |
| [#217](https://www.erdosproblems.com/217) | The crescent multiplicities \(1,\ldots,n-1\) have \(k=n-1\), hence \(q=2-2/n\). The radial lower bound used here becomes vacuous. [Wang, 14 December 2026](https://hexagonmath.org/2612.02041v1) proposes eventual nonexistence by other methods. The present estimate does not exclude these multiplicities. |
