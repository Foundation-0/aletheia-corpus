# Why two passes change the contraction test

This T1–T4 false-bedrock sieve follows four questions through a prototype, a change of representation, a falsification test and an exact stopping criterion. The proofs and erratum are in [Two-pass contraction, Wick–Bernoulli thresholds and dwell windows](TWOPASS_ANALYTIC_THEOREMS.md). The [verifier](verify_twopass_analytic_theorems.py) checks the finite witnesses and polynomial certificates.

## 1. Why do three corners control a nonlinear product in dimension two?

**T1 · Prototype.** For $U=I+E_{12}$ and $D=\operatorname{diag}(1,1/2)$,
$M=U^{-1}DUD$ has diagonal $(1,1/4)$ and upper entry $1/4$. Its spectral radius is one, yet $\det(I-M^\top M)=-1/16$. Isotropic damping gives $M=r^2 I$ for the same $U$.

**T2 · Representation change.** Write $h=ad/\det U$, let $c_1,c_2$ be the two squared corner norms at $(1,0),(0,1)$ and put $K=\max(1,c_1,c_2)$. The trace of $M^\top M$ splits into $2r^2t^2$ and $(r-t)^2(c_1r^2+2hrt+c_2t^2)$. This isolates the only mixed coefficient. Both corners bound $h^2$.

**T3 · False-bedrock test.** Convexity of the single pass in $D$ does not transfer by multiplication to $RD$. Nor can a spectral test certify the norm, as T1 shows. The useful sign is
$$
\det(KI-M^\top M)\ge (K-r^2t^2)^2-K^2(r^2-t^2)^2\ge0.
$$
A determinant sign alone would still permit two squared singular values above $K$. Their product $r^4t^4\le K^2$ excludes that possibility.

**T4 · Stopping criterion.** The squared norm supremum is $K$ and the spectral supremum is $\max(1,|h|)$. The proof covers all real invertible planar transports including zero corner columns. The finite grid is a regression test.

## 2. Why could an incorrect prefactor survive exact arithmetic?

**T1 · Prototype.** At $r=3/5$, $t=5/13$, the single-pass determinant vanishes at $s=24/7$. Doubling that shear gives $-6912/4225$.

**T2 · Representation change.** Substitute $r=e^{-a\nu}$, $t=e^{-b\nu}$. Both loss factors supply a two. Squaring $r-t$ supplies a four that cancels them. Replacing $\sinh u$ by $uS(u)$ introduces the factor $4ab/(b-a)^2$ for one pass. Two passes double both numerator arguments and leave $e^{(b-a)\nu}$.

**T3 · False-bedrock test.** A normalized Taylor series with constant term one cannot distinguish two absolute scales. In the inspected verifier, lines 865–879 compare normalized ratios. The separate boundary witness at lines 975–980 never invokes the printed scale. Cross-multiplying the full series against $(1-r^2)(1-t^2)$ exposes the defect already at degree two. Reversing the rates independently checks the sign of the odd terms.

**T4 · Stopping criterion.** Correct the single-pass kernel coefficient from $16$ to $4$ in PR #67 and the raw hyperbolic coefficient from $4$ to $1$. Retain the normalized quadratic and quartic coefficients. The two-pass formula requires its own arguments and exponential. `NO_FORCED_LINK` between this algebraic kernel identity and a physical equivalence of models.

## 3. Why can a longer dwell lose safety and then recover it?

**T1 · Prototype.** With $(a,b,v,s)=(9,1,99/100,4/3)$ the margin signs at $k=3,4,17,18$ are $+,-,-,+$. The reversed rates are safe throughout. Sampling only every twentieth dwell skips the gain interval.

**T2 · Representation change.** Put $z=v^{(a-b)k}$, $p=4b/(a-b)$ and $q=s^2$. The ordered second pass contributes the factor $t^{2k}$ to the squared off-diagonal entry. Dividing by the losses gives the gain condition
$$
qH(z)>1,\qquad H(z)=\frac{z^p(1-z)^2}{(1-z^p)(1-z^{p+4})}.
$$
Near $z=1$ the relative linear correction is $+(1-z)$. The long-time score tends to zero.

**T3 · False-bedrock test.** A finite scan cannot exclude a later band. At any stationary point of $H$, use its reciprocal as $q$. The resulting determinant has a double root at the stationary point and at least a double root at one. Four coefficient sign changes allow no further roots. Also the score and the norm peak at different times in T1. Their respective brackets are $(9,10)$ and $(11,12)$ in dwell units.

**T4 · Stopping criterion.** A continuous interior band occurs exactly for $1/\max H<q<p(p+4)$. Integer gain occurs only inside the open interval between the two contacts. Test the last sample before entry and the first after exit for strict contraction. For the actual norm maximum use the sextic and the negative-margin condition of Theorem 3.

## 4. Why does the third coordinate change the answer?

**T1 · Prototype.** For the standard exponential shear with $s=7/3$, damping rates $(11,4,1)$ and base $32/33$, gain occurs at $k=2$ and again at $8$ through $13$. The three spectral eigenvalues are below one throughout.

**T2 · Representation change.** Eliminating one coordinate in the Gram form produces two adjacent margins and a coupling $J=KC+y^2AB$, where $K=1-y^4$ and $A,B,C$ are the $(1,2),(2,3),(1,3)$ entries. The direct and indirect terms can cancel. For arithmetic rates the symmetric tensor square reduces the entire standard cascade to one planar problem.

**T3 · False-bedrock tests.**

- Two active links alone do not force strict lowering. The damping $(1/4,1/2,47/64)$ gives $J=0$ for the standard shear.
- Equal gaps matter. The unequal-gap determinant in T1 has four sign variations after the interval substitution and four disjoint brackets. This certifies exactly two open bands.
- The full vertex formula depends on the transport. For triangular entries $(1,1/2,0)$ in positions $(12,23,13)$, a positive damping gives gain above the largest vertex value on the vector $(0,8,1)$.
- The alternate of $RD$ under $U\mapsto U^{-\top}$ is $R^\top D$. The resulting pair is similar to the Gram matrix of $D^{1/2}RD^{1/2}$. Treating it as the Gram matrix of $RD$ would retain an erroneous dependence on the order in the planar spectral test.

**T4 · Stopping criterion.** For the full box, triangular uniform norm safety forces a diagonal transport. For a fixed dwell family, compare against the stricter adjacent pair using the same shear coefficient. The sharp ratio is $7/9$ for continuous rates $(64,81,98)$ and $2/3$ for the strictly descending integer-dwell example in Section 4.3. These examples answer different sampling questions. `NO_FORCED_LINK` from a finite set of shear couplings or dwell bands to a nonlinear continuum cascade.

