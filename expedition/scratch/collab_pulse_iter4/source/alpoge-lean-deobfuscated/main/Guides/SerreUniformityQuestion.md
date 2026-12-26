# Serre uniformity in four projects

The four copies of `Statements.SerreUniformityQuestion` are byte-identical. The conjunction at `Statements.SerreUniformityQuestion 105–109` is split across four projects. Each section below follows the original line numbers in the project in its heading. This is a walkthrough of the Alpöge–Anonymous–Claude source without a fresh Lean build or independent verification.

Let $F$ be a number field of degree $d$, put $D=|\operatorname{disc}F|$, and write
$$
T(u)=2^{2^u},\qquad L(D)=2+\lfloor\log_2 D\rfloor.
$$

Each row concerns a **prime** $p$ strictly greater than the indicated threshold and a non-CM elliptic curve $W/F$. Write SL for containment of $\mathrm{SL}_2(\mathbb F_p)$ and GL for the full $\mathrm{GL}_2(\mathbb F_p)$ image on $W[p]$.

| Component | Threshold | Conclusion |
|---|---|---|
| [WA · Project 06](../EntryPoints/project-06/SerreUniformityQuestionWA.lean#L40-L50) | $T(2^{20})d^4$ | SL always, GL if $p\nmid D$ |
| [WB · Project 04](../EntryPoints/project-04/SerreUniformityQuestionWB.lean#L21-L28) | $T(2^{360d^2+13})$ | All matrices of determinant one, and every invertible matrix if $p\nmid D$, in one basis |
| [WC · Project 08](../EntryPoints/project-08/SerreUniformityQuestionWC.lean#L21-L29) | $T(252500\cdot 2^d+8)L(D)^{120}$ | Requires $p\nmid D$, gives GL |
| [WD · Project 07](../EntryPoints/project-07/SerreUniformityQuestionWD.lean#L19-L28) | $T(161)$ | GL over $\mathbb Q$ |

For example, substituting $d=D=1$ into WC gives $2^{120}T(505008)$. WD obtains its much smaller threshold by using a rational abc estimate directly. In WA the factor $d^4$ is outside the tower. In WC the exponent $120$ applies only to $L(D)$.

### What the image conditions say

The public definitions at `Statements.SerreUniformityQuestion 19–35` use the points of the base change to $\overline F$. The non-CM test runs over **every** embedding into $\mathbb C$ and every period pair with invariants $g_2=c_4/12$, $g_3=c_6/216$ for the embedded curve. Any complex scalar preserving its period lattice must be an integer.

One chooses an injective additive map $e:\mathbb F_p^2\to W(\overline F)$ whose range contains all points killed by $p$. Its image is automatically killed by $p$. For every required matrix $g$ there must exist a Galois automorphism $\sigma$ with $\sigma(e(v))=e(gv)$ for **every** $v$. The automorphism may depend on $g$. The prime restriction $p\nmid D$ refers to the **field** discriminant. The curve condition is $\Delta(W)\ne0$, expressed by `W.IsElliptic` in WA and written out in the other three parts.

In the calculations below $h(x)=\operatorname{logHeight}_1(x)/d$, and $R_F(x)$ is the sum of $\log Nv$ over finite primes where $x$ or $x-1$ fails to be a unit, divided by $d$. The abc estimates are for $x\ne0,1$. Unless a base is indicated, logarithms are natural.

## WA · Project 06 · Why the degree appears to the fourth power

`Statements.SerreUniformityQuestion 101–103` asks for the first of two implications in `P.M68925 44–49`. The proof first assumes the abc inequality at `P.M68925 11–15`. Dividing through by $d$ gives

$$
h(x)\le\frac{12}{11}R_F(x)+A\left(\frac{\log D}{d}+(1+\log d)^E\right).
$$

It sets $C=(A+E+10^{80})^{10^{10}(E+4)}$. The stronger conclusion also treats $p>Cd^2$. There one gets either SL or a point of order $p$ whose cyclic subgroup is Galois-stable. The proof also excludes a representation with a trace-zero invertible matrix commuting or anticommuting with each Galois matrix (`P.M68925 37–47`).

Here is the source of the two powers of $d$.

* For $p\ge37$, either failure of SL or the presence of the indicated invertible matrix gives auxiliary data over a field $K$ of degree at most $60d$. These include a period parameter and a nonzero trace-zero matrix $\phi$ whose line is preserved under the Galois action in period coordinates. If $\det\phi=0$ the data imply the stable cyclic subgroup alternative and exclude the invertible matrix condition (`P.M61427 134–140` and `P.M61427 184–187`).
* The scale used in the inequalities is $k=p^{1/4}$ when $\det\phi=0$ and $k=p^{1/2}$ otherwise (`P.M61427 171–183`). In `P.M44732 107–130` the required lower bound is $(A+E+10^{80})^3d\le k$. The quartic threshold works in both cases. The quadratic threshold forces a contradiction in the invertible case.
* For the singular case the proof compares two $j$-heights related by a matrix of determinant $p$. It applies the contradiction using the larger height, so the sum of the two heights is at most twice the chosen height. The invertible case already has a one-height estimate (`P.M44732 130–149`).

Inside the contradiction, further field changes give $j=u^3$ and $j-1728=v^2$ (`P.M44732 65–73` and `P.M44732 82–101`). Applying abc to $j/1728$ yields, over the resulting field $L$ of degree $m$,

$$
h(j)\le \frac{12}{11}\left(\log p+\frac78 h(j)+\varpi\right)
+A\left(\frac{\log|\operatorname{disc}L|}{m}+(1+\log m)^E\right)+10^4.
$$

Here $\varpi$ is the normalized weighted prime sum at poles of $j$ away from $6p$ (`P.M61427 102–108`). The coefficient of $h(j)$ on the right is $21/22$. This leaves a positive margin for the remaining estimates. `P.M57827 144–163` proves the displayed inequality, and `P.M44732 13–18` lists the simultaneous bounds on $\varpi$, the discriminant and $k$ that lead to contradiction.

Finally `P.M46991 7–9` and `P.M99069 26–28` supply abc at $t=10$, so $A=T(a)$ and $E=2^e$ with $a=2^{16}\cdot12=786432$ and $e=2^{13}\cdot12=98304$. By `P.M26075 8–10` and `P.M87355 14–38` the coefficient $C$ is at most $T(b)$ whenever $9\le e\le a$ and $a+e+36\le b$. Taking $b=2^{20}$ works. `P.M34273 24–27` and `P.M38520 7–11` assemble the strengthened result. `Statements.SerreUniformityQuestionProvedWA 16–22` keeps the quartic implication.

### Tracing the WA contradiction, step by step

Two proved theorems in `P.M44732` do the heavy lifting, and both are conditional on
named propositions about heights and torsion that are hypotheses, not conclusions, of
these theorems. Keeping that distinction straight is most of the trace.

**1. Adjoining a cube root of $j$ and a square root of $j-1728$.**
`false_of_height_bound` (`P.M44732 65–68`, [lines 70–73](../Edition/P/AdditionalResults/E/ExplicitLargeImageContradiction.lean#L70-L73))
assumes `FinitePlaceFacts2`, `Ext`, `TorsionIntegralDistinct`, `GaloisConjugateTorsion`,
`QuadraticLogRootDiscriminantBound` and `CMHeightBound`, together with the abc hypothesis
`ArithBounds A E`, $37\le p$,
$(A+E+10^{80})^{10^{10}(E+4)}\le p$, $(A+E+10^{80})^3d\le k$ for the weight $k$ below,
$[K:\mathbb Q]\le60d$, a traceless witness $S$, `IsogenyDegreeCompatible p τ`, `ι j = modularJ τ`,
and $p\varpi\le[K:\mathbb Q](h(j)+h(j))$.
It first passes to a cube-root extension of $j$ and then to a square-root extension of
$f_1j-1728$ ([`P.M44732 70–72`](../Edition/P/AdditionalResults/E/ExplicitLargeImageContradiction.lean#L75-L77)),
and then to a subfield $L$ of the second extension fixing the normalizer condition and
$c_4,c_6$. In $L$ it obtains $i$ above $j(\tau)$ and elements $u,v$ above $c_4,c_6$, and
injectivity of the embedding gives [the two identities](../Edition/P/AdditionalResults/E/ExplicitLargeImageContradiction.lean#L88-L93) (`P.M44732 83–88`)

$$
i=u^3,\qquad i-1728=v^2.
$$

Nonvanishing of $u$ and $v$, hence $i\ne0$ and $i\ne1728$, is recovered from
$c_4\ne0$ and $c_6\ne0$ for the non-CM period pair when the bound is applied.

**2. The height bound with coefficient $21/22$.**
`j_height_bound_of_cube_and_square` (`P.M57827 144–146`,
[lines 150–152](../Edition/P/AdditionalResults/H/HeightBoundsAndRadicalExtensions.lean#L150-L152))
proves, from `FinitePlaceFacts2` and `ArithBounds A E` and the two equations above,
$$
h(j)\le\frac{12}{11}\Bigl(\log p+\frac78 h(j)+\varpi\Bigr)
+A\Bigl(\frac{\log|\operatorname{disc}L|}{m}+(1+\log m)^E\Bigr)+10^4,
$$
with $m=[L:\mathbb Q]$, $\varpi$ the bad-reduction height `badReductionHeight p j` and
$\log|\operatorname{disc}L|/m$ the root discriminant, both defined in `P.M61427 104–108`
([lines 110–114](../Edition/P/AdditionalResults/L/LargeGaloisImageFramework.lean#L110-L114)).
The proof applies abc to $j/1728\ne0,1$ and divides by the degree, applies the
log-radical estimate at $M=24$, and uses the cube/square shape to show the auxiliary
set `smallZeroPlaces (6 * p) j` is empty; then `log (6 * p)` is split and the proof
closes by `linarith` (`P.M57827 148–163`,
[lines 154–169](../Edition/P/AdditionalResults/H/HeightBoundsAndRadicalExtensions.lean#L154-L169)).
Since $\frac{12}{11}\cdot\frac78=\frac{21}{22}$, moving the $h(j)$ term to the left
leaves the margin $1-\frac{21}{22}=\frac1{22}$ that the rest of the argument spends.

**3. The simultaneous bounds that cannot all hold.**
`large_parameter_bounds_contradiction` (`P.M44732 13–18`,
[lines 18–23](../Edition/P/AdditionalResults/E/ExplicitLargeImageContradiction.lean#L18-L23))
is a proved abstract lemma: from $10^{80}\le B$, $0\le A\le B$, $E\le B$,
$B^{10^{10}(E+4)}\le p$, $p^{1/4}\le k$, $k^2\le p$, $B^3d\le k$, $0<D\le360d$,
$0\le h$, $0\le\varpi$, $p\varpi\le120dh$, the root-discriminant bound
$D\le p\to l\le10^{50}\bigl(D/k+e^{2(1+\log p)^{3/4}}/p^{1/80}\bigr)\cdot(h+\log^3p+\varpi)+10(\log p)^2(1+\varpi)$,
the height bound of step 2 in the variables $h,l,D$, and
$k^2\le10^{50}(D+k\sqrt D)(h+\log^3p+\varpi)+100l$, it derives `False`.
In `false_of_height_bound` these three estimates are supplied respectively by the
assumed `QuadraticLogRootDiscriminantBound`, by step 2, and by the assumed
`CMHeightBound`, with $B=A+E+10^{80}$, $D=m$, $h=h(i)$. The first of the two bounds
$k^2\le p$ and $p\varpi\le120\,d\,h$ uses $k=p^{1/4}$ or $p^{1/2}$ according as
$\det\phi=0$ or not (`primeWeight2`, `P.M61427 175`,
[line 181](../Edition/P/AdditionalResults/L/LargeGaloisImageFramework.lean#L181-L181)).
The second follows from $p\varpi\le[K:\mathbb Q](h+h)$ and $[K:\mathbb Q]\le60d$
([`P.M44732 94–105`](../Edition/P/AdditionalResults/E/ExplicitLargeImageContradiction.lean#L99-L110)).
Note $360=60\cdot3\cdot2$: the factor $60$ is the auxiliary degree over $F$, and
$3\cdot2$ is the cube-then-square extensions.

**4. Why the fourth power, and the $n=2$ versus $n=4$ split.**
The assembled theorem (`P.M44732 107–149`) assumes, besides the inputs of steps
1 and 3, `GaloisImageCMReduction`, `CompatibleCMExists`, `Dual` and
`BadReductionHeightBound2`, and proves `UniformBoundStatement5`, i.e.
`Uniform3` at $C=(A+E+10^{80})^{10^{10}(E+4)}$
(`P.M68925 44–49`, [lines 50–55](../Edition/P/AdditionalResults/U/UniformGaloisImageFromAbcBounds.lean#L50-L55)).
Its internal `key` says: for $2\le n\le4$, if $C\,d_F^{\,n}<p$ then $37\le p$ and every
auxiliary witness over a field of degree at most $60d_F$ has $\det\phi=0$ and $n\ne4$
([`P.M44732 112–114`](../Edition/P/AdditionalResults/E/ExplicitLargeImageContradiction.lean#L117-L119)).
The bound $(A+E+10^{80})^3d_F\le k$ is obtained by raising to the $n$-th power,
$((A+E+10^{80})^3d_F)^n\le p$, and taking $n$-th roots. In the singular case
$k=p^{1/4}$ this needs $n\cdot\frac14\ge1$; under the outer contrary assumption the
proof forces $n=4$ exactly there, while in the invertible case $k=p^{1/2}$ and
$2\le n$ already gives $n\cdot\frac12\ge1$
([`P.M44732 119–129`](../Edition/P/AdditionalResults/E/ExplicitLargeImageContradiction.lean#L124-L134)).
Step 3 is then applied through `q`. If $\det\phi=0$, the assumed `Dual` produces a
second period pair joined by a matrix of determinant $p$ (`P.M61427 150–152`,
[lines 156–158](../Edition/P/AdditionalResults/L/LargeGaloisImageFramework.lean#L156-L158)),
and the proof applies `q` to whichever of $j,j'$ has the larger height, bounding
$h(j)+h(j')$ by twice that height. If $\det\phi\ne0$ it applies `q` directly, with
$h(j)\le h(j)+h(j)$ from $h(j)\ge0$
([`P.M44732 130–139`](../Edition/P/AdditionalResults/E/ExplicitLargeImageContradiction.lean#L135-L144)).
At threshold $Cd_F^4$ the alternative $n=4$ contradicts `key`, so no witness exists
and SL follows, with GL when $p\nmid\operatorname{disc}F$ via the reduction.
At the weaker threshold $Cd_F^2$, `key` with $n=2$ forces $\det\phi=0$, which the
reduction turns into a stable cyclic subgroup and exclusion of the invertible
normalizer alternative
([`P.M44732 140–149`](../Edition/P/AdditionalResults/E/ExplicitLargeImageContradiction.lean#L145-L154)).

**5. Compressing $C$ into $T(2^{20})$.**
`le_pow_bound` (`P.M87355 14–15`,
[lines 19–20](../Edition/P/AdditionalResults/H/HeightBoundsToGaloisImageEstimates.lean#L19-L20))
proves $9\le e$, $e\le a$, $a+e+36\le b\Rightarrow
(2^{2^a}+2^e+10^{80})^{10^{10}(2^e+4)}\le2^{2^b}$.
The proof bounds the base by $2^{2^{a+1}}$ using $10^n\le2^{2^a}$ for $4n\le2^a$,
raises it to $2^{e+35}$, and absorbs the exponents by
$2^{a+1}\cdot2^{e+35}=2^{a+e+36}\le2^b$
([`P.M87355 19–28`](../Edition/P/AdditionalResults/H/HeightBoundsToGaloisImageEstimates.lean#L24-L33)).
The abc input at $t=10$ is the definition in `P.M46991 7–9`
([lines 12–14](../Edition/P/NumberFields/D/DoubleTowerAbcInequality.lean#L12-L14)),
proved as a theorem in `P.M99069 26–28`
([lines 31–33](../Edition/P/NumberFields/F/FixedDegreeAbcDerivation.lean#L31-L33)):
`expTower` is the iterated exponential (`P.M26075 8–10`,
[lines 13–15](../Edition/P/AdditionalResults/E/ExplicitAbcTowerBounds.lean#L13-L15)),
so at $t=10$ the coefficient is $A=2^{2^{2^{16}\cdot12}}=T(a)$ with
$a=786432$ and the exponent is $E=2^{2^{13}\cdot12}=2^e$ with $e=98304$.
Indeed $9\le e\le a$ and $a+e+36=884772\le1048576=2^{20}=b$, so $C\le T(2^{20})$
and $T(2^{20})d^4$ is the quartic WA threshold. The propositions named in steps
1, 3 and 4 are hypotheses of the traced theorems. Discharging them is the
upstream assembly, not part of these two proofs.

Here are three proofs used in that assembly.

**The normalizer witness.** `GaloisImageCMReduction` ([`P.M61427`](../Edition/P/AdditionalResults/L/LargeGaloisImageFramework.lean#L190-L193)) has two parts. The first part says SL plus $p\nmid\operatorname{disc}F$ gives the full image. The second part produces the traceless witness over a field of degree at most $60[F:\mathbb Q]$ when SL fails or a normalizer matrix exists.

[`galoisImageCMReduction_holds`](../Edition/P/AdditionalResults/G/GaloisImagesAndModularInterpretations.lean#L145-L197) in `P.M64245` proves both parts. For the first part, [`full_of_unramified`](../Edition/P/AdditionalResults/G/GaloisImagesAndModularInterpretations.lean#L54-L67) picks a primitive $p$-th root of unity.

It moves that root by a Galois automorphism to the power given by the determinant of the target matrix. That move needs $p\nmid\operatorname{disc}F$. It makes the cyclotomic field and $F$ linearly disjoint. Then an SL element corrects the rest.

For the second part, a complex torsion model gives the period pair, the torsion basis and the Galois representation. Three cases follow. A normalizer matrix is conjugated into the model basis over $F$ itself. If the central elements have index at most $60$ in the image, restrict to the fixed field of their preimage. This extension has that index as its degree, and the swap matrix works over it.

In the remaining case, a nonzero traceless matrix normalized up to scalar by the image works over $F$ itself. If its determinant is zero, its image is a stable line. A nonzero vector in that line has order $p$. Its cyclic subgroup is the stable subgroup in the conclusion.

**The compatible period pair.** `CompatibleCMExists` ([`P.M61427`](../Edition/P/AdditionalResults/L/LargeGaloisImageFramework.lean#L152-L153)) asks for a second witness with the same determinant. The new period pair must also satisfy the isogeny degree condition.

[`compatibleCM_of_ext`](../Edition/P/AdditionalResults/S/SquarefreeConjugateDeterminants.lean#L197-L210) in `P.M58036` proves it from `Ext`, `GaloisConjugateTorsion` and `GaloisTransportOfMatrices`. First, the $j$-value lies in the embedded field. Every automorphism fixing the field fixes $j$, by the witness condition. So `Ext` puts $j$ in the range of the embedding.

Next, the set of primitive isogeny determinants from the period pair is finite. For each fixed embedding, the positive determinants divide each other, so they are equal. That bounds the set over each embedding, and there are finitely many embeddings. The proof then feeds the product of all those determinants into a reduction step. That step returns the new witness. Its determinant is unchanged.

The [reduction](../Edition/P/AdditionalResults/S/SquarefreeConjugateDeterminants.lean#L140-L194) uses strong induction on a positive common multiple $N$ of the determinants. If the prime-to-$p$ part of one determinant is divisible by $\ell^2$ for a prime $\ell\ne p$, move along an isogeny of degree $\ell$. Conjugation preserves the witness determinant, and the induction continues with $N/\ell$. When no such square remains, the isogeny degree condition holds.

**Distinct torsion coordinates.** `TorsionIntegralDistinct` ([`P.M61427`](../Edition/P/AdditionalResults/L/LargeGaloisImageFramework.lean#L95-L96)) concerns a valuation subring $O$ of $\mathbb C$. It assumes $1<N$, $(6N)^{-1}\in O$ and $c_4\in O$. It concludes that $x_N(a)\in O$ for every nonzero label $a$.

It also concludes that coordinates with nonzero labels $a,a'$ differ by a nonunit only when $a=\pm a'$. [`torsionIntegralDistinct_holds`](../Edition/P/AdditionalResults/T/TorsionCoordinateReductionAndOrbits.lean#L87-L90) in `P.M13135` proves both parts. Integrality comes from [`thetaVar2`](../Edition/P/AdditionalResults/T/TorsionCoordinateReductionAndOrbits.lean#L65-L69).

The sixth power of the coordinate is a modular orbit value. Its $q$-expansion has coefficients in $O$. So the sixth power lies in $O$, and then the coordinate does too.

Distinctness comes from [`torsion_x_sub_not_mem_nonunits`](../Edition/P/AdditionalResults/T/TorsionCoordinateReductionAndOrbits.lean#L70-L86). When $a\ne\pm b$, the inverse twelfth power of the difference is again a modular orbit value with coefficients in $O$. The lemma `wp_difference_units_of_orbits` gives nonvanishing. With the inverse in $O$ as well, the difference is a unit.

Both integrality arguments use [`modular_orbit_value_mem`](../Edition/P/AdditionalResults/T/TorsionCoordinateReductionAndOrbits.lean#L53-L64). It forms a monic polynomial from the finite orbit. Invariance expresses its coefficients as integral polynomials in $j=c_4^3$, so they lie in $O$.

Three further steps supply the finite place estimates, conjugate torsion and the dual witness.

**Finite place facts.** `FinitePlaceFacts2` ([`P.M61427`](../Edition/P/AdditionalResults/L/LargeGaloisImageFramework.lean#L169-L176)) has four parts. The ramification index at a finite place lies between $1$ and the degree. The weighted average over places above a rational prime $\ell$ equals $\log\ell$.

The bad reduction height does not change under a field embedding. Every finite place also comes from a valuation subring of $\mathbb C$ through the embedding.

[`weakHypothesis_holds`](../Edition/P/AdditionalResults/F/FinitePlaceAveragesAndBaseChange.lean#L162-L164) in `P.M38249` assembles the four parts. The lower bound reads the valuation of the residue characteristic. It is below $1$ and nonzero, so its negative logarithm is at least $1$ ([lines 42–48](../Edition/P/AdditionalResults/F/FinitePlaceAveragesAndBaseChange.lean#L42-L48)).

The upper bound compares norms. The prime power for the index divides the norm of the principal ideal generated by the residue characteristic. That norm is the prime raised to the degree ([lines 50–54](../Edition/P/AdditionalResults/F/FinitePlaceAveragesAndBaseChange.lean#L50-L54)).

The average uses ideal factorization. The logarithm of an ideal norm splits over places by multiplicity. For the principal ideal $(\ell)$ the norm is $\ell$ raised to the degree. Dividing by the degree gives $\log\ell$ ([lines 56–73](../Edition/P/AdditionalResults/F/FinitePlaceAveragesAndBaseChange.lean#L56-L73)).

Base change pulls the weighted sum back along places above each place below. Relative ramification indices and place norms telescope, so the bad reduction height is unchanged ([lines 119–146](../Edition/P/AdditionalResults/F/FinitePlaceAveragesAndBaseChange.lean#L119-L146)).

The valuation subring comes from extending the place valuation ring inside $\mathbb C$. A local ring extension gives a valuation subring with the same units and nonunits on the embedded field ([lines 148–160](../Edition/P/AdditionalResults/F/FinitePlaceAveragesAndBaseChange.lean#L148-L160)). The ideal factorization and ramification inputs stay cited by statement.

**Conjugate torsion.** `GaloisConjugateTorsion` ([`P.M61427`](../Edition/P/AdditionalResults/L/LargeGaloisImageFramework.lean#L128-L131)) says a complex automorphism moves a period pair to another period pair. When the pair has no complex multiplication, the conjugate pair also has none.

For each level $N>1$ there is a matrix over $\mathbb Z/N$ matching the automorphism on torsion coordinates. Its determinant records the power applied to a root of unity.

[`conj`](../Edition/P/AdditionalResults/F/FrameConjugationAndMatrixTransport.lean#L214-L235) in `P.M67653` proves it. The conjugate $j$-value has a period pair, and the frame construction matches its invariants to the conjugated $c_4$ and $c_6$ ([lines 215–217](../Edition/P/AdditionalResults/F/FrameConjugationAndMatrixTransport.lean#L215-L217)).

The matrix comes from [`rel`](../Edition/P/AdditionalResults/F/FrameConjugationAndMatrixTransport.lean#L174-L207). The automorphism sends a primitive $N$-th root of unity to a unit power $s$ ([lines 177–179](../Edition/P/AdditionalResults/F/FrameConjugationAndMatrixTransport.lean#L177-L179)). Fricke function values at nonzero torsion indices have integral expansions ([line 190](../Edition/P/AdditionalResults/F/FrameConjugationAndMatrixTransport.lean#L190)). Matching their conjugates gives an element of $\mathrm{SL}(2,\mathbb Z)$ ([lines 191–200](../Edition/P/AdditionalResults/F/FrameConjugationAndMatrixTransport.lean#L191-L200)).

The matrix is the diagonal matrix with entries $s$ and $1$, times the reduction of the inverse of that element. Its determinant is $s$ ([lines 201–202](../Edition/P/AdditionalResults/F/FrameConjugationAndMatrixTransport.lean#L201-L202)). The Fricke product formula turns the value identity into the torsion coordinate identity ([lines 203–207](../Edition/P/AdditionalResults/F/FrameConjugationAndMatrixTransport.lean#L203-L207)).

Non-CM is preserved by a scalar argument. A conjugate isogeny transports any endomorphism back ([lines 218–220](../Edition/P/AdditionalResults/F/FrameConjugationAndMatrixTransport.lean#L218-L220)). The non-CM hypothesis makes the transported matrix scalar over $\mathbb Z$ ([line 221](../Edition/P/AdditionalResults/F/FrameConjugationAndMatrixTransport.lean#L221)). The transport relation then forces the original endomorphism to be scalar modulo every $N>1$ ([lines 222–230](../Edition/P/AdditionalResults/F/FrameConjugationAndMatrixTransport.lean#L222-L230)), hence scalar over $\mathbb Z$ ([lines 231–235](../Edition/P/AdditionalResults/F/FrameConjugationAndMatrixTransport.lean#L231-L235)). The frame and Fricke inputs stay cited by statement.

**The determinant zero dual.** `Dual` ([`P.M61427`](../Edition/P/AdditionalResults/L/LargeGaloisImageFramework.lean#L156-L159)) starts with a traceless witness of determinant zero. It returns a second witness, also determinant zero, joined to the first by a matrix of determinant $p$. Both period pairs satisfy the isogeny degree condition.

[`dual_holds`](../Edition/P/AdditionalResults/S/SquarefreeConjugateDeterminants.lean#L213-L248) in `P.M58036` proves it. A kernel matrix for the witness has determinant $p$ and first row zero modulo $p$ ([line 214](../Edition/P/AdditionalResults/S/SquarefreeConjugateDeterminants.lean#L214)). It moves the period pair to a second pair, and non-CM carries over ([lines 215–217](../Edition/P/AdditionalResults/S/SquarefreeConjugateDeterminants.lean#L215-L217)). The new witness matrix is the nilpotent matrix with a single $1$ below the diagonal ([lines 218–219](../Edition/P/AdditionalResults/S/SquarefreeConjugateDeterminants.lean#L218-L219)).

The witness condition at the new pair is the hard part. An automorphism fixing the field gives a conjugate frame ([lines 220–222](../Edition/P/AdditionalResults/S/SquarefreeConjugateDeterminants.lean#L220-L222)). Transport produces an intertwiner between the two torsion actions ([lines 223–231](../Edition/P/AdditionalResults/S/SquarefreeConjugateDeterminants.lean#L223-L231)). Its upper right entry must vanish, or the primitive kernel matrix would vanish modulo $p$ ([lines 232–237](../Edition/P/AdditionalResults/S/SquarefreeConjugateDeterminants.lean#L232-L237)). The remaining entries give the normalizing scalar ([lines 238–240](../Edition/P/AdditionalResults/S/SquarefreeConjugateDeterminants.lean#L238-L240)).

The degree condition at the new pair follows from the old one. A primitive isogeny from the new pair composes with the kernel matrix and the adjugate of its Galois conjugate ([lines 241–244](../Edition/P/AdditionalResults/S/SquarefreeConjugateDeterminants.lean#L241-L244)). The coprime part of its determinant divides the corresponding part from the old pair, so squarefreeness carries over ([lines 245–248](../Edition/P/AdditionalResults/S/SquarefreeConjugateDeterminants.lean#L245-L248)). The kernel, transport and intertwiner inputs stay cited by statement.

## WB · Project 04 · Eliminating the field discriminant

The single basis in `Statements.SerreUniformityQuestion 47–57` must realize each invertible $g$ satisfying $\det g=1$ **or** $p\nmid D$. This proof obtains a degree-only estimate in two stages.

**Cyclic subgroups.** For a non-CM curve over a field of degree at most $m$, a point whose Galois conjugates are all integer multiples of it has additive order at most

$$
B(m)=T(5000\cdot 2^{6m}+186).
$$

This is a bound on the order of a generator of a stable subgroup. The generator need not be rational. See `P.M39924 17–20` and `P.M95958 39`. The field-height input uses $T(5000\cdot2^u)$ for an auxiliary degree limit $u$ (`P.M69172 29–42`). The proof applies it with limit $6m$, feeding the order estimate at `P.M27780 55–66` into `P.M20755 44–55` and `P.M83833 9–17`.

**Remaining image obstruction.** Set $A(d)=T(17500\cdot 2^d)$. Above
$$
Q(d)=1000B(60d^2)+A(d)^{600},
$$
failure of SL leads to a curve $V$ over $K=\mathbb Q(j(V))$ with $[K:\mathbb Q]\le d$. The obstruction is a trace-zero matrix $J$ for which $z^2+\det J$ has no root modulo $p$. The Galois action intertwines $J$ up to sign (`P.M07643 11–16`, `P.M39924 22–29`, `P.M71246 20–22` and `P.M16904 10–29`).

To see why $D$ can disappear, write $j=j(V)$, $D_K=|\operatorname{disc}K|$ and $R_\infty$ for the normalized sum of $\log Nv$ at **finite** primes where $j$ has a pole (`P.M92196 29–31`). The estimates used at `P.M39924 34–51` and `P.M18681 46–68` include

$$
\begin{aligned}
R_\infty &\le 2h(j)/(p+1)+80,\\
\log\operatorname{rad}D_K &\le \log(6p)+dR_\infty+2d^2\log p+
10^{33}d^6\frac{h(j)+(\log p)^3}{p^{1/4}},\\
\log D_K &\le d\log\operatorname{rad}D_K+d^2\log d.
\end{aligned}
$$

The abc input has slope $7/6$. Its margin $1-5(7/6)/6=1/36$ explains the integer $288=8\cdot36$ chosen in `P.M18681 69–78`. The resulting inequalities at `P.M18681 91–108` are
$$
h(j)+1\le3600(1+A(d)(1+\log D_K))\log p,
\qquad p\le 10^{700}(d+h(j))^{120}.
$$

The proof combines these with the discriminant estimates to contradict the assumed prime size. `P.M08271 16–19` and `P.M71246 34–49` assemble SL and the unramified upgrade. `P.M20755 23–42` bounds $Q(d)+20$ by $T(2^{360d^2+13})$ and splits on $p\mid D$. Follow `P.M83833 31–33` to `Statements.SerreUniformityQuestionProvedWB 8–13`.

### Tracing the WB contradiction, step by step

The inequalities displayed above meet in one theorem, `false_of_large_cartan_prime`
(`P.M18681 13–108`, [lines 19–114](../Edition/P/Consequences/L/LargeCartanPrimeContradiction.lean#L19-L114)).
It is a proved implication whose conclusion is `False`.
Its premises are five named propositions, one statement about Cartan-normalizer images
and conditions on two functions $A$ and $B$; this module proves none of them.
It is applied once, in `uniform_prime_bound_of_estimates` (`P.M16904 10–29`, [lines 15–34](../Edition/P/Consequences/U/UniformPrimeBoundFromHeightEstimates.lean#L15-L34)), which proves
`uniformityAssembly` (`P.M39924 44–51`, [lines 50–57](../Edition/P/Consequences/S/SerreUniformityReductionStatements.lean#L50-L57)).
There SL is assumed to fail for a curve over a field $F$ with $n=[F:\mathbb Q]$ and
$1000B(60n^2)+A(n)^{600}<p$, `reductionToNormalizerCartan` supplies $K$ and $V$ with
$[K:\mathbb Q]\le n$ and the setup described in step 1, and the theorem is called with $d=n$.

**1. What is assumed.** The statement ([`P.M18681 13–21`](../Edition/P/Consequences/L/LargeCartanPrimeContradiction.lean#L19-L27)) takes

* `radicalDiscriminantHeightBound` (`P.M39924 38–42`, [lines 44–48](../Edition/P/Consequences/S/SerreUniformityReductionStatements.lean#L44-L48)), the bound for
  $\log\operatorname{rad}D_K$ displayed above;
* `discriminantRadicalBound` (`P.M39924 34–36`, [lines 40–42](../Edition/P/Consequences/S/SerreUniformityReductionStatements.lean#L40-L42)): $\log D_F\le m\log\operatorname{rad}D_F+m^2\log m$
  for every number field $F$ of degree $m$ and absolute discriminant $D_F$;
* `ExceptionalJPrimeSumBound` (`P.M94702 68–73`, [lines 74–79](../Edition/P/Consequences/T/TruncatedPrimeSumsAndJHeightStatements.lean#L74-L79)) and `JHeightFromTruncatedPrimeSum`
  (`P.M94702 79–85`, [lines 85–91](../Edition/P/Consequences/T/TruncatedPrimeSumsAndJHeightStatements.lean#L85-L91)), the two height packages that step 2 of the WD trace below also uses;
* `primeBoundHypothesis (10 ^ 700) 120` (`P.M07643 35–37`, [lines 41–43](../Edition/P/Consequences/C/CartanImageHeightBoundStatements.lean#L41-L43)): $p\le10^{700}([F:\mathbb Q]+h(j))^{120}$
  for a non-CM curve over $F$ with `HasCartanNormalizerImage`;
* for every curve $W$ with $\Delta\ne0$ and every prime $p\ge5$ with
  `HasCartanNormalizerImage W p`, both $\neg\mathrm{SL}$ and $R_\infty\le2h(j)/(p+1)+80$;
* a monotone $A:\mathbb N\to\mathbb N$ with $10^{30}m^7\le A(m)$ and
  `FieldInequalityAt m (1/6) (A m)` for every $m$;
* `stableCyclicTorsionBound B` (`P.M39924 17–20`, [lines 23–26](../Edition/P/Consequences/S/SerreUniformityReductionStatements.lean#L23-L26)).

The data are a number field $K$, a curve $V$ over $K$ with `IsNormalizerCartanSetup V p`
(`P.M39924 22–23`, [lines 28–29](../Edition/P/Consequences/S/SerreUniformityReductionStatements.lean#L28-L29)), a prime $p$ and a natural number $d$ with $[K:\mathbb Q]\le d$ and
$1000B(60d^2)+A(d)^{600}<p$.
The setup has four parts: $\Delta\ne0$, no complex multiplication, $K=\mathbb Q(j(V))$ and
the Cartan-normalizer image.
The proof names the first, second and fourth ([`P.M18681 22`](../Edition/P/Consequences/L/LargeCartanPrimeContradiction.lean#L28)).
The third is used only in step 3, where the whole setup is passed on.
Below, $n=[K:\mathbb Q]$ and $j=j(V)$.

**2. Sizes forced by the threshold.** Since $1\le n\le d$, the lower bound on $A$ gives

$$
10^{30}\le10^{30}d^7\le A(d)\le A(d)^2\le A(d)^{600}<p .
$$

From this chain and the threshold inequality `omega` reads off $5\le p$, $1000\le p$, $288^2\le p$, $6d<p$ (because
$d\le d^7$), $1000B(60d^2)<p$ and $10^{40}\le p$ (because $10^{40}\le(10^{30})^2\le A(d)^2$)
([`P.M18681 23–42`](../Edition/P/Consequences/L/LargeCartanPrimeContradiction.lean#L29-L48)).
After the casts to real numbers ([`P.M18681 43–46`](../Edition/P/Consequences/L/LargeCartanPrimeContradiction.lean#L49-L52)), `log_bounds_of_large_parameters`
(`P.M86158 10–12`, [lines 15–17](../Edition/P/Consequences/L/LargeParameterLogarithmicBounds.lean#L15-L17)) is called with $p$, $A(d)$ and $d$.
Two of its four conclusions are kept ([`P.M18681 47–48`](../Edition/P/Consequences/L/LargeCartanPrimeContradiction.lean#L53-L54)):

$$
1\le\log p,\qquad 10^{40}A(d)^2(\log p)^4\le p^{1/4}.
$$

**3. The three bounds that involve the discriminant.** The statement about
Cartan-normalizer images, applied to $V$ and $p$, gives $\neg\mathrm{SL}$ and
$R_\infty\le2h(j)/(p+1)+80$ ([`P.M18681 49`](../Edition/P/Consequences/L/LargeCartanPrimeContradiction.lean#L55)).
`radicalDiscriminantHeightBound`, applied with the whole setup and the size conditions
$10^{40}\le p$, $6d<p$ and $1000B(60d^2)<p$, gives the displayed bound for
$\log\operatorname{rad}D_K$ ([`P.M18681 50`](../Edition/P/Consequences/L/LargeCartanPrimeContradiction.lean#L56)).
For the third bound the proof first records $h(j)\ge0$, $D_K\ge1$ because the discriminant
is a nonzero integer, and $\operatorname{rad}D_K\ge1$ because it is a product of primes
([`P.M18681 51–60`](../Edition/P/Consequences/L/LargeCartanPrimeContradiction.lean#L57-L66)).
`discriminantRadicalBound` is stated with the true degree $n$.
Since $\log\operatorname{rad}D_K\ge0$, $1\le n\le d$ and $0\le\log n\le\log d$, each of its
two terms can only grow when $n$ is replaced by $d$, which gives
$\log D_K\le d\log\operatorname{rad}D_K+d^2\log d$ ([`P.M18681 61–68`](../Edition/P/Consequences/L/LargeCartanPrimeContradiction.lean#L67-L74)).

**4. The abc input and the number 288.** Put $c=A(n)(1+\log D_K)$, with $A$ taken at the
true degree $n$.
`field_bound_of_height_conductor` (`P.M47168 19–21`, [lines 24–26](../Edition/P/Consequences/E/ExplicitHeightConductorBounds.lean#L24-L26)) specializes `FieldInequalityAt n (1/6) (A n)`
(`P.M71087 27–29`, [lines 32–34](../Edition/P/AdditionalResults/A/AbcAndEffectiveNumberFieldVariants.lean#L32-L34)) to the field $K$:
$h(x)\le\frac76R_K(x)+c$ for every $x\in K$ other than $0$ and $1$ ([`P.M18681 69–74`](../Edition/P/Consequences/L/LargeCartanPrimeContradiction.lean#L75-L80)).
Here $R_K(x)$ is `logarithmicRadical2 x`, the radical term $R_F(x)$ defined near the start
of this guide.
With slope $\kappa=7/6$ the margin is $1-5\kappa/6=1/36$, and $\lceil8/(1/36)\rceil=288$
([`P.M18681 77–80`](../Edition/P/Consequences/L/LargeCartanPrimeContradiction.lean#L83-L86)).
That is the truncation level at which `ExceptionalJPrimeSumBound` is applied.
Its premises here are $\Delta\ne0$, the no-CM condition at one complex embedding of $K$,
$1000\le p$, $1\le288$, $288^2\le p$ and $\neg\mathrm{SL}$, and it gives ([`P.M18681 75–76`](../Edition/P/Consequences/L/LargeCartanPrimeContradiction.lean#L81-L82))

$$
p^{1/4}\,S_{288}(p,j)\le10^{36}\bigl(h(j)+(\log p)^3\bigr),
$$

where $S_M(p,j)$ is `truncatedJPrimeSum M p j` (`P.M94702 21–25`, [lines 26–31](../Edition/P/Consequences/T/TruncatedPrimeSumsAndJHeightStatements.lean#L26-L31)).
Writing $\operatorname{ord}_v$ for `projectiveVanishingOrder`, it is the sum of $\log Nv$,
divided by $n$, over the finite primes $v$ with $\operatorname{ord}_v(6p)=0$ for which
$0<-\operatorname{ord}_vj<M$, or $\operatorname{ord}_vj>0$ is not divisible by $3$, or
$\operatorname{ord}_v(j-1728)>0$ is odd.

**5. The growth condition.** `JHeightFromTruncatedPrimeSum` also needs
$10^{40}((\log p)^3+1)\le\frac1{36}p^{1/4}$.
Because $\log p\ge1$, both $(\log p)^3$ and $1$ are at most $(\log p)^4$, so the left side
is at most $2\cdot10^{40}(\log p)^4$.
Because $A(d)\ge10^{30}$, $72\le A(d)^2$, so
$72\cdot10^{40}(\log p)^4\le10^{40}A(d)^2(\log p)^4\le p^{1/4}$ by step 2.
Dividing by $36$ gives the condition ([`P.M18681 81–90`](../Edition/P/Consequences/L/LargeCartanPrimeContradiction.lean#L87-L96)).

**6. The height bound.** `JHeightFromTruncatedPrimeSum`, applied with $\kappa=7/6$ and the
$c$ of step 4, turns the results of steps 4 and 5 into
$h(j)+1\le100(1+c)\log p/(1/36)=3600(1+c)\log p$ ([`P.M18681 91–92`](../Edition/P/Consequences/L/LargeCartanPrimeContradiction.lean#L97-L98)).
Monotonicity of $A$ and $n\le d$ give $c\le A(d)(1+\log D_K)$, hence ([`P.M18681 93–101`](../Edition/P/Consequences/L/LargeCartanPrimeContradiction.lean#L99-L107))

$$
h(j)+1\le3600\bigl(1+A(d)(1+\log D_K)\bigr)\log p .
$$

This is the only use of the monotonicity of $A$.

**7. The image bound.** `primeBoundHypothesis`, applied to $V$, gives
$p\le10^{700}(n+h(j))^{120}$, and $n\le d$ gives $p\le10^{700}(d+h(j))^{120}$
([`P.M18681 102–106`](../Edition/P/Consequences/L/LargeCartanPrimeContradiction.lean#L108-L112)).

**8. Five real inequalities with no solution.** The last step ([`P.M18681 107–108`](../Edition/P/Consequences/L/LargeCartanPrimeContradiction.lean#L113-L114)) hands
everything to `false_of_large_prime_height_bounds` (`P.M72190 11–16`, [lines 16–21](../Edition/P/Consequences/C/ContradictionFromHeightAndRamificationBounds.lean#L16-L21)), a lemma about real
numbers only.
Write $h=h(j)$, $P=R_\infty$, $R=\log\operatorname{rad}D_K$, $\delta=\log D_K$ and
$A=A(d)$; the Lean statement calls $\delta$ `D`.
The lemma assumes $1\le d$, $10^{30}d^7\le A$, $A^{600}<p$, $0\le h$ and

$$
\begin{aligned}
h+1&\le3600(1+A(1+\delta))\log p,\\
\delta&\le dR+d^2\log d,\\
R&\le\log(6p)+dP+2d^2\log p+10^{33}d^6\frac{h+(\log p)^3}{p^{1/4}},\\
P&\le\frac{2}{p+1}h+80,\\
p&\le10^{700}(d+h)^{120},
\end{aligned}
$$

and concludes `False`.
Its proof is one line with two calls ([`P.M72190 17`](../Edition/P/Consequences/C/ContradictionFromHeightAndRamificationBounds.lean#L22)), traced in steps 9 and 10.

**9. The first four inequalities give $h\le10^6Ad^3(\log p)^2$.**
`height_le_of_ramification_estimates` (`P.M86394 10–15`, [lines 15–20](../Edition/P/Consequences/H/HeightBoundFromRamificationEstimates.lean#L15-L20)) uses everything except the image
bound.
Write $\ell=\log p$, $q=p^{1/4}$, $X=h/q$ and $Y=\ell^3/q$ ([`P.M86394 36–40`](../Edition/P/Consequences/H/HeightBoundFromRamificationEstimates.lean#L41-L45)).
The lemma of step 2 gives $1\le\ell$ and $10^{40}A^2\ell^4\le q$ ([`P.M86394 16`](../Edition/P/Consequences/H/HeightBoundFromRamificationEstimates.lean#L21)).
With $10^{30}d^7\le A$ this becomes $10^{70}Ad^7\ell^4\le q$, and so ([`P.M86394 42–56`](../Edition/P/Consequences/H/HeightBoundFromRamificationEstimates.lean#L47-L61))

$$
10^{70}A\ell d^7X\le h,\qquad10^{70}A\ell d^7Y\le1 .
$$

The elementary bounds $q\le p+1$, $\log(6p)\le5+\ell$ and $\log d\le d$ ([`P.M86394 25–35`](../Edition/P/Consequences/H/HeightBoundFromRamificationEstimates.lean#L30-L40))
turn the inequalities for $P$ and $R$ into ([`P.M86394 57–68`](../Edition/P/Consequences/H/HeightBoundFromRamificationEstimates.lean#L62-L73))

$$
R\le(5+\ell)+d(2X+80)+2d^2\ell+10^{33}d^6X+10^{33}d^6Y .
$$

Multiply by $d$ and add $d^2\log d\le d^3$.
Because $1\le d$ and $1\le\ell$, every term without $X$ or $Y$ is at most a multiple of
$d^3\ell$, and the multiples add up to $5+1+80+2+1=89$; also $d^2X\le d^7X$ ([`P.M86394 69–77`](../Edition/P/Consequences/H/HeightBoundFromRamificationEstimates.lean#L74-L82)):

$$
\delta\le89\,d^3\ell+(2+10^{33})d^7X+10^{33}d^7Y .
$$

Substitute this into $h+1\le3600(1+A(1+\delta))\ell$.
By the two bounds displayed first, the $X$ term is at most $3600(2+10^{33})10^{-70}h$ and
the $Y$ term at most $3600\cdot10^{33}\cdot10^{-70}$, and both are negligible.
The remaining terms are $3600\ell+3600A\ell+3600\cdot89\,Ad^3\ell^2$, and
$\ell\le A\ell\le Ad^3\ell^2$ bounds them by $327600\,Ad^3\ell^2$.
That leaves room to spare under the stated constant $10^6$, and the closing `nlinarith`
finishes from these facts ([`P.M86394 78–87`](../Edition/P/Consequences/H/HeightBoundFromRamificationEstimates.lean#L83-L92)).

**10. The image bound then fails.** `false_of_height_and_image_bounds` (`P.M17678 10–12`, [lines 15–17](../Edition/P/Consequences/L/LargeParameterHeightContradiction.lean#L15-L17))
takes $h\le10^6Ad^3\ell^2$ and $p\le10^{700}(d+h)^{120}$.
Put $r=p^{1/1200}$, which the Lean proof also calls `q`.
Then $r^{1200}=p$.
The lemma of step 2 gives $1\le\ell$, $\ell\le1200r$ and $10^{18000}<p$, and the last of
these gives $r>10^{15}$ ([`P.M17678 13–23`](../Edition/P/Consequences/L/LargeParameterHeightContradiction.lean#L18-L28)).
From $10^{30}d^7\le A$ comes $d^3\le d^7\le A$, and from $A^{600}<p$ comes $A^2<r^4$
([`P.M17678 24–35`](../Edition/P/Consequences/L/LargeParameterHeightContradiction.lean#L29-L40)).
So $h\le10^6A^2\ell^2$ and $d\le A^2\ell^2$, while
$A^2\ell^2\le r^4(1200r)^2=1440000\,r^6$; together $d+h\le10^{13}r^6$ ([`P.M17678 36–52`](../Edition/P/Consequences/L/LargeParameterHeightContradiction.lean#L41-L57)).
The image bound becomes

$$
r^{480}r^{720}=p\le10^{700}(10^{13}r^6)^{120}=10^{2260}r^{720},
$$

so $r^{480}\le10^{2260}$ ([`P.M17678 53–60`](../Edition/P/Consequences/L/LargeParameterHeightContradiction.lean#L58-L65)).
But $r>10^{15}$ gives $r^{480}>10^{7200}$, and $2260\le7200$ ([`P.M17678 61–65`](../Edition/P/Consequences/L/LargeParameterHeightContradiction.lean#L66-L70)).

**11. The logarithm lemma.** `log_bounds_of_large_parameters` has the same three size
hypotheses $1\le d$, $10^{30}d^7\le A$ and $A^{600}<p$.
First $(10^{30})^{600}\le A^{600}<p$ gives $10^{18000}<p$, and then $\log10\ge1-\frac1{10}$
gives $\log p\ge1$ ([`P.M86158 13–26`](../Edition/P/Consequences/L/LargeParameterLogarithmicBounds.lean#L18-L31)).
Mathlib's `log_le_rpow_div` gives $\log p\le1200\,p^{1/1200}$ ([`P.M86158 27–29`](../Edition/P/Consequences/L/LargeParameterLogarithmicBounds.lean#L32-L34)).
For the last conclusion write $r=p^{1/1200}$ again.
Then $p^{1/4}=r^{300}$, $r\ge10$, $A^2\le r^4$ and $\ell^4\le1200^4r^4$, while
$10^{40}\cdot1200^4\le10^{56}\le r^{56}\le r^{292}$.
Multiplying, $10^{40}A^2\ell^4\le r^{292}r^8=r^{300}$ ([`P.M86158 31–65`](../Edition/P/Consequences/L/LargeParameterLogarithmicBounds.lean#L36-L70)).

Steps 8 to 11 are arithmetic with real numbers only.
The arithmetic of the curve enters only through the premises listed in step 1.

### Why a finite orbit forces algebraicity

Fix an embedding $\iota:\overline F\to\mathbb C$ and write $E$ for its image.
The [finite-orbit lemma](../Edition/P/Consequences/C/ComplexAutomorphismsAndFiniteOrbits.lean#L63-L92) assumes a finite set $S$ contains
$\sigma(z)$ for every field automorphism of $\mathbb C$ fixing $E$ pointwise.
It concludes $z\in E$.

If $z$ were outside $E$, it would be [transcendental over $E$](../Edition/P/Consequences/C/ComplexAutomorphismsAndFiniteOrbits.lean#L50-L61)
because $E$ is algebraically closed. For every natural number $n$, the substitution
$X\mapsto X+n$ would then give an automorphism of $E(z)$ fixing $E$.
[Extend it to $\mathbb C$](../Edition/P/Consequences/C/ComplexAutomorphismsAndFiniteOrbits.lean#L29-L39) by first choosing a transcendence basis
over $E(z)$ and then extending across the algebraic extension.
This puts all the distinct numbers $z+n$ in $S$, contradicting finiteness.
The [theta realization argument](../Edition/P/Consequences/T/ThetaRealizationFromModularTransformations.lean#L248-L263) applies this lemma twice,
using finite sets indexed by $\mathrm{SL}_2(\mathbb F_p)$ and by $\mathbb F_p$.

### Where a trace-zero matrix or the orders 12, 24 and 60 come from

Let $G$ be a subgroup of $\mathrm{GL}_2(\mathbb F_p)$ whose order is prime to $p$.
[`P.M67264 14–56`](../Edition/P/Consequences/C/CoprimeGL2SubgroupDichotomy.lean#L20-L62)
leaves two possibilities. Either some invertible $J$ of trace zero satisfies
$gJ=\pm Jg$ for every $g\in G$, or $G$ has 12, 24 or 60 elements modulo scalars.
In the second case every $g\in G$ also has a scalar power $g^e$ with $1\le e\le5$.

The proof counts fixed points. Let $H$ be $G$ modulo scalars, with $n>1$ elements,
acting on the projective line over $\mathbb F_{p^2}$. Every $h\ne1$ in $H$ fixes exactly
two points, because a nonscalar matrix of order prime to $p$ has two eigenlines there
([lines 29–33](../Edition/P/Consequences/C/CoprimeGL2SubgroupDichotomy.lean#L35-L39),
with the proof [explained below](#why-a-nonscalar-matrix-of-order-prime-to-p-has-two-fixed-points-over-the-quadratic-extension)).

1. **Count the fixed points by orbits.** An orbit of $d$ points has stabilizers of order
   $n/d$, so it accounts for $d(n/d-1)=n-d$ pairs $(h,x)$ with $h\ne1$ and $hx=x$. Each
   $h\ne1$ accounts for two pairs. Hence $\sum(n-d)=2(n-1)$ over all orbits
   ([`P.M25166 9–42`](../Edition/P/Consequences/O/OrbitDefectCounting.lean#L14-L47)).
   The source gets this identity from Burnside's lemma.
2. **Solve for the orbit sizes.** An orbit with $d<n$ has $d\mid n$, so $d\le n/2$ and
   $n/2\le n-d\le n-1$. The total $2n-2$ therefore needs two or three such orbits. If there
   are two, both have size 1. If there are three, their sizes add up to $n+2$. They cannot
   all be at most $n/3$, so one is $n/2$ and the other two add up to $n/2+2$. If one of
   those is $n/2$, the last one is 2. They cannot both be at most $n/4$, so otherwise one is
   $n/3$ and the last is $n/6+2$. That number must be $n/3$, $n/4$ or $n/5$, which gives
   $n=12$, $24$ or $60$
   ([`P.M24624 9–87`](../Edition/P/Consequences/B/BranchDivisorClassification.lean#L14-L92)).
3. **Return to the matrices.** Two orbits of size 1, or one orbit of size 2, give a pair of
   points preserved by $H$, together with some $h\ne1$ fixing both
   ([`P.M98092 74–108`](../Edition/P/Consequences/F/FiniteActionsWithTwoFixedPoints.lean#L80-L114)).
   If $g\in G$ represents $h$, then $J=2g-\operatorname{tr}(g)I$ has trace zero and the
   required property
   ([`P.M67264 44–53`](../Edition/P/Consequences/C/CoprimeGL2SubgroupDichotomy.lean#L50-L59)).
   In the remaining case every orbit size below $n$ is at least $n/5$. The stabilizer of a
   fixed point of $h$ then has at most five elements, and its order serves as $e$
   ([`P.M98092 109–129`](../Edition/P/Consequences/F/FiniteActionsWithTwoFixedPoints.lean#L115-L135)).

If every element of $G$ is scalar, $J=\operatorname{diag}(1,-1)$ works.
[`P.M44468 13–29`](../Edition/P/Consequences/P/PrimeFieldLinearSubgroupTrichotomy.lean#L18-L34)
adds the case $p\mid|G|$. The result is containment of $\mathrm{SL}_2(\mathbb F_p)$, at most 60
elements modulo scalars with $p\nmid|G|$, or a nonzero trace-zero matrix $\psi$ for which
each $g\psi$ is a multiple of $\psi g$.

### Why a nonscalar matrix of order prime to p has two fixed points over the quadratic extension

Let $g\in\mathrm{GL}_2(\mathbb F_p)$ be nonscalar, of order $n$ prime to $p$.
[`P.M21101 14–41`](../Edition/P/Consequences/P/ProjectiveLineFixedPointsOverFp2.lean#L19-L46)
shows that $g$ fixes exactly two points of the projective line over $\mathbb F_{p^2}$.
Put $t=\operatorname{tr}g$, $\delta=\det g$ and $N=2g-tI$. A point is fixed when a vector
spanning it is an eigenvector of $g$, and the eigenvalues are the roots of $x^2-tx+\delta$.
The discriminant of this polynomial is $t^2-4\delta=-\det N$.

1. **The order condition makes the discriminant nonzero.** Suppose $\det N=0$ and $p$ is odd.
   Since $N$ also has trace zero, the Cayley–Hamilton identity gives $N^2=0$. Since $g$ is not
   scalar, $N\ne0$. Now expand the $n$-th power of $2g=tI+N$. Because $g^n=I$ and $N^2=0$,

   $$
   2^nI=t^nI+n t^{n-1}N.
   $$

   Multiplying by $N$ gives $2^nN=t^nN$, so $t^n=2^n$ and in particular $t\ne0$. What is left is
   $n t^{n-1}N=0$, which forces $p\mid n$, a contradiction. For $p=2$ the condition $\det N=0$ only
   says $t=0$. The proof then uses $g-\delta I$ in place of $N$. It has trace zero, its
   determinant is zero because $\delta^2=\delta$, and the same expansion applies to $g=\delta I+(g-\delta I)$
   ([`P.M06485 47–112`](../Edition/P/Consequences/N/NoncentralMatrixTraceFreeDeterminant.lean#L52-L117), with
   the expansion in [lines 15–43](../Edition/P/Consequences/N/NoncentralMatrixTraceFreeDeterminant.lean#L20-L48)).
2. **Over $\mathbb F_{p^2}$ the polynomial has a root.** An irreducible factor over $\mathbb F_p$ has
   degree 1 or 2, so it has a root in $\mathbb F_{p^2}$
   ([`P.M31141 11–34`](../Edition/P/Consequences/Q/QuadraticRootsInFp2.lean#L16-L39)).
   If $z$ is a root, so is $t-z$. The two are different because
   $(2z-t)^2=t^2-4\delta\ne0$
   ([`P.M17360 81–87`](../Edition/P/Consequences/S/SplitMatrixProjectiveFixedPoints.lean#L86-L92)).
3. **Each root gives one point.** A root has an eigenvector, and every eigenvalue is $z$ or $t-z$.
   If two vectors with the same eigenvalue $c$ were not proportional, then $g$ would be $cI$ and
   the discriminant would be zero
   ([`P.M17360 16–72`](../Edition/P/Consequences/S/SplitMatrixProjectiveFixedPoints.lean#L21-L77)).
   So each root has one eigenline. The lines for $z$ and $t-z$ are different, since a
   nonzero vector has only one eigenvalue
   ([`P.M17360 88–120`](../Edition/P/Consequences/S/SplitMatrixProjectiveFixedPoints.lean#L93-L125)).

For example, the matrix with rows $(0,-1)$ and $(1,0)$ has order 4 over $\mathbb F_3$. It fixes no
point over $\mathbb F_3$, where $-1$ is not a square. Over $\mathbb F_9$, with $i^2=-1$, it fixes the lines
spanned by $(1,-i)$ and $(1,i)$. The matrix with rows $(1,1)$ and $(0,1)$ has order $p$, so the
theorem does not apply. It fixes only the line spanned by $(1,0)$.

### How inertia gives a nonscalar matrix with a scalar power

The bound for $\log\operatorname{rad}D_K$ above begins with matrices attached to ramified primes.
This passage follows `frame_matrix_power_condition`
([`P.M54167 15–49`](../Edition/P/Consequences/F/FrameMatrixPowerCondition.lean#L20-L54)), which
proves two facts about them. The statement is at
[`P.M39924 115–125`](../Edition/P/Consequences/S/SerreUniformityReductionStatements.lean#L121-L131).

**The data.** Let $p\ge1000$ be prime, let $F$ be a number field of degree at most $d$, and let
$W/F$ be a non-CM elliptic curve whose $j$-invariant generates $F$ and whose image satisfies the
obstruction described above. Suppose that $p>1000\,B(60d^2)$. Here $B(n)$ is, as in the first stage, a
bound for the order of every point that generates a Galois-stable cyclic subgroup on a non-CM curve
over a number field of degree at most $n$. A *frame*
([`P.M39924 92–109`](../Edition/P/Consequences/S/SerreUniformityReductionStatements.lean#L98-L115))
includes a finite Galois extension $L/\mathbb Q$, an embedding $\iota:L\hookrightarrow\mathbb C$,
a primitive $p$-th root of unity $\zeta\in L$ and the existence of an embedding $F\hookrightarrow L$.
Each embedding $a:F\to L$ comes with the following data.

* a point $\tau_a$ of the upper half-plane whose $j$-value is $a(j(W))$, seen in $\mathbb C$;
* a matrix $J_a$ over $\mathbb F_p$ with trace zero for which $z^2+\det J_a$ has no root in
  $\mathbb F_p$;
* three functions $\xi(a,k,v)\in L$ indexed by $k\in\operatorname{Fin}3$ whose images under $\iota$
  are the normalized $\wp$-expressions at the $p$-torsion vectors $v\in\mathbb F_p^2$,
* for every $s\in\operatorname{Gal}(L/\mathbb Q)$ a matrix $S_s(a)$ over $\mathbb F_p$ satisfying
  $S_s(a)J_a=\pm J_{s\circ a}S_s(a)$, $s\zeta=\zeta^{\det S_s(a)}$ and
  $s(\xi(a,k,v))=\xi(s\circ a,k,S_s(a)v)$.
  Since $s\zeta$ still has order $p$, $\det S_s(a)\ne0$, so $S_s(a)$ is invertible
  ([`P.M22491 14–21`](../Edition/P/Consequences/F/FrameDeterminantIndependence.lean#L19-L26)):
  a zero determinant would give $s\zeta=\zeta^0=1$, hence $\zeta=1$, which has order $1$ and not $p$.
  The same relation shows that $\det S_s(a)$ is the same for every embedding $a$, because the
  powers $\zeta^e$ with $0\le e<p$ are distinct
  ([`P.M22491 23–26`](../Edition/P/Consequences/F/FrameDeterminantIndependence.lean#L28-L31)).

Fix two **different** embeddings $a,b$, and suppose that some integral matrix of positive
determinant sends $\tau_a$ to $\tau_b$ as a Möbius transformation. Since $W$ has no CM, all such
matrices are integer multiples of one matrix $X_0$
([`P.M19372 31–45`](../Edition/P/Consequences/P/PrimitiveIsogenyMatrices.lean#L37-L51)). Its
determinant $N$ satisfies $0<N\le B(60d^2)<p/1000$
([`P.M86686 15–42`](../Edition/P/Consequences/A/AffineGeneratorDeterminantBound.lean#L20-L47)), so
its reduction $Y$ modulo $p$ is invertible.

Let $w$ be a finite place of $L$. Call $s$ *inertial* at $w$ if $|sx-x|_w<1$ for every $x\in L$ with
$|x|_w\le1$. The theorem gives $YJ_a=\pm J_bY$ and an integer $M$ with $1\le M\le p^2$, chosen
before $w$ and $s$. Suppose that $w$ does not divide $6pM$, that $a(j(W))$ is integral at $w$, and
that $s$ is inertial at $w$ with $s\circ a=b$. Then

$$
R=\operatorname{adj}(Y)\,S_s(a)
$$

is **not scalar**, but $R^{6m}$ is scalar for some $1\le m\le d$.

Both steps use that the matrices $S_s(a)$ compose up to sign: for the given $p\ge 1000$ and all
$s,t\in\operatorname{Gal}(L/\mathbb Q)$ we have $S_{st}(a)=\pm S_s(t\circ a)\,S_t(a)$
([`P.M58005 16–30`](../Edition/P/Consequences/F/FrameCompositionUpToSign.lean#L21-L35)).
Put $a'=(st)\circ a=s\circ(t\circ a)$, $M=S_{st}(a)$ and $M'=S_s(t\circ a)S_t(a)$. Compute
$(st)(\xi(a,0,v))$ in two ways with the relation $s(\xi(a,k,v))=\xi(s\circ a,k,S_s(a)v)$: once for
$st$, and once for $t$ followed by $s$. This gives $\xi(a',0,Mv)=\xi(a',0,M'v)$ for every $v$. Under
$\iota$ it says that the $\wp$-expression with $k=0$, which is $c_4c_6\wp/\Delta$ for the lattice of
$\tau_{a'}$, takes the same value at $Mv$ and at $M'v$. Both determinants are nonzero, as shown
above. The proof of `frame_matrix_power_condition` gets $j(W)\ne0$ and $j(W)\ne1728$ from the
absence of CM
([`P.M54167 18–19`](../Edition/P/Consequences/F/FrameMatrixPowerCondition.lean#L23-L24)). The
$j$-value of $\tau_{a'}$ is the image of $j(W)$ under the injective map $\iota\circ a'$, so it is
not $0$ or $1728$ either
([`P.M13299 113–118`](../Edition/P/Consequences/F/FramePeriodLatticeHomothety.lean#L118-L123)).
For such $\tau$ and $p\ge7$, two invertible matrices whose $k=0$ values agree at every $v\ne0$ are
equal up to sign
([`P.M88093 55–76`](../Edition/P/Consequences/F/FrickeValuesDetermineMatricesUpToSign.lean#L60-L81)).
The lattice's $c_4$, $c_6$ and discriminant are nonzero, so equal values give equal values of
$\wp$ at the two nonzero torsion points $Mv$ and $M'v$, and therefore $Mv=\pm M'v$
([`P.M88093 47–53`](../Edition/P/Consequences/F/FrickeValuesDetermineMatricesUpToSign.lean#L52-L58)).
Since $p\ge7$, a lemma on small families of matrices makes the sign the same for all $v$
([`P.M60395 11–14`](../Edition/P/Consequences/S/SmallFamilyMatrixAgreementRigidity.lean#L16-L19)).
On $H$ we have $t\circ a=a$, so $S_{st}(a)=\pm S_s(a)S_t(a)$
([`P.M03164 243–248`](../Edition/P/Consequences/C/CompatibleGeneratorsIntertwineFrameJ.lean#L248-L253)),
and induction on $n\ge 1$ gives $S_{s^n}(a)=\pm S_s(s^{n-1}\circ a)\cdots S_s(a)$
([`P.M66429 155–166`](../Edition/P/Consequences/S/ScalarPowerOfInertiaComparison.lean#L160-L171)).

1. **The matrix $Y$ respects the trace-zero matrices up to sign**
   ([`P.M03164 220–297`](../Edition/P/Consequences/C/CompatibleGeneratorsIntertwineFrameJ.lean#L225-L302)).
   Let $H$ be the group of all $s$ fixing both $a$ and $b$. It has index at most $d^2$
   ([`P.M03164 57–69`](../Edition/P/Consequences/C/CompatibleGeneratorsIntertwineFrameJ.lean#L62-L74)).
   For $s\in H$ the matrices $S_s(b)Y$ and $YS_s(a)$ are proportional
   ([`P.M78313 42–134`](../Edition/P/Consequences/G/GaloisTransportOfCompatibleMatrices.lean#L47-L139)).
   Hence $S_s(a)$ commutes or anticommutes with $J_a$ and also with $J'=Y^{-1}J_bY$. Since
   $s\mapsto S_s(a)$ is multiplicative up to sign on $H$, commuting with one of them defines a
   subgroup of index at most 2
   ([`P.M03164 123–218`](../Edition/P/Consequences/C/CompatibleGeneratorsIntertwineFrameJ.lean#L128-L223)).
   So $S_s(a)$ commutes with both for all $s$ in a subgroup of index at most $4d^2$ in the Galois
   group. If all these $S_s(a)$ were scalar, then $p\le B(60d^2)$ would follow
   ([`P.M91751 45–78`](../Edition/P/Consequences/S/ScalarFrameSubgroupPrimeBound.lean#L50-L83)),
   against the choice of $p$.

   So some nonscalar $g$ commutes with $J_a$ and with $J'$. A matrix commuting with a nonscalar
   $2\times2$ matrix is a linear combination of that matrix and $I$. Therefore $g=xI+yJ_a$ and
   $J'=uI+vg$, which gives $J'=cI+eJ_a$. Both traces are zero and $p$ is odd, so $c=0$. The
   determinants of $J_a$ and $J'$ are equal, because the Galois group moves $a$ to $b$, and they are
   nonzero. So $e^2=1$ and $J'=\pm J_a$
   ([`P.M70547 14–52`](../Edition/P/Consequences/A/AnisotropicCentralizerSignRigidity.lean#L19-L57)).

2. **A power of $R$ is scalar**
   ([`P.M66429 82–176`](../Edition/P/Consequences/S/ScalarPowerOfInertiaComparison.lean#L87-L181)).
   There are at most $d$ embeddings of $F$ in $L$, so $s^m\circ a=a$ for some $1\le m\le d$
   ([`P.M66429 31–46`](../Edition/P/Consequences/S/ScalarPowerOfInertiaComparison.lean#L36-L51)).
   For $0\le i<m$ put $a_i=s^i\circ a$ and $T_i=S_s(a_i)$, and let $Y_i$ be the matrix playing the
   role of $Y$ for the pair $a_i,a_{i+1}$, so that $Y_0=Y$. Two products are known.
   * $Y_{m-1}\cdots Y_0$ is the reduction of an integral matrix that fixes $\tau_a$. Without CM it
     is scalar.
   * $T_{m-1}\cdots T_0$ is $\pm S_{s^m}(a)$. Here $s^m$ is inertial and fixes $a$, and the sixth
     power of such a matrix is scalar
     ([`P.M18155 146–210`](../Edition/P/Consequences/S/ScalarSixthPowerOfFrameInertia.lean#L151-L215)).
     This uses that $w$ does not divide $6p$ and that $a(j(W))$ is integral at $w$.

   Consecutive pairs satisfy $T_{i+1}Y_i=k_iY_{i+1}T_i$ for some $k_i\in\mathbb F_p$. Moving the
   $Y_i$ past the $T_i$ gives, with $A=\operatorname{adj}(T_0)Y_0$ and some $c\in\mathbb F_p$,

   $$
   c\,Y_{m-1}\cdots Y_0=T_{m-1}\cdots T_0\,A^m
   $$

   ([`P.M39681 33–66`](../Edition/P/Consequences/S/ScalarPowersOfTwistedMatrixProducts.lean#L39-L72)).
   The left side is scalar and the matrices on the right are invertible, so $A^m$ is a multiple of
   the inverse of $T_{m-1}\cdots T_0$. Hence $A^{6m}$ is scalar. Finally $AR=\det(Y)\det(T_0)I$, so
   $R^{6m}$ is scalar too
   ([`P.M39681 96–119`](../Edition/P/Consequences/S/ScalarPowersOfTwistedMatrixProducts.lean#L102-L125)).

3. **The matrix $R$ itself is not scalar**
   ([`P.M82410 118–219`](../Edition/P/Consequences/E/ExceptionalPrimesForScalarInertia.lean#L123-L224)).
   Suppose it is. Multiplying by $Y$ gives $S_s(a)=kY$ for some $k\in\mathbb F_p$. Since $w$ does
   not divide $p$, the inertial element $s$ fixes the $p$-th roots of unity, so $\det S_s(a)=1$
   ([`P.M93279 44–73`](../Edition/P/Consequences/I/InertiaFrameDeterminantOne.lean#L49-L78)) and
   $k^2N=1$ in $\mathbb F_p$. This equation determines $k$ up to sign, whatever $w$ and $s$ are. If
   it has no solution, take $M=N$. Otherwise write one solution as $u/v$ modulo $p$ with integers
   $u\ne0$, $v>0$ and $u^2,v^2\le p$
   ([`P.M06967 11–48`](../Edition/P/Consequences/S/SmallModularRationalRepresentatives.lean#L16-L53)),
   and take $M=N|u|v$. This is at most $p^2$.

   In $vS_s(a)=\pm uY$ absorb the sign into $u$. This leaves $M$ unchanged.
   The numbers $u$, $v$ and the matrix $X_0$ define two lattices containing the period lattice
   of $\tau_a$, with indices $u^2N$ and $v^2$. Since $|u|$, $v$ and $N$ are positive and less
   than $p$, we have $p\nmid u^2Nv^2$. Inertia gives congruence modulo $w$ for each of the
   three functions at every nonzero $p$-torsion vector. Together with $w\nmid 6pM$,
   integrality of $a(j(W))$ at $w$ and $24(u^2N+v^2)<p^2$, this forces the two lattices to agree
   ([`P.M02975 142–316`](../Edition/P/Consequences/L/LatticeRigidityFromTorsionCongruences.lean#L148-L322)).
   So the period lattices of $\tau_a$ and $\tau_b$ differ by a complex factor and $a(j(W))=b(j(W))$.
   As $j(W)$ generates $F$, this forces $a=b$, a contradiction
   ([`P.M82410 56–116`](../Edition/P/Consequences/E/ExceptionalPrimesForScalarInertia.lean#L61-L121)).

The exponent 6 comes from step 2, the factor $m\le d$ from the number of embeddings, and $M$ only
from step 3. When $p>6d$, both facts lead to a list of at most $6d^2+2$ invertible matrices $\psi$,
chosen before $w$ and $s$, such that under the same conditions on $w$ and $s$ some $\psi$ in the
list satisfies $\operatorname{tr}(\operatorname{adj}(S_s(a))\psi)=0$
([`P.M07236 12–77`](../Edition/P/Consequences/F/FiniteTraceWitnessesForInertia.lean#L17-L82)).

## WC · Project 08 · Keeping a logarithm of the discriminant

The hypothesis $p\nmid D$ is explicit in `Statements.SerreUniformityQuestion 67–77`. Here the main estimate for failure of SL, when $p\ge T(160)$ and $720d<p$, is the alternative

$$
h(j)\le(\log p)^{21}
\quad\text{or}\quad
R_F(j/1728)\le\frac{47}{48}h(j)+(\log p)^4
$$

(`P.M07643 22`, `P.M63409 21–24` and `P.M24807 136–142`). Put $A=T(252500\cdot2^d)$. The abc input uses $n=99$, giving slope $101/100$ and additive term $A(1+\log D)$ (`P.M71087 21–29` and `P.M31148 26–35`). The product $(101/100)(47/48)=4747/4800$ is strictly less than one. The proof handles $j/1728=0,1$ separately and obtains

$$
h(j)\le(\log p)^{21}+100A(1+\log D).
$$

Now use $p\le c(d+h(j))^\gamma$ with $c=10^{700}$ and $\gamma=120$ (`P.M22951 18–20` and `P.M10528 34–39`). The larger of $d+100A(1+\log D)$ and $(\log p)^{21}$ determines the next step. When the logarithm dominates, one must solve $p\le c2^\gamma(\log p)^{21\gamma}$. Otherwise the field term already bounds $p$ (`P.M90705 117–141`).

The preliminary threshold, including the smaller primes, is

$$
T(2170)+120d+1+
\big(c\,2^{120}(42\cdot120)^{21\cdot120}\big)^2+
c\big(2(d+100A L(D))\big)^{120}.
$$

See `P.M22951 11`, `P.M35681 15–28` and `P.M90705 184–216`. Above that threshold SL suffices for GL when $p\nmid D$ (`P.M90705 218–232`). The numerical simplification at `P.M66409 9–27` and `P.M66409 36–58` bounds the threshold by $A^{256}L(D)^{120}$. The shift by eight comes from $T(u)^{256}=T(u+8)$. `P.M78024 4` and `Statements.SerreUniformityQuestionProvedWC 8–13` pass this to the public result.

### Tracing the WC threshold, step by step

The WC argument in `P.M90705` is a proved implication from three inputs: the
height-or-radical alternative `SmallJHeightOrRadicalOfSmallImage`, a polynomial prime
bound $p\le c(d+h(j))^\gamma$ when SL fails, and the field abc inequality at
$\varepsilon=1/100$. The abc input is the definition `FieldInequalityAt`
(`P.M71087 27–29`, [lines 32–34](../Edition/P/AdditionalResults/A/AbcAndEffectiveNumberFieldVariants.lean#L32-L34)):
$h(x)\le(1+\varepsilon)R_F(x)+A(1+\log|\operatorname{disc}F|)$ for $x\ne0,1$.
At $n=99$ this is `abc_variant_hundredth` (`P.M31148 30–33`,
[lines 36–39](../Edition/P/Arithmetic/S/SerreUniformityFullImageBounds.lean#L36-L39)),
with $A_d=T(2500\cdot2^d\cdot101)=T(252500\cdot2^d)$ from `abcConstant` and the
instantiation $c=10^{700}$, $\gamma=120$ in `bound`
(`P.M31148 26–35`, [lines 32–41](../Edition/P/Arithmetic/S/SerreUniformityFullImageBounds.lean#L32-L41)).

**1. From the alternative to $h(j)\le(\log p)^{21}+100B$.**
The key private lemma `large_exceptional_prime_real_bound` assumes the three inputs
above, $720d<p$, $\neg\mathrm{SL}$, and $p$ above the huge threshold, and concludes a
real bound on $p$
([`P.M90705 85–91`](../Edition/P/Consequences/E/ExplicitExceptionalGaloisPrimeBounds.lean#L90-L96)).
Writing $B=|A|(1+\log|\operatorname{disc}F|)$, it first proves
$h(j)\le(\log p)^{21}+100B$. Two elementary private lemmas handle the normalisation
by $1728$: $h(x)\le h(x/1728)+9$ for all $x$, and $h(x)\le9$ if $x/1728\in\{0,1\}$
([`P.M90705 34–49`](../Edition/P/Consequences/E/ExplicitExceptionalGaloisPrimeBounds.lean#L39-L54)).
Now split on the alternative. In the first case there is nothing to do. In the second
case with $j/1728\in\{0,1\}$, $h(j)\le9$ is absorbed since
$2^{17}(\log p)^4\le(\log p)^{21}$ and $16\le(\log p)^4$, both from $\log p\ge2$
([`P.M90705 113–116`](../Edition/P/Consequences/E/ExplicitExceptionalGaloisPrimeBounds.lean#L118-L121)).
In the second case otherwise, abc at $x=j/1728$ gives
$h(j/1728)\le\frac{101}{100}R_F(j/1728)+A(1+\log|\operatorname{disc}F|)$; combining
with $h(j)\le h(j/1728)+9$ and $R_F(j/1728)\le\frac{47}{48}h(j)+(\log p)^4$ puts
$\frac{101}{100}\cdot\frac{47}{48}=\frac{4747}{4800}<1$ times $h(j)$ on the right,
and `linarith` rearranges, using also $A(1+\log|\operatorname{disc}F|)\le B$, to the
displayed bound ([`P.M90705 117–126`](../Edition/P/Consequences/E/ExplicitExceptionalGaloisPrimeBounds.lean#L122-L131)).

**2. Splitting on the maximum inside $p\le c(d+h(j))^\gamma$.**
The polynomial bound and step 1 give
$d+h(j)\le2\max\bigl(d+100B,(\log p)^{21}\bigr)$, hence
$p\le c\bigl(2\max(\cdot)\bigr)^\gamma$ by monotonicity. If the field term is the
maximum, this is already the second term of the conclusion. If $(\log p)^{21}$ is
the maximum, then $p\le c\,2^\gamma(\log p)^{21\gamma}$, and the private lemma
`bound_of_log_power_inequality` converts this into
$p\le\bigl(c\,2^\gamma(42\gamma)^{21\gamma}\bigr)^2$: from
$\log x\le42\gamma\,x^{1/(42\gamma)}$ one gets
$(\log x)^{21\gamma}\le(42\gamma)^{21\gamma}\sqrt x$, so $x\le K\sqrt x$ with
$K=c\,2^\gamma(42\gamma)^{21\gamma}$, whence $\sqrt x\le K$ and $x\le K^2$
([`P.M90705 51–82`](../Edition/P/Consequences/E/ExplicitExceptionalGaloisPrimeBounds.lean#L56-L87),
the $\gamma=0$ case being disposed of first). The split is
[`P.M90705 128–141`](../Edition/P/Consequences/E/ExplicitExceptionalGaloisPrimeBounds.lean#L133-L146).

**3. The five-term preliminary threshold.**
`exceptional_prime_le_explicit_bound` (`P.M90705 178–183`,
[lines 183–188](../Edition/P/Consequences/E/ExplicitExceptionalGaloisPrimeBounds.lean#L183-L188))
turns the real bound into $p\le$ `fullImageThreshold` when SL fails, assuming also
$360\le c$ and $1\le\gamma$. If $p$ is below the huge threshold then
$p<T\le$ threshold (the huge threshold is at most $T$, `P.M90705 187–189`,
[lines 192–194](../Edition/P/Consequences/E/ExplicitExceptionalGaloisPrimeBounds.lean#L192-L194)),
and if $720d\ge p$ then
$720d\le c\bigl(2(d+100A_dL(D))\bigr)^\gamma\le$ threshold, using
$720d=360\cdot2d$ and $x\le x^\gamma$
([`P.M90705 165–166`](../Edition/P/Consequences/E/ExplicitExceptionalGaloisPrimeBounds.lean#L170-L171),
[`P.M90705 190–196`](../Edition/P/Consequences/E/ExplicitExceptionalGaloisPrimeBounds.lean#L195-L201)).
Otherwise step 2 applies; the only conversion is
$1+\log D\le2+\lfloor\log_2D\rfloor=L(D)$, from $\log n\le\mathrm{Nat.log}\,2\,n+1$
(`P.M90705 151`, [line 156](../Edition/P/Consequences/E/ExplicitExceptionalGaloisPrimeBounds.lean#L156-L156)),
by monotonicity, and casting to $\mathbb N$ gives the five pieces
$T+120d+1+(c2^\gamma(42\gamma)^{21\gamma})^2+c(2(d+100A_dL(D)))^\gamma$
with $T=T(2170)$
([`P.M90705 198–216`](../Edition/P/Consequences/E/ExplicitExceptionalGaloisPrimeBounds.lean#L203-L221)).
Above this threshold SL is impossible to fail, and the public theorem then upgrades
SL to GL when $p\nmid D$ through the assumed `SLContainmentImpliesFullImage`,
deriving $20\le p$ from the threshold and contradicting $\neg\mathrm{SL}$ by step 3
([`P.M90705 218–232`](../Edition/P/Consequences/E/ExplicitExceptionalGaloisPrimeBounds.lean#L223-L237)).
As in WA, the alternative, polynomial bound and SL-to-GL implication are hypotheses
of these theorems; the abc inequality is the separate input `abc_variant_hundredth`.

**4. Collapsing five terms into $A^{256}L(D)^{120}$.**
`polynomial_sum_le_power_product` (`P.M66409 9–11`,
[lines 15–17](../Edition/P/Arithmetic/S/SimplifiedUniformityThreshold.lean#L15-L17))
proves, for $T,K,c\le A$, $120d+1\le A$, $202\le A$, $1\le L$,
$$
T+120d+1+K+c\bigl(2(d+100AL)\bigr)^{120}\le A^{256}L^{120}.
$$
Indeed $2(d+100AL)\le A^2L$ from $202\le A$, so the last term is at most
$A(A^2L)^{120}=A^{241}L^{120}$; each of $T$, $120d+1$, $K$ is also at most
$A^{241}L^{120}$, the sum is at most four times that, and
$4A^{241}L^{120}\le A^{15}\cdot A^{241}L^{120}=A^{256}L^{120}$
([`P.M66409 13–27`](../Edition/P/Arithmetic/S/SimplifiedUniformityThreshold.lean#L19-L33)).
`auxiliary_bound_le_double_exp_log` applies this with $A=T(E)$,
$L=L(D)$, using `exceptionalPrimeThreshold = T(2170)` (`P.M66409 34`,
[line 40](../Edition/P/Arithmetic/S/SimplifiedUniformityThreshold.lean#L40-L40)),
$17\le E$, $2170\le E$ and $120d+1\le E$, the two huge side conditions
$K,c\le T(17)$ remaining as hypotheses; the shift is
$T(E+8)=T(E)^{256}$ since $2^{E+8}=2^E\cdot256$
([`P.M66409 36–47`](../Edition/P/Arithmetic/S/SimplifiedUniformityThreshold.lean#L42-L53)).
Finally `bound_le_simplified_bound` instantiates $E=252500\cdot2^d$: equality
$2500\cdot2^d\cdot(99+2)=252500\cdot2^d$ identifies $A_d$,
`decide +kernel` discharges
$(10^{700}2^{120}(42\cdot120)^{2520})^2\le T(17)$ and $10^{700}\le T(17)$, and
`omega` discharges $2170\le E$ and $120d+1\le E$, giving
`bound d D ≤ T(252500·2^d + 8) · L(D)^120`, with monotonicity transferring the
full-image bound to the simplified threshold
([`P.M66409 49–58`](../Edition/P/Arithmetic/S/SimplifiedUniformityThreshold.lean#L55-L64)).

### Why WC can afford a larger coefficient

<!-- passage-translation:start -->
The two alternatives have the same first clause, $h(j)\le (\log p)^{21}$.
When this fails, the proof bounds the radical. Compare the hypotheses before
comparing the constants. Both rows assume a nonsingular curve over a number
field of degree $d$ and a prime $p\ge 2^{2^{160}}$.

| Source and name | Additional hypotheses | Upper bound for $R_F(j/1728)$ |
| --- | --- | --- |
| Project 04 [`heightOrRadicalBound`](../Edition/P/Consequences/C/CartanImageHeightBoundStatements.lean#L30-L34) (`w339591`) · `P.M07643:22–28` | $2d+1<p$ and the matrix condition below | $(23/24+1/p)h(j)+50\log p$ |
| Project 08 [`SmallJHeightOrRadicalOfSmallImage`](../Edition/P/Consequences/T/TorsionLineStabilityAndImageThresholds.lean#L27-L30) (`w212785`) · `P.M63409:21–24` | $720d<p$ and the image does not contain SL | $(47/48)h(j)+(\log p)^4$ |

In the first row, [`HasCartanNormalizerImage`](../Edition/P/Consequences/C/CartanImageHeightBoundStatements.lean#L20-L22) (`w158996`)
chooses coordinates $e$ and a trace-zero matrix $J$ with
$a^2+\det J\ne 0$ for every scalar $a$ modulo $p$ (`P.M07643:11–16`).
For each Galois element $\sigma$ there is **one sign** $s=\pm1$ such
that whenever $\sigma(e(a))=e(b)$, we have
$\sigma(e(aJ))=s\,e(bJ)$ for all row vectors $a,b$. Thus the action
commutes or anticommutes with $J$ in those coordinates.

Since $p>48$, we have $23/24+1/p<47/48$. Also $(\log p)^3\ge 50$.
Both changes give a looser numerical bound. The gain is that the second
row applies to **every failure of SL** in its prime range. Its slope still
leaves room for the abc estimate above, since $4747/4800<1$.

#### Where the extra cases enter

Project 08 [states the implication `w399979`](../Edition/P/Consequences/T/TorsionLineStabilityAndImageThresholds.lean#L32-L37)
in `P.M63409:26–31`. Its nine named premises are `w293809`, `w912795`,
`w634010`, `w033629`, `w878901`, `w017667`, `w308041`, `w697638` and
the first row `w339591`. A tenth premise bounds the denominator radical
of $j$ by $2h(j)/(p+1)+80$ for a nonsingular curve, a prime $p\ge3$
and failure of SL.

The eighth premise [`PrimeBoundOfStableTorsionLines`](../Edition/P/Consequences/T/TorsionLineStabilityAndImageThresholds.lean#L16-L20) (`w697638`)
concerns a finite extension $K/F$. For $p\ge20$ prime and a nonsingular
curve, if every Galois element fixing $K$ sends each $p$-torsion point into
its own cyclic subgroup, then $p\le12[K:F]d$. In particular, an extension
of degree at most 60 with this property is impossible when $720d<p$.

[The application in `P.M24807:127–142`](../Edition/P/Arithmetic/F/FullImageProofAssembly.lean#L133-L148)
first proves that eighth premise as `w661327`. The ten arguments in the
next call match the order above.

```lean
theorem w927069 : w212785 :=
  w593791 w580289 w526578
    w712542 w984206 w786795 w153988 w973145
    w661327 w933886.1 w083987
```

Here `w933886.1` gives the first row and `w083987` gives the denominator
estimate. The next theorem, `w903491`, uses `w927069` in the final bound.
This call shows where the estimates enter. The proof of the case analysis
itself is upstream of this passage, in `w593791`.
<!-- passage-translation:end -->

## WD · Project 07 · A direct rational estimate

`Statements.SerreUniformityQuestion 87–96` defines the rational assertion at an arbitrary threshold. Start with the integer abc bound for positive coprime $a,b$ and $a+b=c$ in `P.M71087 10–13`. Taking parameter five gives

$$
c\le 2^{T(150)}\operatorname{rad}(abc)^{7/6},
\qquad 150=12\cdot5+90.
$$

For $x=u/v\ne0,1$ in lowest terms the proof uses $u+(v-u)=v$, with signs handled in the integer estimate. The logarithm of the radical of $|u(v-u)v|$ is bounded by $R_{\mathbb Q}(x)$. Taking logarithms and using $\log 2\le1$ gives $h(x)\le(7/6)R_{\mathbb Q}(x)+T(150)$ (`P.M53374 19–26`, `P.M53374 59–85` and `P.M53374 87–90`).

The general implication at `P.M01398 42–51` uses a slope $1\le\kappa<6/5$ and additive constant $c_0\ge0$. It gives SL above

$$
\left(10^{50}d^6\,2^d D
\left(\frac{1+c_0}{1-5\kappa/6}\right)^2\right)^{640d}.
$$

The mechanism is a contradiction. Failure of SL forces a bound on $p^{1/4}$ in terms of $h(j)$ (`P.M01398 58–64`). The height estimate gives $h(j)+1\le100(1+c_0)\log p/(1-5\kappa/6)$ (`P.M94702 79–85`). `P.M15040 19–22` and `P.M15040 149–162` show these cannot both hold above the threshold.

With $d=D=1$, $\kappa=7/6$, $c_0=T(150)$, the threshold is at most $T(150)^{1920}\le T(161)$ since $1920\le2^{11}$. Every prime is coprime to the discriminant of $\mathbb Q$, so the full-image implication applies (`P.M35681 26–28` and `P.M53374 92–120`). The same internal result has a second conclusion comparing two curves. `P.M10056 6–14` takes the first for this question, and `Statements.SerreUniformityQuestionProvedWD 8–13` transports it to the stated bound.

### Tracing the WD rational estimate, step by step

**1. From integer abc to $h(x)\le\frac76R_{\mathbb Q}(x)+T(150)$.** Integer abc at $\varepsilon,K$ says $0<a$, $0<b$, $\gcd(a,b)=1$, $a+b=c\Rightarrow c\le
K\operatorname{rad}(abc)^{1+\varepsilon}$ (`P.M71087 12–13`, [lines 17–18](../Edition/P/AdditionalResults/A/AbcAndEffectiveNumberFieldVariants.lean#L17-L18)). For $x\in\mathbb Q$, $x\ne0,1$, rad is first compared with $R_{\mathbb Q}$:
$\log\operatorname{rad}(|x.\mathrm{num}(x.\mathrm{den}-x.\mathrm{num})x.\mathrm{den}|) \le R_{\mathbb Q}(x)$ (`P.M53374 19–26`, [lines 24–31](../Edition/P/Arithmetic/R/RationalSerreUniformityThreshold.lean#L24-L31)); in the proof each prime
factor gives a place where $x$ or $x-1$ is a non-unit, via $((x.\mathrm{num}(x.\mathrm{den}-x.\mathrm{num})x.\mathrm{den}:\mathbb Z):\mathbb Q)
=-(x(x-1)x.\mathrm{den}^3)$ (`P.M53374 41–47`, [lines 46–52](../Edition/P/Arithmetic/R/RationalSerreUniformityThreshold.lean#L46-L52)). Then `rational_abc_of_natural_inequality` allows signs: it feeds the integers $x.\mathrm{num}$,
$x.\mathrm{den}-x.\mathrm{num}$, $x.\mathrm{den}$, all nonzero with $x.\mathrm{num}+(x.\mathrm{den}-x.\mathrm{num})=x.\mathrm{den}$, into the signed form of abc, and
$\gcd(x.\mathrm{num},x.\mathrm{den}-x.\mathrm{num})=1$ from $\gcd(x.\mathrm{num},x.\mathrm{den})=1$ removes the gcd factor ([`P.M53374 59–70`](../Edition/P/Arithmetic/R/RationalSerreUniformityThreshold.lean#L64-L75)). Taking logarithms turns
$2^A\operatorname{rad}^{1+\varepsilon}$ into $A\log2+(1+\varepsilon)\log\operatorname{rad}$; $\log2\le1$, $h(x)=\log\max(|x.\mathrm{num}|,x.\mathrm{den})$ over
$\mathbb Q$, and the rad bound give $h(x)\le(1+\varepsilon)R_{\mathbb Q}(x)+A$ ([`P.M53374 71–85`](../Edition/P/Arithmetic/R/RationalSerreUniformityThreshold.lean#L76-L90)). At parameter $n=5$, integer abc holds with $\varepsilon=1/6$ and
$K=2^{T(150)}$ since $12\cdot5+90=150$ ([`P.M53374 87–90`](../Edition/P/Arithmetic/R/RationalSerreUniformityThreshold.lean#L92-L95)); that is $A=T(150)$ in the previous paragraph, hence $\kappa=7/6$, $c_0=T(150)$.

**2. The general contradiction above the explicit threshold.** For a field of degree $d$ and $D=|\operatorname{disc}F|$, the threshold is
$(10^{50}d^62^dD((1+c_0)/(1-5\kappa/6))^2)^{640d}$, and the target statement is SL above it, assuming $h(x)\le\kappa R_F(x)+c_0$ (`P.M01398 42–51`, [lines 47–56](../Edition/P/Consequences/G/GaloisImageAndModularApproximationBounds.lean#L47-L56)). Failure
of SL is assumed to give the fourth-root bound $p^{1/4}\le10^{40}d\,(10^{12}d^72^d144^{2d}D^8(h+1)^2)^{4d}(h+\log^3p)$ with $h$ denoting $h(j)$ (`P.M01398 58–64`,
[lines 63–69](../Edition/P/Consequences/G/GaloisImageAndModularApproximationBounds.lean#L63-L69)): this is a definition, i.e. one of the hypothesis packages. The height side is also a package (`P.M94702 79–85`, [lines 85–91](../Edition/P/Consequences/T/TruncatedJPrimeBoundsFromThousand.lean#L85-L91)): from $1\le\kappa<6/5$, $0\le c_0$,
the height-radical bound, $10^{40}(\log^3p+1)\le (1-5\kappa/6)p^{1/4}$ and $p^{1/4}\sum_{M=\lceil8/(1-5\kappa/6)\rceil}\le10^{36}(h+\log^3p)$ it concludes
$h+1\le100(1+c_0)\log p/(1-5\kappa/6)$. The truncated prime-sum inequality is supplied, for $\Delta\ne0$, non-CM at an embedding $\sigma$, prime $p$ with $1000\le p$, $1\le M$,
$M^2\le p$ and $\neg\mathrm{SL}$, by `ExceptionalJPrimeSumBound` (`P.M94702 68–73`, [lines 74–79](../Edition/P/Consequences/T/TruncatedJPrimeBoundsFromThousand.lean#L74-L79)). The proof of `JHeightFromTruncatedPrimeSum` is given in `P.M15040 43–82` from the assumed
`JHeightBoundOfSmallExceptionalPlaces`, splitting $j\in\{0,1728\}$ from the rest ([lines 48–87](../Edition/P/Consequences/S/SingleAndPairedJHeightEstimatesPart2.lean#L48-L87)). In `large_prime_quarter_pow_gt_bound` the proof compares the two bounds. If the threshold is below $p$ and
$h+1\le200(1+c_0)\log p/(1-5\kappa/6)$, the fourth-root bound is false ([`P.M15040 19–22`](../Edition/P/Consequences/S/SingleAndPairedJHeightEstimatesPart2.lean#L24-L27)); its proof assumes the bound, extracts $1\le\log p$ from the
threshold, bounds the threshold base below by $10^{50}d$ (using $d\le d^6$, $1\le2^d$, $D\ge1$ and $((1+c_0)/(1-5\kappa/6))^2\ge1$), and finishes with the two power
bounds and `linarith` ([`P.M15040 23–41`](../Edition/P/Consequences/S/SingleAndPairedJHeightEstimatesPart2.lean#L28-L46)). [`combine_single_jHeight_estimates`](../Edition/P/Consequences/S/SingleAndPairedJHeightEstimatesPart2.lean#L154-L167) (statement `CombineSingleJHeightEstimates`, `P.M94702 87–88`, [lines 93–94](../Edition/P/Consequences/T/TruncatedJPrimeBoundsFromThousand.lean#L93-L94)) assembles the packages: assuming $\neg\mathrm{SL}$, the threshold
gives $1000\le p$, $M^2\le p$ and the growth inequality; the height package plus the prime-sum bound give $h+1\le100(\cdots)$, weakened to $200(\cdots)$; the
fourth-root package then contradicts the previous lemma, proving SL ([`P.M15040 149–162`](../Edition/P/Consequences/S/SingleAndPairedJHeightEstimatesPart2.lean#L154-L167)).

**3. Evaluating at $d=D=1$.** `rational_threshold_le_double_exp` proves, for $8\le k$ and $k+11=l$, that the threshold at $\mathbb Q$ with $\kappa=7/6$ and
$c_0=T(k)$ is at most $T(l)$: first $T(k)^{1920}\le T(l)$ since $1920\le2^{11}$ and $2^{k+11}=2^k\cdot2^{11}$ in the exponent, via `pow_mul`/`pow_add` ([`P.M53374 92–98`](../Edition/P/Arithmetic/R/RationalSerreUniformityThreshold.lean#L97-L103));
then the atypical-cover bound at $d=D=1$, $A=T(k)$ (both side conditions from $2^{2^8}\le T(k)$), rewritten with $\log1=0$, $\operatorname{disc}\mathbb Q=1$ and
$1+1/(5+1)=7/6$, gives threshold $\le T(k)^{1920\cdot1}$ ([`P.M53374 100–105`](../Edition/P/Arithmetic/R/RationalSerreUniformityThreshold.lean#L105-L110)). At $k=150$, $l=161$, `rational_uniformity_and_curve_relation` combines the rational abc bound of
step 1 with this threshold bound: SL comes from the large-prime reduction above the threshold, and GL from SL since $20\le p$ and $p\nmid\operatorname{disc}\mathbb
Q=1$ (a prime cannot divide $1$) ([`P.M53374 107–120`](../Edition/P/Arithmetic/R/RationalSerreUniformityThreshold.lean#L112-L125)). The first component is `RationalFullImageBound (2^2^161)`, i.e. $T(161)$ ([`P.M53374 122–123`](../Edition/P/Arithmetic/R/RationalSerreUniformityThreshold.lean#L127-L128)). So over $\mathbb Q$ the
height-radical input is proved from integer abc, while the general implication of step 2 remains conditional on its three named packages, which enter the final
application through the large-prime reduction, given the rational abc bound explicitly.

For a first pass through the four proofs, the following modules occur respectively in parts 7, 5, 9 and 8 of the [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html). The [source inventory](../CONTRIBUTING.md#trace-the-mathematics) locates the original files.

```sh
python3 scripts/inventory.py --copies project-06 P.M44732
python3 scripts/inventory.py --copies project-04 P.M20755
python3 scripts/inventory.py --copies project-08 P.M66409
python3 scripts/inventory.py --copies project-07 P.M53374
```
