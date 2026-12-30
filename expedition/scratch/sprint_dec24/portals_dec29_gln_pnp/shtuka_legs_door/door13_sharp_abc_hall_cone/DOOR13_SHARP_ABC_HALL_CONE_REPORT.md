# Door 13 | Effective rational ABC, Hall gaps and one-digit rigidity

| Question | Verdict | Law 4 scope |
|---|---|---|
| Pointwise minimum for #199, #201, #214, #268 and #301 | **PROVED** | `source_minimal` covers the named explicit formulas at their own indices. `index_minimum` covers the enlarged certificate family and all stronger indices. |
| Can the quadratic 59 be lowered by varying the two-coordinate count parameters? | **PROVED** optimal at 59 | `plain_optimal` gives the lower bound for all natural parameters in `PlainCert`, with no search cap. The positive ABC application at 59 uses #301 at \(n=0\) only. |
| Integer tower below Door 7 and the displayed `gln` bound | **PROVED** | Strict for every \(n\). Seven fewer levels at the same tower argument. The multiplicative ratio is exact. |
| Effective ABC and both Hall signs | **PROVED** | Lean 4.33.1 proves the arithmetic implication under explicit inputs. Lean 4.36.0 discharges them on the sharp import path, including computability, the real inequality and arbitrary integral \(y\). |
| Direct substitution of Door 8A's \(16/7\) gain | **OBSTRUCTION** | Different inputs to the proof. The proposed reduction fails the actual degree condition already at \(n=4\). |
| Does the signed law force full energy for every one-digit variable? | **FALSIFIED** | One coordinate and one nonzero digit suffice. Energy can fall from 1 to 0. The best universal upper factor is 1 and the best lower factor is 0. |
| Does a full-norm limit lift without loss? | **PROVED** | The existing full-norm theorem applies. The new equivalence and loss identity isolate the two stages. Conditional projection of a full-energy digit is a separate operation. |

**Main result.** Write \(E_*(n)\) for the integer minimum below. For every \(n>0\) it saves at least **seven units of the inner exponent** relative to the minimum of the listed explicit source bounds at \(n\). At zero it retains 59. In particular \(E_*(4)=95\), against 109 from the listed formulas and 130 from Door 7. For every \(k\ge0\), the ABC input at \(n=k+4\) gives
\[
  \boxed{\ \max(x^3,y^2)^k\gcd(x^3,y^2)^6
    \le K_*(k+4)^{6(k+5)}\,|x^3-y^2|^{6(k+6)}\ }
\]
for positive natural \(x,y\) with nonzero gap. The gcd factor allows noncoprime pairs.

The two standalone targets are [SharpEffectiveABCHall.lean](SharpEffectiveABCHall.lean) and [SharpEffectiveABCHallAndCone.lean](SharpEffectiveABCHallAndCone.lean). The latter contains the former plus [Cone.lean](Cone.lean). [SharpApplication.lean](integration/SharpApplication.lean), [Computability.lean](integration/Computability.lean), [RealHall.lean](integration/RealHall.lean) and [Digit.lean](integration/Digit.lean) instantiate the abstract statements against the local mathematical libraries.

## 1. Domain and price of a certificate

Let \(m=n+1\), \(n\in\mathbb N\), and \(R=\operatorname{rad}(abc)\), for positive coprime \(a,b\) and \(a+b=c\). All the ABC exponents \(E\) in this section buy
\[
  \log c \le (1+1/m)\log R+2^{2^E},
  \qquad c\le \exp(2^{2^E})R^{1+1/m}.
\]
Use \(L(x)=\lfloor\log_2 x\rfloor\), \(B=\lfloor23n/2\rfloor+84\) and \(P=\lfloor11799n/1600\rfloor+3L(n+2)+74\).

| Source | Explicit \(E\) | Validity |
|---|---|---|
| #199 | \(B\) | every \(n\) |
| #201 Step16 | \(\min(B-2,\lfloor91n/8\rfloor+84)\) | every \(n\) |
| #201 Step32 | \(\min(B-2,\lfloor181n/16\rfloor+362)\) | every \(n\) |
| #214 Gibbs | \(2d+L((d+23)(d+3))+69\), \(d=\lceil(24466(n+2)-16000)/6400\rceil\) | every \(n\) |
| #214 lines | \(\lfloor153n/20\rfloor+120,\ 8n+100\) | every \(n\) |
| #214 steps | \(\lfloor a_sn/s\rfloor+b_s\) as below | every \(n\), integer \(s\ge1\) |
| #268 projective | \(P\) | every \(n\) |
| #268 lines | \(\lfloor59n/8\rfloor+108,\ \lfloor37n/5\rfloor+92,\ \lfloor15n/2\rfloor+85\) | every \(n\) |
| #268 point estimates | \(68,77,94,110,157,187,383,390\) | respectively \(n=0,1,3,5,11,15,41,42\) |
| #301 Tuned | \(75,87,99,111,123,135,147,158,170,182,193,205,216\) | \(n=0,\ldots,12\), then \(B\) |
| #301 PlainCount | \(59\) | **only \(n=0\)** |

Here
\[
 a_s=2\left\lceil24466s/6400\right\rceil+2,\qquad
 b_s=2\left\lceil24466(s+2)/6400\right\rceil+2L(4s+30)+71 .
\]
The existential \(12233/1600+\eta\) theorem in #214 chooses \(s\) and uses \(b_s\), then enlarges the slope. Its proof supplies no extra smaller offset. Both #201 formulas hold from zero. The uniform **strict comparison** Step32 < Step16 starts at 4462. At 4461 they tie at 50827, and at 4451 Step32 already wins by one. `step32_switch` and `switch_is_sharp` check this rounding issue.

The pointwise minimum \(S(n)\) of this table equals \(P\) except at the eight point indices in the table, where it takes the listed point values with **59 replacing 68** at zero. This is an all-index theorem, including the unbounded step parameter. `Published` records the valid domains. `source_minimal` proves membership and minimality. The proof uses dyadic bounds for the three #268 lines, separate rounding cases, and exact comparisons with every branch. It does not assume \(S\) is monotone. For instance \(S(14)=189\) and \(S(15)=187\).

**Cutoff separation.** In #154 the expression \(12j+59\) controls a cutoff, with \(j\ge2\) and exponent \(1+1/(j-1)\). Thus \(j=n+2\). The verifier checks a separate arithmetic envelope at \(j=10\), between \(2^{178}\) and \(2^{179}\) on the \(\log_2 B_j\) scale. This intercept supplies no `Published` constructor or Hall input.

## 2. Optimizing the sharp projective route

The new bound uses the #268 projective proof with the #199 Witt range. [prepare.py](integration/prepare.py) constructs `SharpProjective` through `projective_abc_of_Bexp` from the pinned #268 source. It switches the two stock imports to `AbcImproved.Vanishing` and `AbcImproved.Rational`, renames the enclosing namespace and replaces degree \(2^{35}\) and interpolant exponent \(2^{13}\) by \(211815584\) and \(6464\). Lean rechecks the proof on those imports. The discrete Gumbel count is unchanged. The original stock proof compiles separately. The proof generator preserves the original introduction, which also describes later corollaries outside the extracted portion.

Put \(t=n+2\). For every integer \(\ell\ge6\) such that \(g>0\), set
\[
\begin{aligned}
 M&=2^\ell,& D&=3200\ell+6900,&g&=D-11799t,\\
 r&=\max(2,\lceil8Dt/g\rceil),&
 A&=\left\lceil(20(r+M)+1)r/D\right\rceil,\\
 b&=\left\lceil\log_2\!\big(2(M+1)A(2D+11799)+2\big)\right\rceil,\\
 C&=211815584\cdot25(15r+18)(M+1)\big(1+(M+2)b\big),\\
 e_n(\ell)&=\lceil\log_2 C\rceil .
\end{aligned}
\]
Then the **exact computable exponent** is
\[
 O(n)=\min_{\ell\ge6,\ g>0} e_n(\ell),\qquad
 E_*(n)=
 \begin{cases}59&n=0,\\ O(n)&n>0.\end{cases}
\]
`zero_price` checks \(O(0)=61\). This minimum admits a finite executable implementation even though its specification quantifies over unbounded parameters.

1. For fixed \(\ell\), the slope inequality is \(8Dt\le rg\). Increasing \(r\) increases the required base and cost. Increasing \(b\) increases the cost. `price_optimal` proves feasibility and minimality via the two ceilings and `bitCeil`.
2. Set \(q=L(t)+1\), \(\ell_0=\lfloor11799t/3200\rfloor\), \(r_0=2^{2q+6}\), \(b_0=2\ell_0+3q+35\). The slack \(g\ge3701\) suffices. `coarse_base` and `coarse_cost` bound the cost by \(2^{2\ell_0+3q+49}\). Hence `cap_achieved` supplies a witness at \(U(n)=P(n)-7\).
3. The cost exceeds \(2^\ell\). Initialize with \(U(n)\), then scan \(0\le\ell<U(n)\) and skip inadmissible depths. No omitted depth can improve the result. `optimum_spec` proves attainment and optimality.
4. The eight #268 point witnesses allow a seven-unit saving too. `gain` proves \(E_*(n)+7\le S(n)\) for all positive \(n\). `stock_window` puts the optimized stock degree bound in \([O(n)+7,O(n)+8]\), since \(2^7\cdot211815584\le2^{35}<2^8\cdot211815584\).
5. `cert_down` proves that a feasible projective witness at \(j\ge n\) remains feasible at \(n\). `sharp_mono` and `index_minimum` therefore include **all stronger indices** for the listed formulas and both projective families. `every_endpoint` supplies the corresponding real and integer ABC statements.

| \(n\) | \(B\) | \(S\) | Optimized stock | \(E_*\) | Sharp projective \((\ell,r,b)\) |
|---:|---:|---:|---:|---:|---|
| 0 | 84 | 59 | 68 | 59 | \((6,167,28)\) gives 61, bypassed by PlainCount |
| 1 | 95 | 77 | 77 | 70 | \((10,267,35)\) |
| 4 | 130 | 109 | 102 | 95 | \((21,1076,59)\) |
| 5 | 141 | 110 | 110 | 103 | \((24,4235,67)\) |
| 11 | 210 | 157 | 157 | 150 | \((46,22478,113)\) |
| 15 | 256 | 187 | 187 | 180 | \((61,18119,143)\) |
| 41 | 555 | 383 | 383 | 376 | \((157,90170,337)\) |
| 42 | 567 | 390 | 390 | 383 | \((161,62425,345)\) |

The stock samples and parameter tuples are from the independent [integer replay](r4-default.txt). The theorem specifies the optimum of the named explicit endpoints and `projective_abc_of_Bexp` conditions. The more general `projective_abc_of_params` allows an independent \(Y\) subject to elimination inequalities. Global optimization of that formulation, all possible ABC arguments or every integer rounding of the real exponential is outside this claim.

### A sharp lower bound for the two-coordinate branch

For the form with parameters \(d,j\), the coefficient of \(p\) in the unknown count is
\[
  I+T=\sum_{i=0}^d(j+i)+\sum_{s\ge1}\max(j-2s,0).
\]
Two centres cost \(d(d+1)p\) conditions. Leading-term feasibility at unbounded primes requires \(d(d+1)\le I+T\). Since \(4T\le j^2\), this forces \(2d(d+1)\le4j(d+1)+j^2\), hence \(4d\le9j\). The latter follows because \(4(4/9)+(4/9)^2=160/81<2\). The certificate requires
\[
  2(rj+48(d+j)+2)\le rd,\qquad 64(r+1+d+j)\le 2^b .
\]
Consequently \(r\ge1248\) and \(b\ge17\), so the cost is at least
\(17\cdot9\cdot211815584\cdot25\cdot160\cdot1248\cdot2
=323559318970368000>2^{58}\).

`plain_optimal` proves the lower bound for **every** tuple satisfying these arithmetic constraints and exhibits \((24,11,1682,17,59)\). Its exact unknown count is \(600p+30\) against \(600p\) conditions. The cost \(436079146240512000\) lies strictly between \(2^{58}\) and \(2^{59}\). #301 supplies the positive analytic theorem at this tuple. The source discusses a finite \(d<400\) check. The Lean lower bound removes the cap for this counting family.

## 3. Explicit integer witness and exact tower comparison

Take
\[
 b_E=185\,2^{\,2^E-7},\qquad I(E)=2^{b_E},\qquad \boxed{K_*(n)=I(E_*(n)).}
\]
Exponentiation associates to the right. Here \(E_*(n)\ge n+27\). The identity \(128\cdot 2^{2^E-7}=2^{2^E}\) and \(\exp(128)\le 2^{185}\) justify the rounding. The verifier brackets \(\exp(1)\) by a factorial series and a geometric tail, giving \(2^{184}<\exp(128)<2^{185}\). Thus 185 is the least integer bit budget per block of 128. `K_minimal` uses this common rounding. `K_rec` and `threshold_rec` prove primitive recursiveness. These numbers are defined symbolically. Printing their expanded values is unnecessary.

For positive \(a,b\), coprime and summing to \(c\), `Door13.NatAt m B` requires \(c^m\le B^m u^{m+1}\) for every \(u,j>0\) with \(abc\mid u^j\). This is equivalent to Door 2's `AbcAt m (B^m)`. In one direction \(u=R\) works with \(j=abc\), and in the other \(R\mid u\). `support_iff` proves the equivalence. `sharp_real` gives `gln`'s real `NatAt` at \(1/(n+1)\), `effective_Q` provides `AbcQEff`, and `displayed_valid` recovers `AbcQTower`. The target declarations match the source blocks byte for byte.

Write \(z=2^{15}(n+2)\), \(T_0(z)=z\) and \(T_{h+1}(z)=2^{T_h(z)}\). For every \(n\),
\[
 K_*(n)<I(B(n))<3^{\,2^{\,2^{B(n)}}},\qquad
 T_2(z)<K_*(n)<T_3(z)<T_{10}(z).
\]
`K_below_old` uses \(2^{185}<3^{128}\). `exact_height` bounds \(b_E\) strictly between \(2^{2^E}\) and \(2^{2^E+1}\), with \(z\le2^E\) and \(E<z\). At this **fixed** top argument the least integer tower height that dominates the witness is exactly 3. This reduces the displayed height by 7, a height ratio of \(10/3\). For the numerical ratio, define \(s(n)=T_9(z)-b_{E_*(n)}>0\). Then
\[
 \frac{T_{10}(z)}{K_*(n)}=2^{s(n)},\qquad
 \frac{H_{\rm displayed}(k)}{H_*(k)}
 =2^{6(k+5)s(k+4)},\qquad H_*(k)=K_*(k+4)^{6(k+5)} .
\]
`exact_factor` and `hall_factor` prove the equivalent multiplication identities over naturals. The comparison is with the displayed bound in `AbcConjecture/NumberFields/Statement/Explicit.lean`, line 12. No numerical ordering of \(K_*\) against the internal `K0` is needed or claimed.

## 4. The Hall implication at \(n=k+4\)

Put \(m=k+5\), \(K=K_*(k+4)\), \(c=\max(x^3,y^2)\), \(a=\min(x^3,y^2)\), \(d=c-a>0\), \(g=\gcd(a,d)=\gcd(x^3,y^2)\). Divide \(a+d=c\) through by \(g\). The product of the three reduced terms divides \((xy(d/g))^3\), so `scaled_gap` and `hall_step` give \(c^m g\le K^m(xyd)^{m+1}\). Raise to the sixth power and use \((xy)^6\le c^5\). Cancellation leaves \(6m-5(m+1)=k\), giving the boxed inequality for both signs.

`doorTwo_premise` produces precisely `DoorTwo.AbcAt (k+5) (K (k+4)^(k+5))`. `doorTwo_both` calls the original `DoorTwo.hallGap` on coprime inputs. `hall_all` uses the stronger gcd argument. Define the strict threshold
\[
  \boxed{X_0(k)=K_*(k+4)^{2(k+5)}} .
\]
Taking cube roots gives \(x^k\le X_0(k)d^{2(k+6)}\). For \(k\ge1,\ x>X_0(k)\) this yields \(x^{k-1}<d^{2(k+6)}\). Equivalently an inclusive integer threshold is \(X_0(k)+1\). `hall_all_indices` proves minimality of both \(H_*\) and \(X_0\) for this reduction and common rounding over the specified domains. It gives no lower bound on the true least exceptional cutoff for Hall.

For every real \(\varepsilon>0\), \(k=\lceil7/(2\varepsilon)\rceil+1\) suffices. More generally it suffices that \(k\ge1\) and \(7\le2(k+6)\varepsilon\), since \((k-1)/(2(k+6))=1/2-7/(2(k+6))\). `hall_epsilon` and `hall_forall` prove
\[
 \forall x>X_0(k),\ \forall y\in\mathbb Z,\quad
 x^3\ne y^2\Longrightarrow x^{1/2-\varepsilon}<|x^3-y^2|.
\]
Here \(x\) is natural. The proof uses \(|y|\) and handles \(y=0\) separately. The integer parameterization supplies the computation, without assuming exact real ceiling is computable for arbitrary real inputs.

**Assumption audit.** In pure `Init`, `effective` takes `ProjectiveInput` (every feasible sharp certificate implies its integer ABC statement) and `PlainInput` (quadratic ABC at \(I(59)\)). `hall_both` and `hall_threshold` take only `ProjectiveInput` because \(k+4>0\). These are explicit proposition arguments. [SharpApplication](integration/SharpApplication.lean) proves both using the recompiled projective and PlainCount proofs, and invokes the identical arithmetic source. The resulting library theorems have no ABC hypothesis. The analytic target compiles against Lean 4.36.0 because the pinned mathematical libraries use that toolchain. The analytic ABC proof has not been ported into `Init`.

## 5. Where the tariff stops

Door 8A `SharpTariffAndSaturation.lean` lines 449–452 proves a SWAP comparison with lower price \(2\gamma^3\ell\rho^2/63\), where \(\ell\) represents \(\log 2\). The previous denominators are 72 and 36. The overall coefficient gain is \(72/(63/2)=16/7\). The consumer `GaussianModel/Foundations/CostComplexityMeasures/SupportingFunctionalsPrice/Main.lean` lines 68–112 builds an **existential lower price** in `swapArrayLowerBound_of_claim`.

Two different numerical dependencies matter here.

* In `gln`'s displayed proof, `NumberFields/Plan/Final.lean` lines 10–12 builds \(B_0\) from `calcF` and the dictionary bound, then \(A_0\) from `AOf` and \(K_0(n)=3^{A_0(1,n)}\). See `UniformInequality/ExplicitBounds.lean` lines 10–14. `Effective/TowerBound.lean` lines 108 and 143–156 uses \(\ell_N=8800\cdot2^d(n+2)\), `below_A0`, and the degree-one specialization to obtain height 10. No SWAP coefficient enters these operators.
* In the rational projective proof, write \(N=(s+3)^2aw\) for chain parameter \(s\), width \(a\) and Witt length \(w\). `GaussianModel/AbcAndZeta/WittVanishing/VanishingRange.lean` lines 42 and 73–80 demands \(Y^{2^{35}N}(1+\log[F:\mathbb Q])^{2^{30}w^2}\le H\) and an interpolant bound with exponent \(2^{13}N\). Over \(\mathbb Q\) the rank factor is 1. The #199 `Range.lean` lines 109–118 and 174–200 use \(3232=101\cdot32\), \(211815584=3232+101\cdot2^{21}\), \(6464=2\cdot3232\). The projective specialization has \(N=25(15r+18)(M+1)\) and \(Y=2\,\mathrm{base}^{M+2}\). This yields exactly the \(C\) of Section 2.

**Arithmetic obstruction.** At \(n=4\), \((\ell,r,b)=(21,1076,59)\) has \(C=22202300493830942919350164800>2^{94}\). Multiplying by \(7/16\) would give \(9713506466051037527215697100\le2^{93}\). `tariff_obstruction` proves there is no \(E\le94\) among the listed or sharp projective certificates at that index, even after optimizing the parameters. A new theorem changing the range hypotheses would be needed to justify that transfer. The obstruction concerns this proof interface.

[Import audit](integration/dependencies.txt) found 2,535 local project headers reachable from `NumberFields.Effective.Main` and 981 from `Effective.TowerBound`, both closed and entirely in `AbcConjecture`. The separate Gaussian slices have 97 and 60 unresolved headers respectively. The argument above uses the actual numerical premises. It does not infer global independence from those incomplete slices.

## 6. What one digit preserves

Let \(x,y,z\) be cone points, \(w=y\mathbin{\dot+}z\) and
\(\delta=\langle x,w\rangle-\langle x,y\rangle-\langle x,z\rangle\).
The signed law is
\[
  \delta\ge0,\qquad d(x,w)^2+2\delta
   =d(x,y)^2+\|z\|^2-2(\langle x,z\rangle-\langle y,z\rangle).
\]
It follows by expanding the squared distances, using the cone-sum norm and superadditivity. Replacing \(d(x,y)^2\) by the Haar distance requires more information. Door 7's `DoorSeven.port191` in [NativeCone.lean](../door7_cross_repo_convergence/checks/NativeCone.lean) isolates the algebra. The original #191 `UniversalCurvatureRigidity.lean` lines 33–43 explicitly assumes `X.HasFullNorm a V`, \(b,c\le a\). Its `height_rigidity`, lines 214–217, also uses a uniform \(Z\) determining \(V\), positive entropy and a nonnegative Lipschitz constant.

**A genuine filtration example.** In [Digit.lean](integration/Digit.lean) take a single coordinate indexed by `Unit` with `DigitWeight.low 1 1`. This is the first digit with band \(\mu\) on \((1/2,3/2]\), and no other digits. Its energy is
\[
  P=\int_{1/2}^{3/2}\mu^2\,d\mu/\mu=1.
\]
Take \(V\equiv0\). A constant variable is independent of itself, so a centered point depending on it is orthogonal to itself. Thus \(R=\|\operatorname{digitPoint}(a,V)\|^2=0\). `realConeWitness` gives existence of the cone and counterexample over \(\mathbb Q\), avoiding a vacuous universal statement. With no active digits the input and output vanish (`zeroDigits`). This is minimal by number of nonzero digits. It uses one observed value.

For the same profile, `endpoints` obtains a full-norm \(W\) from `eventually_hasFullNorm` and existence of an independent realization. It attains \(R=P=1\). `oneSharp` proves that \(R\le cP\) for every finite-site variable on this profile iff \(c\ge1\). The upper bound for all compact profiles follows from the two contraction inequalities. Nonnegativity and the zero example give sharp lower factor 0. These endpoints also give norm factors 0 and 1 after taking square roots. Pointwise strict loss is possible, and a uniform strict contraction factor is impossible.

**Locate the loss before interpreting the counterexample.** Write \(\tau\) for `limitDigitFiltration` and \(\zeta\) for its nearest lift `digitPoint`. The proved identity `losses` is
\[
 P-\|\zeta\|^2
 =\underbrace{P-\|\tau\|^2}_{\text{profile to limit}}
  +\underbrace{d(\tau,\operatorname{reduce}\zeta)^2}_{\text{nearest lift}}.
\]
For the zero example `zeroLimit` proves \(\tau=0\). The first loss is 1 and the second is 0. This example does **not** establish strict loss from a nonzero limit to its nearest lift. For compact support and finite dependence, `exactCriterion` proves
\[
  \|\zeta\|^2=P\quad\Longleftrightarrow\quad X.\mathrm{HasFullNorm}(a,V).
\]
At zero tolerance the right side requires the limit to have full energy. Under it, `HasFullNorm.reduce_digitPoint` gives \(\operatorname{reduce}\zeta=\tau\), and all dominated digit pairings are preserved. This settles the full-norm case of the nearest lift. Whether some non-full nonzero limit suffers a further strict loss is outside this counterexample.

**A single conditional projection can destroy a full-energy digit.** `conditional_extremes` uses the very same full-energy \(W\) above. For \(u=\operatorname{digitPoint}(a,W)\), \(\|u\|^2=1\), yet \(P_{\rm const}u=0\) and \(P_Wu=u\). Both are instances of the library's `condProj`. Independence gives the first equality and dependence gives the second. This is a strict projection loss with nonzero input.

**Pure rational controls.** In `Door13.Digit`, a binary observation either distinguishes both outcomes or averages them. For a pair \(x,y\), the energy loss is respectively zero or \((x-y)^2/4\). `observation_extremes` proves that universal lower and upper factors \(l,h\) work exactly when \(l\le0\) and \(h\ge1\). The centered pair \((-1,1)\) witnesses both endpoints. In `Door13.Cone` the rational tripod pairs equal-ray radii by \(rs\) and distinct rays by \(-rs\). Addition on distinct rays cancels their common radius. `tripod_law` holds for arbitrary nonnegative rational radii. On the three unit rays the all-ones Gram value is \(3-6=-3\) and the defect for the three distinct rays is 2. The nearest projection onto ray 0 fixes its unit and kills ray 1's unit. `nearest`, `projection_loss`, `nonexpansive` and `tripod_best` prove the claims. This rational computation concerns the explicit operations. The complete real tripod and the filtration example are checked separately.

**Dependencies.** The #191 replay imports the original Sernau cone and passes through `New/Lift/DigitPoint/Basic.lean` lines 69, 175–181, 248, `DigitFiltration.lean` line 328, `FullNorm/Main.lean` line 476 and `FullNorm/Rules.lean` lines 71–82. The corresponding `gln` lift files give `Basic.lean` line 241, `FullNorm/Main.lean` line 293 and `FullNorm/Rules.lean` lines 92–98. The #203 path rebuilds `CatZeroCone`, `BookPath`, `BookMetric`, `BookSupport` and `Book` separately. `Book.cone` realizes the specified cone laws. Those laws alone do not imply a general CAT(0) equivalence or height rigidity. The audited local project closures contain 636 modules for #191, 637 for the digit application and 5 for #203, excluding Lean and external library packages.

## 7. Reproduction and audit

Run from this directory. The first command verifies the recorded artifacts. The next two are alternative replay modes.

```bash
sha256sum -c SHA256SUMS
bash verify.sh
bash verify.sh --full
```

The default replay checks the standalone Lean builds and all three Python modes. The full replay also uses the named local checkouts, the Door 7 evidence directory, the installed Lean 4.36.0 toolchain and existing Mathlib and Sernau dependencies. [integration/run.sh](integration/run.sh) runs that portion independently. The arithmetic target can be copied by itself. For one combined `math0` module copy **only** `SharpEffectiveABCHallAndCone.lean`. Both standalone files contain the same `Door13` core, so importing both would duplicate declarations.

### Standalone receipt

* `$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin`, Linux x86_64, Lean 4.33.1 release `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Both builds used `-j4 -DwarningAsError=true`, `import Init` and `autoImplicit false`. [Lean receipt](LEAN_RECEIPT.txt).
* [Core](SharpEffectiveABCHall.axioms.txt) has 62 theorems. [Combined](SharpEffectiveABCHallAndCone.axioms.txt) has **82** including the core and 20 cone/digit theorems. Both `leanchecker --fresh -v` runs returned **RC=0**. The combined audit has 6 axiom-free, 1 using only `propext`, 17 using `propext` and `Quot.sound`, and 58 using those plus `Classical.choice`. Every theorem is printed. Zero custom axioms, zero `sorry`, zero `native_decide`.
* Combined source SHA-256 `50ea2ee197a987e95eb2a1038b2d77f45b3c3bede4a22ef98f7cb103a84fea8f`. Core SHA-256 `7d7c7ee9ba4ff570ad0099645dcd3ca8e1e419194d94e5b5c1db2f265d4f19f2`.

### Independent exact arithmetic

[Verifier](verify_door13_sharp_abc_hall_cone.py) uses integers and `fractions.Fraction`. It checks its AST for bare assertions and floating literals or conversions. It has no Lean or external data dependency. The log series uses geometric tail bounds. The tests cover the #199 room residues and height product, #201 step recurrences and switch, #214 harmonic and Gibbs slack, #268 dyadic inequalities and six discrete Gumbel blocks (exact surplus \(443/400000\)), all eight point tuples, and all #301 tuned entries over the \(96\times256\) search box. The plain branch checks 3,846 feasible pairs with \(d<400\) and the universal floor inequalities.

The verifier uses a different stopping criterion for the projective optimum, based on \(C>48\cdot25\cdot\mathrm{degree}\cdot 2^{2\ell}\). It checks 527 indices through 8190, including the switch and dyadic boundaries, 3,596 nonzero Hall gaps (1,402 noncoprime), 2,197 tripod triples and every binary observation. Finite checks supplement the quantified Lean proofs. They do not evaluate an infinite tower or independently prove analytic ABC.

| Python 3.14.8 invocation | Bytes | SHA-256 of stdout |
|---|---:|---|
| `python3 -I -B` | 2750 | `7fec6a21aa309ca3a4a64f065a35debd06bbb6ad5956ab4fe571bf641ef95cc1` |
| `python3 -I -O -B` | 2750 | `7fec6a21aa309ca3a4a64f065a35debd06bbb6ad5956ab4fe571bf641ef95cc1` |
| `python3 -I -B -W error` | 2750 | `7fec6a21aa309ca3a4a64f065a35debd06bbb6ad5956ab4fe571bf641ef95cc1` |

[R4 receipt](R4_RECEIPT.txt) records **3/3 byte-identical** via `cmp`. [SHA256SUMS](SHA256SUMS) covers this report, sources, scripts, audit logs and all three outputs. [INPUTS.sha256](integration/INPUTS.sha256) pins 31 generated or staged Lean sources. The manifest excludes itself, regenerable binaries, build caches and the pre-existing live session log.

### External proof boundary

[Integration receipt](integration/RECEIPT.txt) records Lean 4.36.0 release `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The identical arithmetic source and six new application/audit modules compile with warnings as errors. There are 46 additional local theorems, 32 other theorem audits and a separate `Book.cone` audit. All use only standard axioms. The 4.36.0 compilation relies on installed dependency objects. Fresh checker replay is reported only for the two standalone 4.33.1 targets.

| Local source | Pinned revision or evidence |
|---|---|
| `$HOME/Projects/expedition/publish/math0` | Read-only object access. Checkout HEAD `5f96622695f5ec4b8d763265cb66ca7176881b0d`, clean after replay |
| #199 and #301 | `e9e3b1fa9aa70091d77058950a9a2271e1ce035a` and `7aa2c2c7e9409d3692c542c247c698df58fa771f`. Ten common modules compared bytewise and both new modules compiled |
| #201 | `7c61baa9310aa5fe32c48e7dc6404852d48b104e` |
| #214 | `5ef785b77a0ed1cb4634afdb6ade2b16e809f31d` |
| #268 | `91cd169a4f9befe4294994d179c789a3325bbc6a` |
| #191 | Merged `52b5075b3be968ebadcf29a41eed6a861234a290` and local main snapshot `f19431067fd71efa4540faccb4a250ad9f1cebfe` share blob `5155723bf4e9a04af67c25239b8a68c8aa5cace6`. Used this blob because the original PR head was unavailable locally |
| #203 | `c1d7e747bc3a060f6fd4c15bfb66a62ece87208c` |
| `$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo` | `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`. Missing `Lib.WittVector.SecondCoeff` object built inside Door 13 from that revision |
| `constantterm/gln` | `9924a353b78b2920c20fdf585ae0e302d6206451` via Door 7's indexed, blob-checked slices. The whole project was not rebuilt |
| Door 2 | The requested directory name was absent. Door 7's `hall.sh` points to [door2_closed_doors/Standalone.lean](../door2_closed_doors/Standalone.lean), checked bytewise against the staged source |

The #201 comparator proofs needed a compatibility change. [prepare.py](integration/prepare.py) isolates \(20\ldots23\) and \(4462,4463\) by finite cases before `omega`. All theorem statements and the ABC proofs remain unchanged. [StockAudit](integration/StockAudit.lean) and [SharpAudit](integration/SharpAudit.lean) run in distinct Lean environments. [The expected rejection](integration/sharp.log) checks that importing both Witt ranges fails specifically on `WittVanishing.HasSmallInterpolants`. No positive module joins them. The pure module imports neither. No clones or GitHub writes were made.

The negative verdict concerns the unrestricted one-digit isometry assertion. The effective bound, the Hall implication and the conditional full-norm theorem survive. Optimality is relative to the specified proof families. No claim of worldwide priority is made.

# VERDICT: DOOR13_PARTIAL_FALSIFICATION
