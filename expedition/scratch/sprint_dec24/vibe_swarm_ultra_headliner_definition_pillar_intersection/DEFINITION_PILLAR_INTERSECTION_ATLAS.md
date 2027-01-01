# The Definition and the intersection of seven proof strategies

## Summary and evidence

A shared construction has two identifiable arithmetic exits. One turns extra contact at a prime into an upper bound for prime sums. The other turns digit filtrations into witnesses for high order vanishing. The useful intersection with analysis and geometry is narrower. **A detected defect must pay a minimum charge in the very quantity for which the comparison gives a smaller budget.** Section 8 proves a theorem about this statement, with four independent failures. It has no existence clause. Section 9 identifies the exact object being separated in each use.

The announcement preserved as `definition_issue_1.json` and the recollections in `definition_repo/alpoge.md` motivate the question. The latter describes multiplicity and the Mason-Stothers analogy. Neither is a proof trace. The supplied `definition_repo` snapshot is `bcc9bcf`. Throughout, **Definition**, **Isolation** and **Frontiers** mean its `DEFINITION.md`, `ROOT_ISOLATION.md` and `PEELING_AND_FRONTIERS.md`. Other local locators start within the supplied reference collection. For the arithmetic proofs, upstream paths start at the [pinned source tree](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src). References to declarations and line numbers describe that version. Its [overview and limits](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/README.md#overview) distinguish the formal statements from the comparisons still required for hand-defined geometric objects.

* **Traced** means Isolation reports following constants in declaration types and bodies. Its five starts are the three Riemann declarations and `abc` and `abc_explicit` over the rationals.
* **Read** means a source argument or individual call inspected in the pinned text or a named report. This can identify more intermediate lemmas without establishing a complete transitive proof trace. The manuscripts and computational reports are evidence of their authors' arguments. Their global proofs and numerical executions have not been replayed here.
* **Proved here** applies to the abstract implications and worked examples with hypotheses displayed. The separate formal file covers the comparison and reversal theorems and their stated finite independence results. **Proposed** denotes a research test.

Isolation §§1 to 2 gives the following local import counts, including each starting module. The common 490 include 33 seed modules and no modules in `New.Zeta`, `New.WittVanishing` or `New.Vojta`. The last column records import reachability of the two callers.

| Module under Theorems | Size | Callers |
|---|---:|---|
| Riemann | 542 | prime |
| Artin | 563 | prime |
| Abc | 597 | Witt |
| AbcNumberField | 644 | Witt |
| Vojta | 757 | Witt |
| ZilberPink | 1757 | both |

An import is availability. The earlier architecture at `72fead1` uses twisted lattices and iterated theta lifts. Its multiplicity mechanism must be kept separate from the following one.

## The common arithmetic input

**L1.** At each finite arity a `RankModule` has a complete normalised modular valuation, strict along strict inclusions. For a matrix $t$ and compatible subobjects,
$$
d(tA+B)+d(A\cap t^{-1}B)=d(A)+d(B).
$$
Here $d$ denotes dimension. The metric is $d(A+B)-d(A\cap B)$. A sum and a preimage can be varied together with total output distance bounded by total input distance. Losing the preimage term would even lose the nullity of the zero map.

**L2.** In `CatZeroCone` the pairing is half the sum of squared norms less squared distance. The sum $\dotplus$ doubles a midpoint. A `GaussianModel` assigns a filtration to a profile equivariantly under site permutations and the stated rotations. It is positively homogeneous and additive for coefficient sums in this cone. The squared norm on the unit two-symbol profile is $\log 2$. Three distinct unit rays on a metric tripod have pairwise midpoint the apex. Thus $a\dotplus b=a\dotplus c$ can hold with $b\ne c$. Cancellation would invalidate the intended symmetry construction. The tripod alone supplies no such construction.

**L3.** A `PlaceModule` has a base lattice $o$ and reversible integral twists with value $-s|\iota|$ on $(\pi^s o)^\iota$. An `IntegralStructure` sends $S$ to a compatible ray between $\pi^n o^\iota$ and $o^\iota$ of value $n(d(S)-|\iota|)$, respecting integral maps laxly. `GlobalLattices` imposes annihilator and symmetry conditions at every finite prime. At a scalar of valuation $e$, depth $n$ sees $\min(n,e)$. For 18 the two depths 1 and 2 give $(1,1)$ and $(1,2)$ at 2 and 3. Equal shallow observations can conceal later growth.

**L4.** `AdelicModel` adds definable density, those lattices, a depth-one intersection and sum sandwich for coefficient addition, an invariant direct-sum additive height and the bounds
$$
d_{\rm cone}(F(x),\operatorname{truncate}_r F(x))^2
 \le \exp(2^{17}\|F(x)\|^2+5-r),\qquad
\eta(A\cap\ker t)+I_{s,n}(t,A)\le\eta(A)+
 \sum_j\log(1+\textstyle\sum_i\operatorname{house}(t_{ji})).
$$
Here $r\ge0$, $A$ is definable, $t$ integral, and the index sums over each finite set $s$ with weights $\log N\mathfrak p/[K:\mathbb Q]$. The quantifier on **one** $\eta$ matters. Separate bounds $1\le1$ at two places do not yield $1+1\le1$.

**Construction and use.** Definition §§3 to 5 reports a non-tree four-wire functional from planar compression and diagonalisation, a curved norm $1+t^2+o(t^2)$ with tensor Liouville bounds, then limiting global and local log volumes, separation and finite group averaging. The calls are `New/Seed/Main.lean` line 116 and `New/Model/{Geodesic,Gaussian,Adelic}/Main.lean` lines 133, 134 and 83 respectively. The last provides `AdelicModel.nonempty`. It does not compute a witness. The small library of Definition §5 proves selected algebraic and rational consequences.

The height law bounds presentation degree after subtracting $(\log q)d(S)$ at denominator $q$. A supremum over the row boxes and an integral relative to the zero filtration give a height. Adding local Rees pairings gives adelic degree. With the row house bound and local Rees compatibility, the slope inequality pays for image and preimage together. Its pencil form needs a basis, marked disc bounds and compatible coefficient rows at **every** required order and place. Smoothing the height gives, for a local fall $T$ of budget $G$,
$$
H_a(x\sqcap y)+H_b(x\sqcup y)+T(x)+T(y)-T(x\sqcap y)-T(x\sqcup y)
\le H_{a+b+3G}(x)+H_{a+b+3G}(y).
$$
The sign and the loss of Lipschitz constant cannot be discarded. Separately, the sandwich gives a Gaussian fibre modulo each prime. The characteristic $p$ spectral measure on $\mathbb R_{>0}/p^\mathbb Z$ enters digit filtrations. These meet the height argument at `FullNorm.Criterion`. Only the prime caller imports `FullNorm.Main`. See Definition §§1, 4 and Isolation §2.

## 1. The radical inequality

Let $x\ne0,1$ in a number field $F$, $h$ its absolute logarithmic height, $R$ the sum of normalised log norms where $x$ or $1-x$ is a nonunit and $\delta_F=\log|\operatorname{disc} F|/[F:\mathbb Q]$.

### The two exits from Witt vanishing

Isolation Map B traces the rational case. Under the scale restrictions on $n>0,z,J$, `DigitHeight.exists_heightScales` chooses $L\ge z$ with prescribed $J$, $W=L^{32n}$ and $U=W^{16}$. The Teichmüller action rescales the Witt coordinates. Jet duality turns polynomial conditions into annihilation by digit filtrations. Strong approximation, pencil interpolation from integers to fractions $N/t_0^i$ and height submodularity produce `Atlas.exists_vanishingChain` for arbitrarily large primes under the range, width, size and multiplier hypotheses. The explicit model call is `New/WittVanishing/DigitHeight/Scales.lean` line 82. See also `New/WittVanishing/JetDuality/Main.lean` line 115 and `New/WittVanishing/Main.lean` line 166.

On the direct line route let $\ell\ge9$, $m=2^\ell$, $r=512(\ell+3)$ and $j=2900$. For $p>r$ a nonzero polynomial in $m+1$ Witt coordinates imitates $(dx)^r x^j$ in the charts $x=c+U^k w$. With small interpolants, above the form threshold and with $r(m+1)^2\delta_F\le h$, the [slope calculation](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Vojta/Abc/SlopeOne.lean#L109-L174) yields $r(h-R)<3000h$. If $3000/r\le1/(n+2)$ then $(n+1)h<(n+2)R$. The small height range costs a constant. Over positive coprime integers with $a+b=c$ the explicit rational statement in `Theorems/Abc.lean` line 31 has factor $\exp(2^{2^{12n+89}})$ multiplying $\operatorname{rad}(abc)^{1+1/(n+1)}$.

### The fixed-field theorem uses a different final argument

[RelativeAbc](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Vojta/RelativeAbc.lean#L7-L46), lines 7 to 46, 94 to 150 and 175 to 217, explicitly describes the route. Over $F/k$, collect the coefficients of the minimal polynomial $\mu$ and derivative minors that control close roots. At large height obtain a nonzero short tangent to their small relations using `exists_ne_zero_isShort`. Move the root by
$$
x'=-\frac{\sum_i a_i'x^i}{\mu'(x)}.
$$
If the velocity vanished, minimality kills the coefficient velocities since the leading coefficient is fixed. The chain rule then kills the remaining components. After the factorial allowance, shortness controls both $x'/x$ and $x'/(x-1)$. At each place use the nearer centre. The product formula on the nonzero velocity gives $h\le R+\delta_F+\text{log length}+1$. The parameter choice makes $(n+2)(h-R-\delta_F)\le h$ in the large range.

Set $k=\mathbb Q$, $d=[F:\mathbb Q]$. [The bridge](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/Bridge/AbcNumberField.lean#L18-L53) gives
$$
h\le (1+1/(n+1))(R+\delta_F)+2^{2^{((d+3)!)^{160}(n+2)^2}}.
$$
Choose $1/(n+1)\le\epsilon$, multiply by $d$, enlarge the prime support to $S$ and absorb field terms. This is `Theorems/AbcNumberField.lean` lines 29 to 36. The Mason-Stothers feature is the saving of repeated multiplicity. No nonzero derivation of the integers has been produced. A derivation kills $1$ by the product rule and then kills every integer by additivity.

## 2. Prime sums, zeros and holomorphy

### Prime side

Isolation Map A and [Castelnuovo-Severi for primes](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/CastelnuovoSeveri.lean#L24-L84) start with a Galois field $L$ containing a square root of $-1$. The direct call at line 122 supplies the filtration cone. The random vector $U+Q^r W$ provides separate uniformity for many moduli. Trapezoid windows on conjugate sheets define digit points. A digit at $(\tau,p\mu)$ orthogonal over $L$ to one at $(\operatorname{Frob}_{\mathfrak p}\tau,\mu)$ becomes an extra digit there after reduction. Full norm and the local pairing estimate convert this into positive intersection terms. Subadditivity with moved lattices and a zero-height information point bound their sum by the heights. A house bound controls the same heights above. The contribution over $Q$ pays the shared size term. What survives is
$$
\operatorname{primeSide}\le T.\operatorname{degreeProduct}(h)+C\,T.\operatorname{errorTerm}(h).
$$
The error survives too. This is the Weil type comparison here. There is no need to posit a global reversible Frobenius operator on a Hilbert space.

### Two analytic conclusions and a character calculation

1. [The Dedekind zero argument](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/RiemannHypothesis/Main.lean#L5-L39) obtains the ladder estimate and $e_\sigma(u)\le Cu$ for the smoothed, normalised prime errors. Bombieri's majorant $|e_\sigma|\le2Cu-e_\sigma$ and Landau's lemma give convergence of the Laplace transforms to the right of the critical line. Averaging with the coset permutation character gives a logarithmic derivative times a nonvanishing Mellin factor, up to a holomorphic correction. A zero in the open right half of the critical strip would give a pole there. The boundary at one needs nonvanishing and the functional equation reflects the exclusion. This concerns the completed Dedekind zeros. Cyclotomic factorisation gives the Dirichlet consequence (Isolation Map A, step 5).
2. For Artin functions a pole **on** the line needs another argument. In [Positivity](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/Artin/Positivity.lean#L293-L357), lines 109 to 140 and 293 to 357, a positive definite class function and imaginary phase preserve a ladder estimate after adding a constant. Its extra contribution has zero smooth mean. At order $m$ the twisted mean is $-\Re(\kappa(\rho))m$ with positive factor. The ladder bound forces a nonpositive mean, excluding $m<0$. The completed continuation and Dedekind zero control handle the off-line case. For a representation of a finite Galois group the entire regularisation is $(s-1)^{\dim V^G}L(s,V)$. Its zeros with positive real part lie on the line. Nontrivial irreducibles have no invariants.
3. In a common Galois overfield the permutation multiplicity for a field fixed by $H$ is $\dim V^H$. For nested fields the larger field gives the larger invariant subspace. The character difference has nonnegative multiplicities and mean zero. The same positivity criterion gives the entire extension of $\zeta_K/\zeta_k$ even for nonnormal $K/k$. See `New/Zeta/Artin/Dedekind.lean` lines 5 to 20 and 78 to 91 and [the three statements](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/Artin.lean#L21-L77).

### A strictly finite Weil comparison

In `weil_li_polya/WEIL_LI_POLYA_SPECTRAL_OBSTRUCTIONS.md` §§1.1 to 1.2 the involution $a\mapsto q/\bar a$ on reciprocal roots yields a form $\sum_a\overline{f(q/\bar a)}f(a)$. A moved pair of multiplicity $b$ admits interpolated values $1,-1$, zero elsewhere, giving $-2b$. On the circle the form is a sum of squares. Evaluation modulo its kernel is finite dimensional. For $1-3T+5T^2$ the Gram matrix is $\left(\begin{smallmatrix}2&3\\3&10\end{smallmatrix}\right)$, with excess over the identity equal to $(x+3y)^2$ on $(x,y)$. Changing 3 to 5 makes the determinant $-5$. On the good spectrum normalised multiplication by $a/\sqrt q$ is unitary. This is the precise limited shortness interpretation used below. No such finite spectral test settles the analytic continuation problem.

## 3. Vojta beyond the line

For a smooth proper variety over $k$, canonical $K$, reduced normal crossings $D$, big $A$, $\epsilon>0$ and degree bound $r$, [the stated forms](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/Vojta.lean#L21-L70) choose a proper closed $Z$ containing the supports **before** $S$ and the Weil functions. For every such choice there is $C$ valid outside $Z$ over $[F:k]\le r$. In the source normalisation
$$
h_K+h_D\le N_S^{(1)}(D)+\delta_F+\epsilon h_A+C,\qquad
m_S(D)+h_K\le\delta_F+\epsilon h_A+C.
$$
The second follows by $m_S+N_S^{(1)}\le h_D$. Ramification is charged through the discriminant budget. Adding another ramification count on the left would change the assertion. The all-degree variant allows a larger degree and discriminant error.

The following steps follow the [scheme argument](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Vojta/Inequality/Scheme/Main.lean#L16-L54), with paths relative to `New/Vojta`.

1. Witt vanishing and a multivariable volume polynomial give a small hypersurface relation or an independent family with small **total** length (`TangentVectors/Main.lean` lines 21 to 54 and 291). For one coordinate a wedge has one factor. In dimension two independent simple poles could multiply to a double pole.
2. Lift tangent vectors to algebraic functions. Induction on foliations and transference give `relationTangentSpace_le_span_isShort` in `ShortBasis/Main.lean`. A total bound alone permits lengths $-M,M$ and cannot give the required individual bounds.
3. Work on minimal polynomial data over the smaller field, then move roots (`Derivations/Main.lean` line 146). The polar parts have rank at most one. In a determinant all terms with two polar columns vanish. For example $\det(I+uv^t/t)=1+v^tu/t$, whereas $\det(I+I/t)$ in dimension two has a double pole.
4. The [log Jacobian estimate](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Vojta/Inequality/LogJacobianBound.lean#L46-L78) outside small relations controls logarithmic wedges on a dual frame by one simple pole and a local error of mean at most $\delta_F-\delta_{k_0}+(J+E\eta)/B$ under its size hypotheses. This is the additional geometric and arithmetic comparison. More precisely, write $\alpha_w,\beta_w$ for the normalised local heights of $K,D$, $s_w$ for the value group step, $M$ for the shadow error integer and $N$ for the height modulus. With the fixed coefficient $\phi(P)\ne0$ relative to the chosen transcendence basis, the frame comparison gives
$$
\alpha_w+\beta_w-\min(\beta_w,s_w)-\gamma_w
 -2\bigl(|\log |M|_w|+|\log |N|_w|\bigr)
 \le -\log |\phi(P)|_w.
$$
The inner absolute values here are the place norms. The outer ones bound the logarithmic errors. This is `Scheme/Main.lean` lines 324 to 341 and 392 to 411. `Scheme/SmallFrames.lean` line 134 uses normal crossings. The approximating valuations and small frames compare a canonical top form with these wedges at every place.
5. Sum by the product formula and dominate the coordinate height by the big divisor (`Scheme/Main.lean` lines 247, 324, 387 and 428). Specialise to $k_0=\mathbb Q$ for bounded degree. On the three-punctured line $K+D$ has degree one and truncated counting recovers the radical with the corresponding choices. The higher-dimensional proof uses the common short tangent input independently of the relative scalar theorem.


## 4. Effective Zilber-Pink

For a subvariety $W$ put $d(W)=\dim\langle W\rangle-\dim W$, where the brackets denote the least special subvariety containing $W$. Optimality in $V$ means $d(U)>d(W)$ whenever $W\subsetneq U\subseteq V$ with $U$ a subvariety. This defect is a codimension. A positive value alone implies no contradiction.

The [pure and mixed weight statements](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/ZilberPink.lean), lines 6-15, 81-92 and 207-218, take an arithmetic group with index and datum size bounded by $s$. For a closed $V$ they give some defining weight and, for **each** admissible weight $\delta$, a common bound $\operatorname{ack}(13,\delta+s+1)$ for the number of optimal subvarieties and their defining weights. Mixed weights control indices too. Height bounds have further hypotheses (lines 108-125 and 220-242). The domain and quotient definitions use Lie data. The comparison with Deligne's and Pink's conventions remains a separate obligation.

### Why the two arithmetic branches meet

The following are selected source readings. The import table in `ROOT_ISOLATION.md` §2 includes both callers for this target. The report leaves a full declaration trace open.

* On the height side, the general type estimate uses small interpolants and short tangent vectors. Deep congruence level, cusp forms, Wronskian estimates and a controlled Hecke translate away from exceptional hypersurfaces give a bound of Szpiro type. For field degree $d$ this has the shape $g((1+\log d)^g+\log|\operatorname{disc}K|/d)$. This route uses more geometry than the scalar radical inequality. See `New/GeneralType/BigPairs/LogTensorBound.lean`, lines 5-17, `New/GeneralType/BigPairs/Main.lean`, lines 224-245, and `New/Shimura/CanonicalTower/Szpiro.lean`, lines 19-37 and 309-370.
* On the prime side `New/Period/SplitPrimes/FrobeniusDensity.lean`, lines 17-32 and 134, applies number field RH to obtain small primes with a prescribed **power** of Frobenius. For the role of reductions see `New/Shimura/ZilberPink/Main.lean`, lines 15-22.
* In the congruence tower, `hasSmallSlice_or_degreeHeightLE` gives either a slice from a small noncentral ideal or bounded degree and height. A slice permits descent in Mumford-Tate dimension with a bound on the cost of returning. In the other case the period estimate controls the denominator of the projection onto the normaliser of the Mumford-Tate algebra. Thus `Model.SizeLE.complexity_le` bounds point complexity by $(d+2)^{\sigma(s+500)}$ under its size and growth hypotheses. See `New/Period/AlgebraicPoint/Height.lean`, lines 42-60, and `New/Period/Main.lean`, lines 18-33, 94-128 and 131-148.

### The comparison that closes the pure case

In `New/Shimura/ZilberPink/OptimalPoints.lean`, lines 17-25 and 69-111, Siegel reduction and rational subspaces of controlled size turn the problem into incidence counting. The proof uses tame limits. Its guide explicitly avoids o-minimality (the same folder, `Main.lean` line 41). Ax-Schanuel excludes movement along algebraic matrix curves at optimal points. The resulting `hasFewOptimalPoints` bounds the number of projective images with hull complexity at most $2^u$ by $(u+2)^c$ for equations of degree at most $u$.

The bridge is explicit in [LargeOrbits](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Optimal/PilaZannier/LargeOrbits.lean#L290-L319), lines 45-74, 290-319 and 325-360. Work over a countable field of definition, with equations of degree $\delta$ and hull complexity at most $(Dd+2)^c$ for points of degree at most $d$. Here $D$ accounts for field extension. Write $X=\delta+\lfloor\log_2 D\rfloor$, $D\ge1$. For least point degree $N$, preservation of optimality under conjugation supplies the lower count. With the common scale exponent $c$, the source obtains

$$
N\le b(N),\qquad b(N)=((X+3)(c+1)(\lfloor\log_2 N\rfloor+1))^c.
$$

The right side grows polynomially in the logarithm, so the degree is bounded. Count again at the bound. Linear sections through generic points transfer this argument to subvarieties. The dependence on arbitrary complex coefficients requires another step. On Segre powers, a gap $j$ in hull dimension after accounting for relations grows to $2^e j$, exceeding the number of fixed parameters. The resulting sparse exceptional sets give uniform family bounds. Passage from a level three cover by an open quotient converts degree back to weight. See `New/Shimura/ZilberPink/Main.lean`, lines 104-149 and 178-277, and its `Quotient/Weight.lean`, lines 40-93 and 104-118.

For a numerical test take $X=c=1$. Then $b(32)=48$ and $b(64)=56$. For $k\ge6$, $2^k>8(k+1)$ by induction, excluding the entire interval $[2^k,2^{k+1})$. This checks the final comparison. Without conjugate stability, a set retaining one image from an orbit of size $N$ satisfies an upper count of one for arbitrarily large $N$.

### The mixed correction

Large pure orbits need not persist in fibres. Special correspondences of bounded complexity lower hull dimension. In a linear section choose a basis maximising the least degree $m$ of a generic point. After descent to an algebraic point, counting for large $m$ would give degree strictly below $m$ for the same section. The case without further descent needs a separate hull bound. Induction controls special closures and the open quotient transfers bounds from a theta embedding. See `New/Mixed/Optimal.lean`, lines 8-30, 107-165 and 195-249, and `New/Mixed/Quotient/Main.lean`, lines 5-31 and 51-92. Neither the orbit comparison nor the descent follows from the four layers alone.

## 5. Absolute shtukas

### From cuts to integral invariants

Isolation §5 describes the suggested shtuka interpretation of the arithmetic cone as speculative. The local transcription distinguishes two specifications. See *Exact finite tests for sites, saturation and shtuka legs*, lines 104 to 130, in the supplied finite sites report. The arithmetic declaration corresponding to the spelling `Shtuka0f` is `Statement.ShtukaOf`. The report describes marking, spreading, tensoring and moving flags of a Galois representation, with good place constraints. The target fields are `low`, `scale`, `value`, `frobenius`, `short`, `unique` and `algebra`. Frobenius involves bounded conjugation in both directions between scales $s_i$ and $p_i^{j_i}s_i$.

The separate `ShtukaCondition` takes decreasing finite jet flags on a fixed dual space indexed by $\mu>0$, trivial outside a compact interval and constant on a left neighbourhood including each endpoint. For every sufficiently small dilation $t>1$ in a dense multiplicative subgroup, $T(\mu/t)$ changes to $T(\mu)$ only on $(a_s,ta_s]$, with prescribed nonzero position there. Choose $t$ below all adjacent cut ratios. For $u<v$ between successive cuts, choose $t$ close enough to one that $u/t$ lies in the same interval and the constant neighbourhood of $u$. Divide $v$ repeatedly until first reaching a value at most $u$. No cut was crossed, so the flags agree. Conversely a chain with these adjacent types and trivial ends gives the required family by taking intervals open on the left.

For adjacent flags $P,Q$ write $D_{ij}=P^i\cap Q^j$. The multiplicity of the move from $i$ to $j$ is
$$
m_{ij}=\dim\big(D_{ij}/(D_{i+1,j}+D_{i,j+1})\big).
$$
The mixed difference of intersection dimensions gives this number by L1 modularity. Lifting bases of the quotients splits the pair by descending induction and dimension count. Distribute incoming labels according to the rows of $m$, obtaining the outgoing inventory by column sums. Thus each leg's entries $j-i$ must admit permutations into columns with nonnegative prefixes and zero final sums. Conversely take coordinate flags at those accumulated heights. Total balance alone accepts even the impossible rank one order $-1,+1$. See *The Guarded Contractive Quotient & Finite-Defect Obstruction Calculus*, lines 160 to 170, for a sorted inventory algorithm. This is existence of a chain up to the specified measurements. Three distinct lines in a plane already forbid simultaneous coordinate splitting.

The lattices $\sum_i z^{-i}P^i[[z]]$ give diagonal factors $z^{j-i}$ in the outgoing basis. After shifting by $u$ to exponents $e_c\ge0$, length at depth $b$ is $\sum_c\min(b,e_c)$. This is a local L3 calculation. For bounds $B\subseteq C$ on full lattices over $\mathbb Z_{(p)}$ and a rational automorphism $F$ with determinant of valuation zero, forward stable lattices in the interval are unique with existence precisely when
$$
\sum_{j\ge0}F^jB=\bigcap_{j\ge0}F^{-j}C.
$$
Both extremes are then admissible and trap every candidate. If any candidate exists both extremes are admissible, proving necessity. Taking $B=C=2\mathbb Z_{(2)}$, $F=1$, even the unique lattice lacks the unit. See *What finite flags determine*, §§1 to 3 and line 207. Neither L2 Gaussian equivariance nor L4 adelic tails follow from these tests.

### Two independent extensions

In the finite Krichever calculation take rows $f_i=\ell(w_i\exp(xX+tX^3))$ in characteristic zero. Multiplying weights by $X-z$ acts by $\partial_x-z$. Stability of the span of the weights under $X^2$ gives stability of rows under $\partial_x^2$. With invertible Wronskian $\tau$, right division by the monic row annihilator has zero remainder for the transformed operators $A\partial_x^2$ and $A_t+A\partial_x^3$ with annihilator $A$, since a lower order remainder killing all rows vanishes. Compatibility gives $4u_t=u_{xxx}+6uu_x$ for $u=2(\tau_x/\tau)_x$. The single row $e^{x+t}+2e^{2x+8t}$ has residual $-4$ at zero without stability. See *What survives a change of realisation?*, lines 95 to 103.

For the global claim, use *The arithmetic tensor curve*, in the supplied series, with line numbers in each part's `paper.tex`. Part XXIX, lines 253 to 265, fixes matrix price $\|u-v\|\log\operatorname{rank}A$ and requires an extension to higher tensors. Part VIII, lines 206 to 252 and 441 to 535 reports the following argument. Dualise $V_\pi$ to match inverse returns. Pair poles recover block lengths, solvable Artin tests isolate local epsilon factors and a local converse identifies labels. For an irreducible compact type $P$ trivial on time of rank $n\ge2$, the claimed pole order at one is $\dim\operatorname{Hom}_{K_F}(P,P_\pi)$. Lower ranks give zero and at most one centred rank $n$ cusp can contribute. For Whittaker row and Fourier dual column sums $a,b$, spectral comparison gives $\|(1-p)a\|=\|(1-p)b\|$ off the pole projection $p$. At small determinant the column decays, while Fejér averaging isolates a positive row contribution. Hence $p\ne0$ and the unique match exists. Norm twists restore time. This reconstruction depends on the manuscript's local and analytic inputs. The finite flags and differential calculation supply no such comparison.

## 6. Viscous flow

Use AB for Alpöge and Buckmaster, *Finite-time blow-up for the Navier-Stokes equations*, 31 December 2026, in the supplied paper and certificate collection. Use A for the accompanying computation audit and C for the supplied flow catalogue `sparse_repo/CONTENTS.md`. These locators distinguish three arguments.

### The unforced profile and the certificate

**Two existence problems.** At unit viscosity put $s=-\log(t_*-t)$, $y=x/\sqrt{t_*-t}$ and $u=(t_*-t)^{-1/2}W(s,y)$. Differentiation gives, modulo pressure gradients,

$$
TW+W\cdot\nabla W=0,\qquad
TW=\partial_sW+\tfrac12(W+y\cdot\nabla W)-\Delta W,
$$

where $T$ denotes the linear part. One seeks a nonzero solenoidal profile periodic up to an isometry, $W(s+P,y)=R W(s,R^{-1}y)$, with decay. Even such a solution need not have finite kinetic energy. Constructing suitable physical initial data takes a second argument (AB §§1.1, 1.3, 4 to 6).

**Slicing and comparison.** The trial family $W^q=W_0+\sum_{i=1}^{48}q_iW_i$ runs over a box. Rescaling the period gives a fixed time domain. Time translation can produce a kernel. Introduce auxiliary forces and matching linear constraints. For trial field $W$, auxiliary map $B$ and residual $D=TW+W\cdot\nabla W+B\beta^a$, the correction equation is

$$
(T+C_W)v+B\beta+v\cdot\nabla v=-D,\qquad
C_Wv=W\cdot\nabla v+v\cdot\nabla W.
$$

Expansion leaves $-B(\beta^a+\beta)$ in the unforced equation. One must cancel this term. In parallel, cell bounds lower the weighted form by Hermitian matrices plus controlled remainders. Assemble shared unknowns, bound the unresolved labels and exterior, verify the symmetry and identifications, and reconcile the negative count $n_-$ with the independently counted free real dimension $b$. Together with the Appendix B estimates this yields coercivity (7.18). The Fredholm argument gives a constrained inverse. The parameter count, $b$ and the later return projection rank have distinct meanings (AB §§1.3, 7 and Appendix B, A `RESULTS.md` lines 5 to 34 and 67 to 70).

**Why a count can suffice.** In the finite argument of AB Appendix B, Proposition B.8, split prescribed and free variables as $V=P\oplus F$, with $\dim F=b$. Suppose $Q\le0$ on $F$ and $Q>0$ on nonzero vectors in the common kernel $J$ of at most $b$ real linear functionals. Then $J\cap F=0$ and $\dim J\ge\dim P$. Projection onto $P$ is therefore bijective on $J$. Its inverse selects a graph with positive form on nonzero input. The sign on $F$ is essential. For $Q=-p^2+f^2$ and test $p$, the count works and the kernel projects to zero. In the certificate the count is a count of squares sufficient to repair the form. It cannot on its own count the continuum generator's unstable eigenvalues or give a quantitative lower bound. See also A `RESULTS.md` lines 24 to 34.

**Stage 13 in isolation.** For a symmetric block matrix with rows $(A,B),(B^t,C)$ and $A\prec0$ of order $r$, completing the square gives $A\oplus(C-B^t A^{-1}B)$ by congruence. Exactly $r$ negative directions means the complement is nonnegative. With $C=Q-\gamma G$, $\gamma>0$ and $G\succ0$, this gives $Q\ge\gamma G$ on $\ker B$. Pinning the second coordinate in $\operatorname{diag}(-1,1)$ instead leaves a negative line. For strict positivity of rational complements one may clear positive denominators and certify strict signs by leading minors via fraction-free Bareiss elimination with checked pivots and exact divisions. A singular pivot requires separate treatment. For continuum transfer one needs a common positive margin, a dense core in the actual constraint space and continuity. The positive diagonal $1/j$ on $\ell^2$ illustrates the loss of a uniform lower bound despite positive finite sections. Compare `BUCKMASTER_NS_CERTIFICATE_DEEP_TOMOGRAPHY.md` lines 221 to 268 and *From consistent inference to certified continuum mechanics* lines 88 to 116.

**Arithmetic.** Existence of an `ArithModel` leaves concrete execution membership to prove. Even a nonempty allowed set $\{0\}$ excludes a reported $1$. Each step needs matching inputs, outputs and successful guards (A `Audit/Common/Assumptions.lean` lines 8 to 19 and `Prog.lean` lines 5 to 34). An Ozaki style replacement splits signed grid numerators of magnitude below $b^k$ into radix $b$ digits. For length $n$, signed widths $w,W$, require

$$
n(b-1)^2<2^{w-1},\qquad n(b^k-1)^2<2^{W-1}.
$$

The triangle inequality makes centred lifting exact first for each digit pair, then for their weighted recombination. Include all pairs by distributivity. Input errors, output tolerances, signs, finiteness and execution integrity remain separate checks. This is a sufficient replacement design (`BUCKMASTER_NS_CERTIFICATE_DEEP_TOMOGRAPHY.md` lines 139 to 203). AB `README.md` lines 38 to 43 and 57 to 69 reports a successful interval run and a patched package distributed without a fresh build. The independent replication report `STATUS.md` lines 243 to 259 records zero of 64 Stage 13 conditions proved, with 29 of 30 structural conditions holding in a trial. Neither computation was repeated here. The computation audit (`README.md` lines 100 to 113) describes the comparison from successful execution to `CellSystemCondition` as a written argument. The formal package does not close that implication.

**Closure.** The 54 final inequalities in 200-bit balls include residual bounds, matrix invertibility, box inclusions and nontriviality. There are also 92 side conditions (A `RESULTS.md` lines 38 to 70). AB Proposition 7.10 uses Schauder-Tychonoff. The formal route uses contraction at fixed parameter and a finite box fixed point. A Newton-Kantorovich ball is a separate sufficient test. For $H=I-LF$ on a closed Banach ball of radius $r$ about $a$, assume $L$ linear and injective, $\|H(a)-a\|\le Y$, $\operatorname{Lip}(H)\le q<1$ and $Y+qr\le r$. Iteration from the centre stays inside, successive differences decay geometrically, and completeness gives a unique zero there. This argument gives no uniqueness for the outer box.

The physical return $M$ has a commuting finite rank projection $P_u$ with invertible restriction $M_u$ and summable norms of $\Theta^{-n}M^n(I-P_u)$ and $\Theta^n M_u^{-n}P_u$ for $e^{-S/4}<\Theta<1$ (AB Lemma 4.5). Forward and backward summation yield a right inverse with finite freedom in the datum. Contraction corrects the cut-off construction. AB `lean/Solution.lean` lines 350 to 355 and `lean/README.md` lines 23 to 41 and 71 to 112 trace fifteen cell conditions through a certificate and weak profile to breakdown. For every positive viscosity the exclusions concern global smooth bounded energy evolution for some compactly supported smooth datum on space and global smooth periodic velocity for some smooth periodic datum. The formal implication takes its data as hypotheses.

### Forced computation and the catalogue correction

C lines 9068 to 9086 list *Universal computation in forced Navier-Stokes flows*. One construction compiles a reversible recording table into reciprocal affine instructions on rectangles, implements them by incompressible shears on a three-torus and controls intermediate excursions. From rest under smooth forcing, a designated particle enters a fixed open strip exactly on halting. Thus a general reachability decider would decide halting. C lines 9642 to 9689 list *Robust blowup in unforced 3D Navier-Stokes*, a separate **unforced** programme of vorticity preparation, harmonic transmission, pressure feedback, cascade stability and returning profiles. These are source claims.

On the $2\pi$ torus the exact unforced shear $e^{-\nu j^2t}\sin(jy)e_1$ has zero nonlinear term. At fixed positive time the inverse on these modes has unbounded gain. Parabolic scaling on space remains reversible, and a single decaying mode still has an algebraic inverse. The obstruction concerns uniform bounded reversal. See `NS_MOTIVES_BARE_OPERATOR_BRIDGE.md` lines 105 to 113. This is a continuum use of constrained coercivity and tail control under stated hypotheses. No priority claim or full L1 to L4 realisation follows.

## 7. Motives

### Exactly what factors

Fix a rational linear additive category of correspondences and a family of additive realisations $R_v$ on it. The spaces $I(X,Y)=\bigcap_v\ker(R_v|_{\mathrm{Hom}(X,Y)})$ form a two sided ideal by composition. When the category is monoidal and all functors preserve tensors it is also a tensor ideal. The quotient by $I$ has jointly faithful descended realisations. Every additive functor killing $I$ factors uniquely through the quotient, by evaluating representatives. Comparing two records invertibly on their images over a common field requires equal kernels and is then forced by $R_1x\mapsto R_2x$. Equal dimensions fail already for the two coordinate projections of a plane. Thus even this restricted universal property needs a fixed source and named arrows. Betti, de Rham, crystalline and $\ell$-adic comparisons require their own domains and coefficient changes. See *What survives a change of realisation?*, lines 24 to 42.

### An exact test for numerical equivalence

Work in the finite even rational algebra of *Finite defects and the price of positivity*, lines 159 to 191. Write $H^r$ in codimension $r$ with $H^0=\mathbb Q$, top degree $n$ and perfect product pairing $B(x,y)=\int xy$. Put $Lx=hx$ for a marked class $h$ of degree one. For $m=n-2r\ge0$ assume
$$
L^m:H^r\simeq H^{n-r},\qquad
P^r=\ker(L^{m+1}|_{H^r}),\qquad
Q_r(x,y)=(-1)^rB(x,L^m y)\text{ positive definite on }P^r .
$$
These are hard Lefschetz and a primitive Hodge positivity hypothesis of diagonal type. The sign presumes cohomological degree $2r$. For a graded cycle map $c$ with unital image algebra $A$ containing $h$, homological zero implies numerical zero by pairing. The quotient of the latter kernel by the former is exactly
$$
A^s\cap (A^{n-s})^{\perp_B}
$$
in degree $s$, via $z\mapsto cz$. Under the displayed hypotheses this vanishes in all degrees **if and only if** $\dim A^s=\dim A^{n-s}$ for all $s$.

Indeed separation on both sides forces equal dimensions. Conversely the restricted Lefschetz injections are then bijections. In each lower degree $r>0$, $L^{m+1}$ maps $LA^{r-1}$ isomorphically onto $A^{n-r+1}$. Subtract the unique component there to obtain a primitive. Induction and the restricted bijections split $A$ into strings $L^j(A^r\cap P^r)$, $0\le j\le m$. For a homogeneous $a$ define its complementary test $Sa$ linearly by
$$
S(L^jx)=(-1)^r L^{m-j}x,\qquad x\in A^r\cap P^r.
$$
Distinct primitive starts $r<t$ pair to zero across complementary degrees since $n-r-t\ge n-2t+1$ powers can move onto the later primitive. Thus $B(a,Sa)$ sums the positive $Q_r(x,x)$ and detects every nonzero $a$. This uses unit weights on strings, sufficient for separation. The source's weighted variant also makes lowering adjoint to $L$. See `GROTHENDIECK_HODGE_MOTIVES_RAZOR.md` in the supplied geometry study, lines 114 to 150.

### Two distinct gaps

In $H=\mathbb Q[h,e]/(e^2+h^2,h^2e)$ with $\int h^3=1$, the basis is $1,h,e,h^2,he,h^3$. The primitive starts $1,e$ have signed norms one. For $A=\mathbb Q[h]+\mathbb Q he$ the missing lower partner $e$ leaves $he$ invisible to all complementary image tests. Conversely take top degree two, $h^2=t$, $he=0$, $e^2=-t$, $\int t=1$, and $A=\mathbb Q[h]$. Image tests are perfect yet $e$ is absent even if $F$ acts by $3^r$ on each whole grade and the target is its $3^r$ eigenspace. Both examples are finite algebras, as in the same source, lines 152 to 163.

This argument extracts a finite defect as in L1 and separates by a positive form. It neither constructs L2 nor needs L4. L3 place lattices cannot substitute for realisation comparisons. For the standard conjectures one still needs the relevant geometric input, including algebraicity of the Lefschetz inverse and degree projectors where invoked, and primitive positivity on algebraic classes. Passing to the quotient cannot produce those correspondences. *The arithmetic tensor curve*, Part XXIX, lines 285 to 295 and 789 to 793, separately flags generation by cohomology of pairs and Tate twists and simultaneous rational identifications preserving the original periods at all places.

## 8. The guarded multi-place coercive uniqueness theorem

### What the four conditions say

Fix a set $X$ of admissible objects, a type $V$ of local records, a collector $C:V\to A$ and a transitive relation $\preceq$ on $A$. For $x,y\in X$ at each scale $n\in\mathbb N$ specify a finite rank $r_n\in\mathbb N$, floor $F_n$, record $v_n$ and budget $B_n$. Write $E_n=C(v_n)$. Dependence on the pair is implicit. Examples of $C$ are a weighted sum, a norm of a block vector and a count of distinct images. If the data descend only to a quotient, use that quotient for $X$.

| Pillar | Precise requirement |
|---|---|
| P1, detection | For $x\ne y$ and every $N$ there is $n\ge N$ with $r_n>0$. |
| P2, lower bound | At every active scale $r_n>0$ one has $F_n\preceq E_n$. |
| P3, comparison | At every active scale one has $E_n\preceq B_n$, for the same collector, pair and scale. |
| P4, strict separation | For $x\ne y$ there exists $N$ such that for every $n\ge N$, $F_n\not\preceq B_n$. |

**Theorem.** P2 to P4 force every distinct pair to have rank zero eventually. With P1 there is at most one admissible object.

**Proof.** Take the cutoff in P4. A positive rank at any later scale gives $F_n\preceq E_n\preceq B_n$, impossible by transitivity. A natural rank that is not positive vanishes. P1 now excludes the pair. Constructively the conclusion is $\neg(x\ne y)$. The equality form uses stability of equality under double negation, in particular decidable equality suffices. This is `extinction`, `noDistinct`, `master` and `masterDecidable` in `PillarIntersectionMaster.lean`. No object has been constructed.

Only activity survives from rank, and only the actual composite inequality survives from places. Even transitivity is needed just on the encountered triples. For arbitrary relations the two arrows $0\to1\to2$ without $0\to2$ disprove the theorem using constant rank one off the diagonal. No norm, topology, additive law or linear order enters this proof. In particular it does not derive the data from L1 to L4.

**Sharp scope of minimality.** The four named requirements are independent for this uniform inference. They are not the weakest possible hypotheses in all languages. The precise agreement needed is one common scale per distinct pair where extraction, both bounds and the incompatible budget hold. More generally, prescribe the active set $D$ and required gap set $G$ of scales for a proposed distinct pair. If $D\cap G\ne\varnothing$ it cannot survive. If they are disjoint take $r=1_D$, $F=1$, $B=1-1_G$ and $E=B$ on the two off-diagonals of a two-element space, with diagonal rank zero. Both bounds hold where required and the pair survives. Thus the intersection test is exact for free data. Cofinality meets every eventual tail. Two cofinal sets can miss each other, as even and odd scales show. This synchronisation condition is the reason that controlling a different sequence of approximants can be useless.

### Four independent failures

Use natural order, two distinct objects, rank zero on the diagonal, local records $(E,0)$ with sum as collector and the following constant off-diagonal values.

| Deleted condition | $r$ | $F$ | $E$ | $B$ | Failure |
|---|---:|---:|---:|---:|---|
| P1 | 0 | 1 | 0 | 0 | no observation |
| P2 | 1 | 1 | 0 | 0 | a visible null direction |
| P3 | 1 | 1 | 1 | 0 | local cost omitted |
| P4 | 1 | 1 | 1 | 1 | equality at the boundary |

Each row satisfies the other three conditions at every required scale. To exercise both comparison laws even in the first failure, set $(r,F,E,B)=(1,1,1,1)$ initially and $(0,1,1,0)$ thereafter on unequal inputs. This is `dropOneDelayed`. One early success cannot replace cofinal detection. The four basic witnesses are `dropOne` through `dropFour`.

**Useful quantitative form.** For a normed defect $z$, suppose finite measurements $P_n$ satisfy $\|P_nz\|\to\|z\|$. Let $a>b\ge0$, $e_n\to0$, and on active measurements suppose
$$
 a\|P_nz\|^2\le C(v_n)\le b\|z\|^2+e_n.
$$
Rank can be the dimension of the span of the single measured vector. The limiting gap is $(a-b)\|z\|^2>0$ for $z\ne0$, so $z=0$. With constant error $e\ge0$, taking limits along active scales gives $\|z\|^2\le e/(a-b)$, attained for a scalar identity measurement and lower charge at equality. If $a=b$ even the identity passes with zero error. This is a stability estimate, proved here by limits, beyond the formal order lemma.

### Reversal and dissipation

Two optional structures refine the comparison.

* **P5** denotes an identified two-sided symmetry on the tested data, with a specified control of the inverse in the relevant norm or lattice bounds.
* **P6** denotes validation of a finite numerical witness against the exact inequality, including the error from its realisation.

Let $iT=Ui$, $H i=E$. If $HU=H$ then $ET=E$. Even without invariance a left inverse $SUi=i$ with $H(Sy)\preceq H(y)$ implies $E(x)\preceq E(Tx)$ by substitution. A single strict loss in the sense $\neg(E(x)\preceq E(Tx))$ excludes that inverse. These are `noConservedLift` and `reversibleDissipativeSplit`. Neither proof needs injectivity of $i$. For finite energy smooth periodic unforced flow with periodic pressure, testing by velocity removes transport and pressure by integration by parts and yields $\frac12\partial_t\|u\|_2^2=-\nu\|\nabla u\|_2^2$. At time $(\log 2)/\nu$ the shear in §6 has multiplier $2^{-j^2}$. Its inverse gain $2^{j^2}$ rules out **any** uniform bounded inverse on that closed shear span. A single scalar multiplication by $1/2$ remains invertible with inverse 2. Thus neither all reversible maps nor all auxiliary spectral descriptions are excluded.

## 9. Incidence and procedure

**Reading the matrix.** Each row refers to the specific comparison described below. `LOAD_BEARING` means that deleting that requirement from the stated comparison invalidates the inference by the counterexamples in §8 or the numerical example below. `QUOTIENT_ONLY` means only a restricted finite-dimensional calculation or finite numerical record is being transferred. `OBSTRUCTED / NO_FORCED_LINK` means the proposed transfer fails or the stated evidence cannot force it. This is a matrix of proofs at the indicated scope. There is no inference of logical independence of conjectures, nor that every proof must factor this way. The executable checks the coding against column descriptions. Necessity comes from the mathematical counterexamples.

| Target | P1 | P2 | P3 | P4 | P5 | P6 |
|---|---|---|---|---|---|---|
| abc | LOAD_BEARING | LOAD_BEARING | LOAD_BEARING | LOAD_BEARING | OBSTRUCTED / NO_FORCED_LINK | QUOTIENT_ONLY |
| ERH | LOAD_BEARING | LOAD_BEARING | LOAD_BEARING | LOAD_BEARING | QUOTIENT_ONLY | OBSTRUCTED / NO_FORCED_LINK |
| Vojta | LOAD_BEARING | LOAD_BEARING | LOAD_BEARING | LOAD_BEARING | OBSTRUCTED / NO_FORCED_LINK | QUOTIENT_ONLY |
| Zilber-Pink | LOAD_BEARING | LOAD_BEARING | LOAD_BEARING | LOAD_BEARING | OBSTRUCTED / NO_FORCED_LINK | QUOTIENT_ONLY |
| Shtukas | QUOTIENT_ONLY | QUOTIENT_ONLY | QUOTIENT_ONLY | QUOTIENT_ONLY | QUOTIENT_ONLY | QUOTIENT_ONLY |
| Flow | LOAD_BEARING | LOAD_BEARING | LOAD_BEARING | LOAD_BEARING | OBSTRUCTED / NO_FORCED_LINK | LOAD_BEARING |
| Motives | QUOTIENT_ONLY | QUOTIENT_ONLY | QUOTIENT_ONLY | QUOTIENT_ONLY | OBSTRUCTED / NO_FORCED_LINK | OBSTRUCTED / NO_FORCED_LINK |

### Which comparison each row certifies

For an inequality use the set of possible **excesses**, adjoining zero. If many witnesses give one excess, retain a witness for each positive value, or work separately on each pointed two-element test. It is enough to exclude each positive value against zero. For two unequal values use the witness of the larger. A quantity such as a velocity, residue or orbit is extracted by its own lemma. Assigning rank one to the proposition that the desired theorem fails would supply no evidence. Fixed comparisons can be repeated at every scale after choosing their parameters. In that case P4 is a strict margin and has no asymptotic content.

1. **Radical.** In the Mason step fix the shortness budget $\ell$ and take excess over $R+\delta_F+\ell+1$. The extracted velocity spans a line. The local differential orders less allowances sum to at least this excess and bound $E=-\operatorname{avg}_w\log|x'|_w$ from below. The product formula gives $E=0$. The positive excess is the gap. The threshold and the shortness construction are prior inputs. The explicit slope constants are a finite P6 check. Permuting punctures does not supply a reversible digit evolution.
2. **Prime family.** In the open right half-strip take the pole part of the transformed logarithmic derivative at a hypothetical zero. Its residue has modulus $m|\widehat w(\rho)|>0$ by multiplicity $m$ and nonvanishing of the smoothing factor. The aggregate is the modulus of the residue after the permutation-character comparison. Holomorphy gives budget zero. For the on-line Artin pole test use the nonzero principal part, floor $-m\Re\kappa(\rho)>0$ for negative order $m$, aggregate the actual twisted smooth mean and use budget zero. Allowing a vanishing Mellin factor gives a concrete P2 failure, since multiplication by $s-\rho$ hides a simple pole. P5 applies only to the finite unitary action of §2. The analytic limits need no enclosure certificate.
3. **Vojta.** Outside the exceptional locus the coefficient $\phi(P)$ of the top form in the fixed transcendence basis is nonzero. Compare this same scalar using the local frames at all places. The negative log absolute values of this scalar, summed with local weights, are bounded below by the truncated excess after subtracting the allowed errors (the frame and Jacobian bounds of §3). The product formula caps the sum at zero. Missing a single independent direction makes the determinant zero. Two independent polar directions invalidate the simple-pole allowance. The explicit constants give finite arithmetic checks. The tangent construction has no required global inverse.
4. **Optimal points.** Take excess degree above a threshold for which $N>b(N)$. Detection gives the nonempty finite conjugate record in the measured set. Count **distinct images**. The lower bound $N$ requires conjugate stability and the degree comparison, the upper bound $b(N)$ requires the hull bound and incidence estimate, and the strict separation uses growth. Counting labels through a constant projection loses P2. Without the upper bound an orbit of size $N$ can persist. At $b(N)=N$ there is no exclusion. The full argument then counts again and descends as in §4. P6 concerns the scalar cutoff only. An inverse action on an orbit does not invert the passage to a quotient.
5. **Shtukas.** On the finite lattice interval quotient $C/B$, detect a difference between candidates by a nonzero image modulo their intersection. Its length is at least one and at most the length of the upper stable extreme modulo the lower. Coincidence makes that budget zero. The finite flag transport, its reversible Laurent change of basis over the fraction field and exact integral length calculation account for the other entries. This is a finite length argument. For clarity the measured length can be taken as that of $(L_1+L_2)/(L_1\cap L_2)$. It is a subquotient of the extreme interval. In the global manuscript the row and column comparison requires separate analytic hypotheses.
6. **Flow.** For two fixed-parameter corrections in the same contraction ball set $z=x-y$. Detect it by finite orthogonal projections on a complete Hilbert basis in a Hilbert norm formulation, or by its one-dimensional span in a Banach ball. The former gives $\|P_nz\|^2\le\|z\|^2=\|H(x)-H(y)\|^2\le q^2\|z\|^2$. The latter uses $\|z\|\le\|H(x)-H(y)\|\le q\|z\|$. The equality uses the fixed point equations. A hidden coordinate defeats detection, a singular lower form defeats coercivity, a residual in an untested equation defeats comparison, and the identity map defeats strictness. P6 is essential specifically for the inference from **reported** bounds. The same printed lower value 1 with unbounded error is compatible with true values 1 and $-1$. P5 fails for physical shear evolution by §8. The forced reachability reduction is outside this implication. It uses a compiler and trajectory separation. It is not an eighth instance of uniqueness.
7. **Motives.** In the realised numerical radical take the difference $a$ of two classes. Its nonzero primitive components supply the rank, sum of signed positive squares gives a positive floor, and $B(a,Sa)$ realises that sum. Numerical triviality makes its budget zero only when $Sa$ is an available test. The missing $e$ in §7 breaks precisely that comparison. The quotient supplies neither a dynamical inverse nor a numerical realisation contract.

### How the arguments move

| Argument | A. Change scale | B. Extract | C. Lower charge | D. Compare and cut off | E. Conclude |
|---|---|---|---|---|---|
| Radical | Witt depth and height threshold | short velocity | differential orders | weighted product and length | exclude height excess |
| Prime | stack windows | digit overlap, then pole order | local gain and nonzero Mellin weight | ladder, transform or smooth mean | exclude zeros off line and poles on it |
| Vojta | enlarge relation sizes | tangent basis | rank one polar determinant | local frames and global sum | truncate once per prime |
| Optimality | covers, sections and powers | conjugates | degree count | logarithmic incidence cutoff | bound optimal loci |
| Shtukas | move across cuts | successive quotients | positive length | invariant extremes | unique bounded lattice when equal |
| Flow | similarity period and mesh | constraints, coupled unknowns | form after elimination | exterior, errors and contraction | fixed-parameter correction, then separate existence argument |
| Motives | Lefschetz powers | primitive strings | signed form | complementary image tests | equality of kernels under the dimension condition |

The genuine economy comes when one upstream lemma supplies the **same typed input** to multiple downstream arguments. Full-norm digit control with compatible height estimates can be used twice. The short tangent theorem can be used for one velocity and again for spanning after additional work. In contrast, a certified Schur complement supplies no height law or conjugate count. For an explicit obstruction even to combining two valid inequalities, take records $(1,0)$, floor one and budget zero. Using the first entry for the lower estimate and the second for the upper estimate validates both individual comparisons and leaves the contradiction unavailable. Changing the collector changes the theorem.

## 10. Research tests and priorities

### Arithmetic and geometric bottlenecks

**Direction 1** in Frontiers asks for a direct multiplicative, restriction-monotone tensor functional satisfying the required symmetries over the relevant integer rings. On four labels the cycle metric gives opposite sum 4 against adjacent sums 2 and 2. The equilateral metric gives three sums of 2. The positive test supplies a distance table only. Extending it to all tensors with the functional laws is the hard part. This would replace the seed argument. It would leave the limiting volumes, separation, normal crossings comparison and orbit theorem intact.

**Direction 2** isolates the denominator and auxiliary-polynomial counts. A product-stable level obeys $p^j l_i+p^i l_j\le l_{i+j}$. Induction gives $l_i\ge i p^{i-1} l_1$. With $l_1\ge p$, the Gibbs estimate for coordinate $i$ is at most $1/(\beta i)$ using $e^t-1\ge t$. This upper estimate sums harmonically. The present gain grows logarithmically in Witt depth. Changing $2900/512$ to $93/16$ even worsens this ratio. A proposed escape has to price the low-coordinate pole conditions independently or bound the true rank of the combined rows. A sufficient target for this approach is $j/D\le C m^{-\alpha}$ with $\alpha>0$, simultaneous control of the rounding cost and polynomial depth and auxiliary parameters in $1/\epsilon$. A faster scalar count alone cannot supply the geometric or orbit inputs.

Thus a reconstruction from the scalar inequality would need to furnish at least the short spanning and rank-one polar Jacobian estimates of §3 **for this route**, and the complexity, conjugacy, counting and descent statements of §4. They are identifiable source ingredients, not missing declarations asserted to be absent upstream. The external semantic comparisons for general varieties and pure or mixed data are a distinct question.

**Exact small tests.** In the height calculation take weights $(2,3,2)$ and $r=6144$. At $h=16$ the gap $r(h-7)=55296$ exceeds $3000h=48000$. At $h=12$ the slope test passes. These are formal heights with no claim about arithmetic thresholds. In the proximity example let $h_D=m+a+3b/2$, $a,b\ge1$, $N^{(1)}=5/2$ and $\delta+\epsilon h_A+C=1/2+6/4+1=3$. Then $h_D-N^{(1)}\ge m$, with equality at $a=b=1$. The determinant and dyadic tests in §§3 and 4 check the two different reasons these reductions can work.

### Continuum and arithmetic realisation

**Direction 3** calls for non-number-field local lattices with a positive index and a slope improvement over the elementary rank bound. A flow mesh has neither property merely by being a family of local spaces. **Direction 4** allows exact identities to travel with their domains. The constrained Schur comparison and dense-core limit in §§6 and 8 provide a conditional continuum instance of the comparison. The reference collection cannot establish a first such instance or an arithmetic structure on velocity fields.

For a concrete test of the numerical chain take the free scalar pivot $-2$, coupling $(2,-2,0)$ and retained matrix with rows $(1,3,0),(3,1,0),(0,0,2)$. On the stationary graph $f=x-y$ the complement has leading minors $3,8,16$. Its excess over twice the identity is $(x+y)^2$. The full form subtracts $2(f-x+y)^2$. Thus the sign depends on the chosen section. A separate exact product example takes $b=4,k=n=3,w=6,W=15$ in §6. The maxima $27,11907$ fit. Reducing either width by one permits an incorrect sign. No production kernel is certified by this example.

For a frozen Newton correction take $F(x)=x-x^2-7/64$, centre zero, inverse derivative there 1, and radius $1/4$. The map $H(x)=x^2+7/64$ has $q=1/2$ by factorisation of a difference of squares, and $7/64+1/8<1/4$. The two roots $1/8,7/8$ demonstrate that uniqueness is local. Replacing $7/64$ by $3/16$ fails this sufficient bound even though $1/4$ is then a fixed point. An exercise in finite arithmetic is not an enclosure of the profile.

### Four next tests ranked by how directly failure can be checked

| Rank | Target and status | Required success | Kill gate |
|---:|---|---|---|
| 1 | Constrained elimination on a supplied failing front, **proposed** | Recover a lower form with a strictly positive retained margin including data error and a justified free graph | A certified negative retained vector refutes the bound. A wide enclosure only leaves it undecided. The replication report lacks the required failing entries. |
| 2 | Depth-two non-diagonal lattice comparison, **proposed** | With the same height and actual Rees maps, prove the four-way local gap nonnegative for the chosen family | Compare $5I$ and the matrix with rows $(3,-4),(4,3)$. Both have Gram $25I$, yet their elementary exponents at 5 are $(1,1)$ and $(0,2)$. A determinant-only rule fails already at depth one. |
| 3 | Two-centre pole rank for Witt depth at least three, **proposed** | Bound the actual joint rank uniformly for primes above the chart threshold, retaining a nonzero polynomial and the improved ratio | A full-column-rank minor kills that parameter choice. A rank loss at one small prime cannot establish uniformity. |
| 4 | Direct four-wire functional, **NO_FORCED_LINK** from the metric test | Extend the strict gap to a functional compatible with tensor products, restrictions and symmetries over each required ring | A single restriction increasing the functional or a product violating multiplicativity kills that construction. |

The ranking measures access to decisive tests. It predicts no dates for conjectures. The second test comes from Frontiers, opening experiments. A positive truncated index on a new base with a demonstrable improvement would still be required for Direction 3.

