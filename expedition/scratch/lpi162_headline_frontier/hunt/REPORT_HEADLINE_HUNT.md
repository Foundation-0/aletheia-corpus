# LPI-162 | Headline hunt • 19 December 2026

## What is actually proved

| Local source and declaration | Exact content | Dependency and evidence |
|---|---|---|
| T/Abc.lean, Theorems.abc_explicit | For n ∈ ℕ, positive a,b ∈ ℕ, a.Coprime b, a+b=c, write R=rad(abc), Dₙ=2^(2^(12n+89)), Kₙ=exp(Dₙ). Then c ≤ Kₙ R^(1+1/(n+1)). | Effective integer abc. No conjecture parameter. Local build, axioms and module replay receipts. |
| T/Abc.lean, Theorems.abc, abc_finite, abc_int | Every real ε>0 admits K at 1+ε. Only finitely many positive coprime exceptions with c>R^(1+ε). Signed nonzero version bounds max absolute value. | Use n+1 ≥ 1/ε for explicit positive version. |
| S/AbcSharp70.lean, Abc.Sharp70.at70, abc_explicit, fermat_last_theorem_sharp | For rational x≠0,1, h(x)≤2 logRadical(x)+2^(2^70). Same natural triple gives c≤exp(2^(2^70)) R². Positive FLT for N>2^(2^70)+6, upstream T/Fermat.lean uses 89. | Derived in upstream infrastructure, no ABC premise. Separate proof at exponent **2 only**. |
| N/Seed/Tensor/Duality.lean, rel_of_forall_lt | (∀ F : Functional K P, U ≤ F.logBounds → F p.1 < exp p.2) → p ≼ U | UNCONDITIONAL within the tensor model. Strict inequality for every admissible functional. |
| U/UniversalCurvatureRigidity.lean, Astra.universal_curvature_rigidity, digit_distance | Under X.HasFullNorm a V, b,c≤a, x,y corresponding digit points, any z, δ=⟪x,y∔z⟫−⟪x,y⟫−⟪x,z⟫≥0 and d(x,y∔z)²+2δ=haarSq b c+‖z‖²−2(⟪x,z⟫−⟪y,z⟫). | UNCONDITIONAL implication, uses upstream geometry. Setting z=0 gives exact isometry. |
| Same, haar_entropy_energy, tripod_ones, tripod_gram_not_psd | For uniform Z through which V factors, z=t•info X Z, t≥0, d²=haarSq+t²H(Z)−2t(M(b)−M(c)), zero iff x=y∔z. Tripod Gram tested on ones gives −3. | UNCONDITIONAL with stated hypotheses. CAT(0) alone fails the PSD test. |
| S/Erdos977OrderClass.lean, Erdos977.full_mass_of_abc, full_mass, erdos_977 | For a≥2, either sign and η>0, sum of log p over p exactly dividing aⁿ±1 above n^(2−η), divided by n, tends to log a. P⁺(2ⁿ−1)/n→∞. | VIA_ABC_LEAN. FullAbc premise discharged by Theorems.abc. radical_sq_dvd_mul_simple and simple_non_wieferich (odd primes) are elementary. |
| continuum@c73b51bb, studies/schur-green-information-bessel/SchurGreenMaster.lean, schur_green_information_bessel | For PD real block matrix [A C / Cᵀ D], H>0, G=inverse's leading block, S=response=G⁻¹, s=H−vᵀSv. Border PSD iff s≥0 iff residual PSD, det border=det(G)s=H det residual. At s=0, (Sv,−1) is a null vector. | UNCONDITIONAL finite-dimensional algebra. |
| incentre-lattices/results/rigidity-universal/{PROOF.md,universal_rigidity_check.py} | Finite equal-length stressed bars force PSD stress to vanish by trace. Fixed lattice, zero wavevector supports an SOS stress with constant displacement kernel. | Written proof and finite exact checks. Scope depends on boundary conditions. |

Paths relative to [REDACTED_SECRET:unix_home_path]/Projects. P = expedition/scratch/portal_lsernau_abc_lean, T = P/repo/src/Theorems, N = P/repo/src/New, S = P/astra_unlocks/STRIKES_LPI152, U = P/astra_unlocks/LPI153_UNIVERSAL_LAW. Upstream HEAD 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.

Verbatim from T/Abc.lean

```lean
theorem abc_explicit (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c) :
    c ≤ Real.exp (2 ^ 2 ^ (12 * n + 89)) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) :=
  Abc.le_exp_mul_radical_rpow n ha hb coprime add_eq
```

Law 4. The status here records local source plus prior receipts, without a fresh kernel run or a claim of external acceptance. P/LOCAL_LEAN_VERIFY_RECEIPT.md records standard axioms for abc, abc_explicit and abc_finite. P/astra_unlocks/LEANCHECKER_V436_RECEIPT.md reports module replay for Theorems.Abc. U/SUMMARY_MATH0_PR.md records a separate run of five modules at math0 PR 191, commit d9c06cf0ed2b203d11c71588fc41b3b15f3ef622. See also P/physics_continuum_bridge/lpi158_why_peel/SUMMARY_CONTINUUM_MASTER_PR.md. Other wrappers cited below were inspected as source unless separately indicated. VIA_ABC_LEAN means the proof uses the pinned arithmetic development, even if Lean exposes no conjectural premise. UNCONDITIONAL means independent of its abc inequality. Every new bound below is a proposed mathematical derivation awaiting formalization.

### Master theorem cross-checks

* The versioned math0 sources live at `git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 show d9c06cf0:studies/abc-curvature-rigidity/lean/UniversalCurvatureRigidity.lean` and siblings. Its namespace is **CurvatureRigidity**, while the scratch file uses **Astra**. P/blog_writeup/BLOG_CURVATURE_RIGIDITY_FINAL.md interprets them. N/Lift/DigitPoint/DigitFiltration.lean:328 requires compact support, finite dependence and profileInner a a ≤ ‖limitDigitFiltration a V‖² + ε², default ε=0. See N/Lift/FullNorm/Rules.lean, norm_sq_eq. With the same information hypotheses and H>0, height_rigidity gives (Δheight_Λ)² ≤ Λ²(haarSq−(Δmass)²/H). For a finite dominated family with profile Gram G and mass vector m, information_bessel gives Gw=m ⇒ wᵀm≤H with equality iff the positive digit combination equals the negative combination plus info. For pairwise orthogonal increments dᵢ of positive energy with sum ≤a, dirichlet_bessel and dirichlet_bessel_eq_iff give ΣM(dᵢ)²/⟨dᵢ,dᵢ⟩=Σ(ΔM)²/Δclock≤H with equality iff the corresponding weighted digit point equals info. S/BrownianGramDirichlet.lean, gram_eq_L_D_Lt, det_gram_pos, dirichlet_energy give G=L diag(δ)Lᵀ, det G=∏δᵢ and inverse energy Σ(Δv)²/δᵢ for positive increments with origin zero. These are abc-independent. zeta_witt_bridge requires an isometric digit chart, uniformity, digit tuple and support conditions.
* N/Seed/Diagonalization/NoVertexReduction.lean, exists_not_reducesVertices proves ∃g≥2, ¬∀ᶠ t atTop, ∀l, ReducesVertices (g^l) t (16^l*t). N/Seed/Uncrossing/ThinCycles.lean, diagonals_isAsympRestriction_sides places diagonal wires at cost 1+ε in the asymptotic relation generated by opposite sides at cost 1 for ε>0. Neither quantifies over Dirichlet coefficients. 
* S/ManyTermsUnlocks.lean, four_uniform covers primitive positive four-term Fermat sums for k=7 or k≥9. It uses abc_many_terms for k≥13 plus fermat_surface_effective for the remaining stated degrees. factorial_three_high gives finiteness of 1+a!+b!=y^k for 1<a<b and k≥4 using many-term abc. Integer abc alone does not supply these interfaces. In contrast sparse_overlap uses the three-set sum-product theorem independently of abc. For fixed n and field degree d, sufficiently large N, |X∩Y|,|B|,|C|≤N, B,C nonempty, 0∉Y∪C, L>0, |X+B|≤L|B| and |YC|≤L|C| imply |X∩Y|<L N^(1/(n+1)).
* The requested 25-commit math0 log at bb2f250 includes 3f92aaa and f4331b2. See math0/studies/strassen-positivstellensatz-converse/README.md, finite_power_catalytic_positivstellensatz for rational separation versus integer scaled domination on four-coordinate TensorProfile. expedition/cartography/UNLOCK_FRONTIER.md §§85–86 flags overlap realization and simultaneous constraints. A finite list of spectral points needs a completeness proof before it can discharge rel_of_forall_lt.

## Future-back ranking

Looking back from a hypothetical 2027, rank by the strongest additional statement a solver could actually certify, public significance, and distance from a checked interface. Each row below tests T1 historical obstruction, T2 what the label hides, T3 exact implication, T4 a failure test and delivery estimate. Estimates are person-days with working imports, not measured build times. Classical implications and independent formalizations carry no priority claim.

### 1 • Explicit Silverman count in every base | VIA_ABC_LEAN

**T1–2.** Wieferich's 1909 congruence is a rare lifting phenomenon. [Silverman's result and later extensions](https://arxiv.org/abs/2503.19144) concern a logarithmic count. T/PrimeFactors.lean:20 already has infinite_non_wieferich. Even the local near-total log mass for one index does not count distinct primes across indices.

**T3.** Let a≥2, L=log a, M≥1 integer, W(X) count odd primes p≤X with p∤a and a^(p−1)≢1 mod p². Target the finite inequality
     
    W(a^M) ≥ (M+1)/6 − 2 − (4D₁/3 + log 2)/L.

1. For k=1,…,M set V=a^k−1. Let Sₖ be the odd primes exactly dividing V. From 1+V=a^k, log rad(V)≥(2/3)(kL−D₁)−L. Since rad(V)² divides V times the simple product, Σ_{Sₖ}log p ≥ kL/3−4D₁/3−2L−log 2. This includes V=1.
2. For each p in the union let d=ord_p(a). Each contributing k is a multiple of d. Thus occurrences times log p ≤ ⌊M/d⌋ dL ≤ ML, since p≤a^d−1. Every such prime qualifies by simple_non_wieferich.
3. Sum step 1, swap the finite sums and divide by ML. For X≥a set M=⌊log X/L⌋. In particular W(X)≥log X/(12L) once log X≥12(2L+4D₁/3+log 2). More generally exponent r gives slope (2/r−1)/2 in M, so any fixed 1<r<2 suffices, and the liminf relative to log_a X is ≥1/2 by taking r↓1.

**T4.** New module WieferichCount.lean importing the S order-class file. Reuse radical_sq_dvd_mul_simple, simple_non_wieferich with plus=false, orderOf_dvd_of_pow_eq_one, and Finset.sum_comm over the biUnion. Copy the private cast_pow_one argument locally. Test p=2 exclusion, a=2,k=1 and repeated p=3 for a=2. A count of order log X gives no positive prime density. Estimate 2–4 days.

### 2 • Infinitely many nonintegral prime coefficients in the actual Selberg construction | UNCONDITIONAL structural lemma

**T1–2.** [Henriksson's construction](https://hexagonmath.org/pdf/2612.03876v1) challenges rigidity from analytic axioms. In expedition/scratch/lpi161_strike2_and_portals/selberg_audit/SelbergZerosFull.lean (F below), SelbergZeros.counterexample has a ζ branch and Paper.degree25_counterexample a ζ²⁵ branch. The latter alone cannot prove nonintegrality. The sibling SOP27_WHY_PEEL_LPI161.md motivates a hypothesis without proving its necessity or sufficiency. Ordinary-point FE needs comparison to the intended meromorphic statement. The receipt is a source scan. F also has raw_mul, so dismissing multiplicativity is unsafe.

**T3.** New target for **each** Realization A and fixed point u with ‖u‖≤1/10 and C.T(C.seed u)=u, with the typeclass hypotheses of Realization.member. Infinitely many primes have 0<|a(p)|<1 where a=A.read(C.coeff u). This is a separation from rational-integer prime coefficients for this family.

1. F:1946–1989, Realization.param, Correction.atom_bound, A.recipe and Recipe.at_prime give a(p)=tₚ=A.param u p with |tₚ|<1 outside finite S. Use the strict estimate before param_bound weakens it. Hence only finitely many nonintegral prime coefficients would force finite support T of t.
2. If T is finite, multiply out the finite factors for Re s>1 using Member25's construction with **the same recipe** and P(t,X)=1−tX+tX²⁴−X²⁵. Obtain
     
       F(s) ∏_{p∈T} P(tₚ,p^(−s)) = ζ(25s) ∏_{p∈T}(1−p^(−25s)).

   Here F(s)=A.FN u s. Outside T the Euler factors agree since P(0,X)=1−X²⁵. Use Recipe.expansion with the theta construction, preserving parameters when extracting HasProd. No Euler product continuation is assumed.
3. Multiply by 25s−1 and use analytic uniqueness with the regularized zeta function (F:6006), or continue on ℂ minus 1/25 and take the limit there. Entirety from A.member makes the left zero at 1/25. The right becomes ∏(1−1/p)>0. Contradiction.

**T4.** SelbergTail.lean, 4–8 days. First ship the finite-support pole lemma. Thread the strict result through lemma51_of_inputs at F:2849 and the disk estimate without erasing the witness. Existence with off-line zeros on that branch additionally needs ShortIntervalPrimes. F has Perron.short_intervals from Zeta.ZeroFree, and T/Riemann.lean has Theorems.riemannHypothesis. Match the ζ definitions and s=1 separately before claiming that composition, or state the prime input. The structural proof uses no abc. Nonzero small algebraic integers exist, e.g. √2−1. A fixed field and uniform conjugate bounds would require a separate argument. No converse for arithmetic GRH, no universal dichotomy and no inference of a full-norm chart from integrality.

### 3 • Brocard–Ramanujan with an explicit exclusion interval | VIA_ABC_LEAN

**T1–2.** Factorial valuations overwhelm individual congruences. [Brocard's 1876 question and Overholt's 1993 implication](https://mathworld.wolfram.com/BrocardsProblem.html) distinguish classification from finiteness. T/PrimeFactors.lean:101 already has brocard_finite. A [December preprint](https://hexagonmath.org/pdf/2612.02373v1) reports a classification with separate checks. Treat this as an independent explicit corollary.

**T3.** Write n!+1=m²=H. A clean cutoff is **n≤D₁=2^(2^101)**.

1. T/Bridge/Radical.lean, radical_factorial_le and radical_mul_pow_le give R≤4^n m. Thus H≤K₁(4^n m)^(3/2), so H≤exp(4D₁)4^(6n).
2. If n>D₁ then n≥2^65. The last ⌈n/2⌉ factors each exceed or equal 2^64. Hence log n!≥32n log 2≥16n, using log 2≥1/2.
3. Yet log H≤4D₁+6n log 4<16n using log 4≤2. Contradiction. More generally for n!+b=m² with b>0, g=gcd(n!,b), divide through by g. The radical is ≤4^n m b/g, so H≤exp(4D₁)4^(6n)b^6. Thus log b≥(4n−4D₁)/6 in the same large range.

**T4.** BrocardBound.lean, 1–2 days. Prove the lower product by factorial recursion from ⌊n/2⌋, then cast and take logs. Prove the threshold symbolically by monotonicity, never unfold D₁. Test known n=4,5,7. Any fixed radical exponent r<2 leaves H^(1−r/2) on the left, which suffices for finiteness with existential K. Sharp70 leaves no saving. This cutoff is beyond enumeration.

### 4 • Explicit Hall and weighted Pillai | VIA_ABC_LEAN

**T1–2.** Near collisions of squares and cubes lack a uniform elementary gap. T/PerfectPowers.lean:22,45,61 already gives pillai, pillai_perfect_powers, hall with existential constants or finiteness. A [recent Pillai preprint](https://hexagonmath.org/pdf/2612.02411v1) also reports much smaller bounds for special cases. Aim for one explicit coefficient-sensitive lemma.

**T3.** For U=A x^p, V=B y^q positive unequal integers with positive coefficients, put M=max(U,V), k=|U−V|, g=gcd(U,V), σ=1/p+1/q, r=(n+2)/(n+1).

1. The reduced smaller term plus k/g equals M/g and is coprime to k/g. Its triple radical is ≤ABxy k/g≤AB M^σ k/g by prime support. Hence M^(1/r−σ)≤exp(Dₙ/r) ABk since g^(1/r−1)≤1.
2. Hall takes A=B=1, p=3,q=2. For 0<ε≤1/2 choose n≥4 with 3/(n+2)≤ε. Then |x³−y²|≥exp(−Dₙ/r)|x|^(1/2−ε) for unequal powers. Use |y| and handle x≤0 or y=0 directly. For ε>1/2 use integrality for |x|≥1 and Lean's real power convention at zero. The constant at ε=0 is outside this proof.
3. For p,q≥2 except (2,2), σ≤5/6. At n=5, 1/r−σ≥1/42, hence **M≤exp(36D₅)(ABk)^42**. For bases≥2 each exponent ≤log₂ M. Unweighted square-square gaps factor as (x−y)(x+y)=k. Arbitrary weighted square-square equations can have Pell families.

**T4.** PowerGap.lean, 2–4 days. Adapt T/Bridge/{SmallRadical,CubeSubSquare,Radical}.lean, in particular radical_pow_le_rpow_inv. Split by larger side, preserve g until after taking the r-th root. Test U=8,V=4 and 9,8. The strict threshold is r<6/5 for the worst gap, with n=4 yielding equality.

### 5 • Uniform Fermat–Catalan height certificate | VIA_ABC_LEAN

**T1–2.** Fixed signatures and uniformity over variable signatures are different. T/Fermat.lean:32,49,59 already gives fermat_catalan, generalized_fermat with fixed positive coefficients, and beal_finite for **power values**. [Beal status](https://mathworld.wolfram.com/BealsConjecture.html) reports a separate [December 14 proof](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf). Reusing this pin alone gives no such classification.

**T3.** Let A=x^p,B=y^q,C=z^r be positive, gcd(A,B)=1, A+B=C.

1. Sort positive exponents i≤j≤k. Under σ=Σ1/i<1, if i=2 then j=3 forces k≥7, j=4 forces k≥5, j≥5 gives σ≤9/10. If i≥3 exclude (3,3,3), giving ≤11/12. Thus σ≤41/42.
2. R≤xyz≤C^σ. At n=41, 1−(43/42)(41/42)=1/1764. Therefore log C≤1764D₄₁. At n=40 the worst saving vanishes. For Beal, eliminate (3,3,3) via FLT for 3, then n=11 gives 1−(13/12)(11/12)=1/144 and log C≤144D₁₁.
3. Exponents on bases ≥2 are at most the log bound divided by log 2. If all bases≥2 and min exponent≥7, Sharp70 instead gives log C≤7·2^(2^70) since σ≤3/7. Upstream and sharp diagonal FLT thresholds are in the inventory.

**T4.** FermatHeight.lean, 1–3 days. Follow T/Bridge/FermatEquation.lean and P/fc_wt_fermat_catalan/FormalConjectures/Wikipedia/FermatCatalanConjecture.lean, replace the existential constant by abc_explicit and check the rational margins with norm_num. Test (2,3,7), (3,3,4) and unit bases. An unbounded dummy exponent on 1 does not change the triple. [Other reported bounds](https://mathworld.wolfram.com/Fermat-CatalanConjecture.html) preclude a casual priority claim.

### 6 • Explicit S-unit heights, Roth and effective Mordell | VIA_ABC_LEAN

**T1–2.** Finiteness need not supply a height cutoff. The challenge after [Elkies's abc route](https://amosturchet.github.io/0812-consequences/index.html) is certifying the input model and constants. T/AbcNumberField.lean:60,103 supplies abc_numberField_explicit and unit_equation_finite. Start with the S-unit case.

**T3.** For a,b≠0 in a number field K of degree d, ax+by=1 in S-units, take T=S∪supp(a)∪supp(b), support meaning nonunit finite valuations.

1. u=ax and 1−u=by are nonzero and units outside T, giving logRadical u≤R=Σ_{v∈T} log Norm(v) (safe unnormalized bound).
2. For r=1+1/(n+1) set B=r(R+log rootDiscr K)+2^(2^(((d+3)!)^160 (n+2)^2)). Apply the explicit theorem separately to u and 1−u. Both log heights are ≤B.
3. h(x)≤B+h(a), h(y)≤B+h(b) by division. Over ℚ each reduced numerator in absolute value and positive denominator is at most exp of its height bound.

**T4.** UnitHeight.lean, 1–2 days. Extract the support proof in unit_equation_finite before Northcott. T/Roth.lean:81 roth_effective already gives |α−q|>y^(−2−1/(t+1)) for q.den≤y and real root α of a degree d≥2 integer polynomial irreducible over ℚ, once log y≥2^(9·2^64(t+1)^4(⌊log₂(d(t+1))⌋+2)^3)(1+log‖f‖₁). T/Mordell.lean:169 mordell_superelliptic_effective bounds max(h(x),h(y)) for y^N=f(x), squarefree f, (N−1)deg f>2N, δ≥max(N,deg f), coefficient heights ≤H by (15δ)^(2·10^8)(H+log rootDiscr K)+(15δ(1+log d))^(10^15). See also T/SharpMordell.lean, sharp_mordell_explicit. These use deeper pinned results. A general curve-to-model algorithm is a separate project.

### 7 • Granville squarefree values | VIA_ABC_LEAN, longer route

**T1–2.** [Granville](https://dms.umontreal.ca/~andrew/PDF/polysq3.pdf) and [Poonen](https://math.mit.edu/~poonen/papers/sqfree.pdf) identify large prime squares as the hard step. Require nonconstant f∈ℤ[X], squarefree over ℚ and no fixed prime-square divisor. The blanket claim about all degree ≥4 polynomials misses both reducible special cases and obstructions such as 4(X⁴+1).

**T3.** Put ρ(p²)=#{r mod p² : f(r)=0 mod p²}. Target density ∏p(1−ρ(p²)/p²)>0.

1. CRT gives density ∏_{p≤M}(1−ρ(p²)/p²) for avoiding the finite set. Outside primes dividing the discriminant or leading coefficient, simple lifting gives ρ(p²)≤deg f, so the product stays positive.
2. For M<p≤X count at most deg f times Σ(X/p²+1)≤deg f·(X/M+π(X)) for M beyond bad primes. Divide by X then take limits.
3. Required large-prime lemma for each fixed f and every δ>0, eventually #{1≤n≤X : f(n)≠0, ∃prime p>X, p²∣f(n)}≤δX. Add the finitely many roots separately. This completes the squeeze.

**T4.** SquarefreeSieve.lean via ZMod, CRT and Hensel lifting, 5–10 days for steps 1–2. Step 3 needs the actual Granville auxiliary polynomial and sieve argument, likely weeks. A pointwise lower bound rad f(n)≫n^(d−1−ε) still permits primes up to order X^(1+ε). Do not mark this a three-lemma immediate win.

## Remaining candidates and failure tests

* **Szpiro** already explicit in T/Szpiro.lean:51 szpiro_explicit. For W over ℤ, Δ≠0, minimal over every ℤₚ, max(|c₄|³,c₆²,1728|Δ|)≤2^(2^(2^(12n+150))) Norm(tameConductor)^(6+36/(n+1)). Verify the conductor convention before changing it.
* **Erdős–Woods** already in T/PrimeFactors.lean:73,93 erdos_woods, erdos_woods_finite. Some common k distinguishes all positive x,y via prime supports at offsets 0…k, with finitely many distinct collisions for 0…2. Neither yields injectivity at k=2. **Erdős–Moser** has variable summand count, no uniform radical saving here. **Erdős–Selfridge** for consecutive products is already classical. For three primitive perfect powers in arithmetic progression A+C=2B use R≤2xyz after reduction, obtaining a height bound if the reciprocal sum is uniformly below one. Three squares have no such margin. Products along progressions are a different equation.
* Check the precise prompts in P/_sources/formal-conjectures/FormalConjectures/ErdosProblems/{397,686,977,195,243}.lean. **397** equates products of central binomials, lacking a small-radical sum. **686** asks existence of a ratio of disjoint consecutive products, not a finiteness assertion. **977** Mersenne is already in S, the factorial variant in P/math0_fast_push/studies/abc-erdos-closures/lean/FCBridge.lean, Erdos977.erdos_977.variants.factorial. **195** is monotone progressions in permutations of ℤ, with no tensor encoding here. **243** asks eventual Sylvester recurrence from rational reciprocal sum and near-squaring, requiring control of denominator cancellation. These are fit assessments, not live database status.
* **Hidden unconditional test.** Under sparse_overlap take X=Y=B=C=A, |A|=N, 0∉A. Then max(|A+A|,|AA|)>N^(2−1/(n+1)) for sufficiently large N at fixed degree. This is a direct specialization of the upstream result. No new endpoint follows by letting n depend on N. For a spectral proposal first supply actual digit profiles, support and full norm, then compute G,m,H and test H−mᵀG⁻¹m by rational elimination for rational PD G. Negative slack rejects that realization. Positive slack cannot supply it. Likewise a thin-cycle or Strassen transfer needs an order-preserving encoding and strict bounds on every functional. No direct GRH or new classical knockout survived these tests.

## Wave 2 • independent assignments

1. **Strike 1** delivers WieferichCount.lean with the finite M bound first, then the real X corollary. Acceptance requires the multiplicity estimate on distinct primes.
2. **Strike 2** delivers SelbergTail.lean in Henriksson's environment. Prove the finite-support pole contradiction and fixed-point corollary, then preserve that witness to the disk step. Keep the prime input visible.
3. **Strike 3** delivers BrocardBound.lean using symbolic powers and the factorial lower bound. Next share the gcd reduction with PowerGap.lean.
4. **Optional parallel strike** delivers FermatHeight.lean using n=41,11. Independently check the rational exponent gaps, then port UnitHeight.lean.

Use Lean 4.36.0 at the pin for abc modules. Require statement review, clean elaboration and named axiom receipts before promoting proposed results. No new kernel run was made in this hunt.
