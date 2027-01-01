# What the jets prove, and where the arithmetic enters

**LPI-476 · Strike 8A · SOP-27 · standalone Lean 4.37.1**

There is a useful obstruction inside the proposed synthesis. On a compactly supported dilation orbit, the **signed sum of all modification degrees is zero**. A leg can carry positive multiplicity and have zero net degree. Consequently, even perfect control of the multiplicities cannot by itself certify the positive observation required in the master engine. A proof must exhibit a specific test, a surviving defect and a budget for that test. The distinction matters both for zero detection and for attempts to transfer the argument to other problems.

The supplied announcement motivates an investigation of abc and Szpiro, effective Roth and Subspace, effective Mordell and Shafarevich, Vojta and Bombieri–Lang, mixed Shimura unlikely intersections, absolute shtuki, L-functions and Skolem. This report examines the interfaces that can be reconstructed for the last three and for the Subspace input. The quotation does not identify a converse theorem, specify a vertical line or give an elliptic curve proof. The route below is a sufficient conditional construction. It makes no claim of recovering unpublished steps.

## Reading the evidence

All local paths in this report start in `scratch/sprint_dec24/`. The PR receipts in `pure_math_physics/` locate the following comparison sources. The proofs here use no imports from them.

| Source and pin | Checked local content | Permitted use |
|---|---|---|
| [definition#73](https://github.com/[REDACTED_SECRET:private_org_ref]/pull/73) · `fd043ce1` | `p1_p2_p4_master_engine_neon_swarm/P124MasterEngine.lean:247–307` and `:344–360` | Rational gap, two-sided estimate, finite quantum |
| [definition#72](https://github.com/[REDACTED_SECRET:private_org_ref]/pull/72) · `eebea2d6` | `vibe_swarm_ultra_headliner_definition_pillar_intersection/PillarIntersectionMaster.lean:9–56` and `:84–145` | Rank, floor, collection, upper estimate and separation, with independence tests |
| [math0#619](https://github.com/Foundation-0/math0/pull/619) · `d98a8621` | `vibe_swarm_ultra_headliner_ns_motives_bridge/MotivicCoercivityRealizationBridge.lean:13–45`, `:122–163` and `:200–206` | Descent through observations and a Schur complement on a specified slice |
| [gln at the Door 7 pin](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) | Under `portals_dec29_gln_pnp/shtuka_legs_door/`, inspect `raw_shtuka_src/Results_Clauses_Shtukas_Defs.lean:14–18,60–67,221–230` and `raw_shtuka_src/Motives_Statement_RepresentationHasShtuka.lean:30–56` | Two distinct structures. See also `PI_UPLOADED_SHTUKA_EXPOSITION_TRANSCRIPT.md:18–32` and `door7_cross_repo_convergence/DOOR7_CROSS_REPO_ABC_GLN_CONVERGENCE_REPORT.md:219–240` |
| Herbert, §9, local LPI-475 copy | `herbert_bsd_zenodo_25838980/zenodo_files/repro/Continuity_and_the_BSD_Problem.tex:354–383` | Good-prime diagonal model, exact threshold and regularization |
| Buckmaster Stage 13 local abstraction | `buckmaster_nye_strike1_stage13_astra/Stage13EliminationCert.lean:399–411,524–560` and `STAGE13_DEEP_SOLVE.md:75–108` | Signed finite elimination under stated assembly and coverage hypotheses |

**Trust boundary.** “Checked here” below means a theorem in [the companion Lean file](StepanovShtukaSkolemMotivesBridge.lean). The rank valuation, arithmetic height bounds, analytic interpretation and any correspondence between those external sources stay visible as inputs. An external replay of a different Lean development has a different dependency graph. The [R4 verifier](verify_stepanov_shtuka_skolem.py) is a separate set of exact finite tests. Its output cannot establish an asymptotic assertion.

For the non-vacuity checks, see `StepanovShtukaSkolemMotivesBridge.lean:483` for a signed crossing, `StepanovShtukaSkolemMotivesBridge.lean:901` for a mixed infinite and finite zero set, and `StepanovShtukaSkolemMotivesBridge.lean:1273` for a model with an active off-line test. The central positive-series calculation starts at `StepanovShtukaSkolemMotivesBridge.lean:1426`.

## Peel 1 · Why Stepanov is usable before a global trace formula

### Why does high order help?

For a divisor of poles of degree $B$ on a smooth projective curve, a nonzero rational function with these pole bounds has an effective zero divisor of degree at most $B$. On $N$ distinct rational points with order at least $M$ this gives $NM\le B$. Closed points of higher degree must be charged with their residue degrees. In a local parameter $z$, order at least $M$ means the coefficients of $1,z,\ldots,z^{M-1}$ vanish. Hasse derivatives read these coefficients even in small characteristic. Differentiating $z^p$ in characteristic $p$ shows why ordinary derivatives can lose information. See [Kedlaya, chapter 5](https://kskedlaya.org/weil-cohom/chapter-5.html) and [Kowalski, §4 on Stepanov](https://people.math.ethz.ch/~kowalski/exponential-sums-elementary.pdf#page=54).

**Why can a section exist?** An evaluation map with $r$ scalar constraints on dimension $d>r$ has nonzero kernel. The useful construction makes many local conditions follow from a smaller family of identities, for instance via $x^q=x$ at rational points. Merely imposing $NM$ independent conditions on polynomials of degree $\le B$ would require $B+1>NM$ and recover no improvement. One must also exclude the possibility that every nonzero coefficient vector found gives the zero function after restriction. That is the purpose of the explicit realization input to `BinaryJets.stepanov_elimination`.

**Checked here.** `SectionDivisor.order_upper` counts occurrences in a zero divisor exactly once using distinctness, and `stepanov_vanishing_bound` combines the two bounds. `BinaryJets.auxiliary_section_exists` enumerates the $2^d$ binary vectors, finds a collision in $2^r$ outputs and subtracts the two inputs by XOR. It works for every binary matrix, including dependent rows. The rows $1101,0111$ annihilate $1110$. The proof of the geometric degree budget is external to the divisor model.

### Why do flags remember the right local quantity?

Take a common terminal step $P^h=Q^h=0$ and $P^0=Q^0=D$. Put $U_{ij}=P^i\cap Q^j$ and $d_{ij}=\dim U_{ij}$. For $k\ge i,\ell\ge j$, set $A=U_{kj}$ and $B=U_{i\ell}$. Then $A+B\subseteq U_{ij}$ and $A\cap B=U_{k\ell}$. Rank inclusion–exclusion gives

$$d_{kj}+d_{i\ell}=\dim(A+B)+d_{k\ell}\le d_{ij}+d_{k\ell}.$$

For adjacent indices the slack is exactly
$$m_{ij}=\dim\big(U_{ij}/(U_{i+1,j}+U_{i,j+1})\big)
=d_{ij}-d_{i+1,j}-d_{i,j+1}+d_{i+1,j+1}\ge0.$$

This explains the sign and why conversion to a natural multiplicity loses nothing. `RankedLattice.rank_rectangle` uses the valuation identity and order laws, without a rectangle premise on the flags. `SubspaceFlags.grid` yields the finite matrix, including terminal zeros and both decreasing edge profiles. `JetGrid.m_exact` justifies natural subtraction. The lattice interface abstracts the dimension formula for vector spaces. It does not axiomatize this mixed difference for arbitrary flags.

**Why two conservation statements?** Summing a row gives $d_{i0}-d_{i+1,0}$ and a column gives $d_{0j}-d_{0,j+1}$. The zeroth and signed first moments of $\biguplus_{i,j}\{j-i\}^{[m_{ij}]}$ are therefore

$$\sum_{i,j<h}m_{ij}=d_{00},\qquad
\sum_{i,j<h}(j-i)m_{ij}=\sum_{j=1}^{h}d_{0j}-\sum_{i=1}^{h}d_{i0}.$$

The two terminal terms vanish. These are `JetGrid.conservation` and `JetGrid.relative_position_shift`. For complementary middle steps of dimensions one and two in dimension three the type is $[-1,1,1]$, with mass three and shift one. The formula is a determinant-degree identity with the stated sign convention. A Harder–Narasimhan polygon also needs subobject degrees. An Arakelov degree needs place weights and metrics.

### Why does the signed degree fail as a global detector?

In `ShtukaCondition` the subgroup of positive dilations is dense, the flag is trivial outside a compact interval and locally constant from the left. For sufficiently small admissible $t>1$ choose disjoint leg intervals $(a_i,ta_i]$. In each the pair $(T(\mu/t),T(\mu))$ has prescribed type $\lambda_i$. Elsewhere it is unchanged. Fix an orbit $\mu_k=t^k\mu_0$. Each interval contains exactly one orbit point by the half-open convention. The endpoint flags at sufficiently negative and positive $k$ are both trivial. Writing $e(P)=\sum_{j\ge1}\dim P^j$ gives

$$\sum_i\sum_{v\in\lambda_i}v
=\sum_k(e(T(\mu_k))-e(T(\mu_{k-1})))=0.$$

Only a finite walk contributes. `DegreeWalk.total` and `DegreeWalk.cancellation` check this last finite step and force a negative shift if a closed walk contains a positive one. Selection of the orbit from the real dilation data is a mathematical argument here. The one-line flag on $(b,a]$ enters with $+1$ and exits with $-1$. Even a single pair of distinct intermediate lines in dimension two has type $[-1,1]$ with zero shift. Identical lines have type $[0,0]$ and the same mass and shift.

The other layer, `ShtukaOf`, uses the real-indexed flags in the ranked lattices of the Gaussian tensor geometry of $W$ on reductions of $\mathbb Z_\ell[\rho(G_K)]$. It asks for low height, comparison under small rescaling, local lattices, two-sided Frobenius transport, short Frobenius vectors, generic uniqueness and compatibility with multiplication and trace duality. The generic equality in this statement need not imply pointwise constancy on a leg interval. A transfer needs an actual map respecting reductions, ranks and exceptional sets. Neither the inspected definitions nor our finite walk provide that map.

### Why is there still an arithmetic strategy?

A concrete prototype already exists for a nonzero $a\in\mathcal O_K$. With the usual archimedean multiplicities,
$$\sum_{\mathfrak p}v_{\mathfrak p}(a)\log N\mathfrak p
=\log |N_{K/\mathbb Q}a|
=\sum_{v\mid\infty} n_v\log|a|_v.$$
Many finite-place divisibilities force a large archimedean charge. A short auxiliary section can give an opposing upper bound. For higher-rank systems one would need a suitable nonzero determinant or intersection, control of denominators, a small-height construction and an arithmetic Bézout or slope inequality with quantified errors. The Gaussian tensor setting suggests where to seek these bounds. Finite jet counting by itself supplies none of the global constants.

A cohomological approach over a finite field has a global Frobenius, a trace formula and a route to purity. Over $\mathrm{Spec}\,\mathbb Z$ these ingredients cannot simply be identified with an infinite list of independent local Frobenii. The advantage of the auxiliary-section approach here is the finite comparison one can actually prove. Weil-style positivity and intersection inequalities can still influence the comparison.

### Why the prime diagonal specifically fails

Herbert’s direct good-prime blocks are $p^{-s}\operatorname{diag}(\alpha_p,\beta_p)$ with both root moduli $\sqrt p$. Thus, for $\sigma=\Re s$ and $m\ge1$,
$$\|T_E(s)\|_m^m=2\sum_{p\ {\rm good}}p^{-m(\sigma-1/2)},\qquad
T_E(s)\in S_m\ \Longleftrightarrow\ \sigma>\tfrac12+\tfrac1m.$$
At exponent $\le1$ the reciprocal-prime sum is a divergent lower bound, unchanged in this respect by finite exclusions. Above one the block at each prime in $[2^k,2^{k+1})$ costs at most $2\cdot2^{-ka}$ for $a=m(\sigma-1/2)>1$. There are at most $2^k$ slots. This yields a summable geometric majorant. The openings are $3/2,1,5/6$ for $S_1,S_2,S_3$. At one the squared singular values have a harmonic prime tail. The cubic sum converges. Also $\|T_E(s)\|<1$ for $\sigma>1/2$, so $I-T_E(s)$ is invertible there. The third regularized determinant has no central zero. The trace-class determinant where defined gives the reciprocal good-prime product. This obstruction concerns this model alone.

**Checked here.** `PrimeDiagonal.Schatten` uses a uniform rational bound on all finite dyadic sums of rational lower approximants. For nonnegative real block moments this is equivalent to bounded partial sums by finite simultaneous approximation and cofinality of dyadic cutoffs. `PrimeDiagonal.schatten_iff` derives the open threshold for every positive integer $m$ from `PrimeReciprocalDivergence` and the pointwise `HasseBlockComparison`. No convergence criterion is an input to the latter. Rational cuts allow irrational real parts. At $\sigma=1$, `centralBlocks` encodes the exact moment by $0\le q,\ p^m q^2\le4$ at a good prime. `central_exact` needs just positive support and reciprocal divergence. `central_cubic_summable` works for any Boolean support using $2^k(3/4)^{2k}\ge1$. No analytic library identifies this positive-series model with a Hilbert-space operator in Lean. Module A has no dependency on these analytic inputs.

### Exact operator map into the two master engines

For one finite test choose neutral rank $b$, excess $d=(\sum m_{ij}-b)_+$, observed shift $u=\sum(j-i)m_{ij}$ and budget $B$. Let $\omega,\gamma>0$ and $0\le\epsilon<\omega\gamma$. Put $\delta=\omega\gamma-\epsilon$. Here $d$ is the defect in a row, distinct from the degree of an L-function.

| Role | Comparison in #73 | Restricted row in #72 | What needs proof at a leg |
|---|---|---|---|
| P1 | Detect with distance at least one | Positive integral rank | A tested discrepancy forces actual excess over $b$ |
| P2 | $\omega\gamma d\le u$ when active | Floor below collected value | A choice of test giving a signed positive lower bound |
| P4 upper estimate | $u\le B+\epsilon d$ when active | P3, collected value below ceiling | An independent capacity bound, with all local and metric errors |
| P4 separation | $B<\delta$ at unit quantum | Ceiling strictly below floor for $d\ge1$ | A strict residual gap on the same test |

The **exact isomorphism** at fixed parameters is
$$(d,u,B)\longleftrightarrow(d,\omega\gamma d,u,B+\epsilon d).$$
The right side is restricted to the prescribed floor and retains $d$. The inverse subtracts $\epsilon d$ from the ceiling. `P124Row.join_split` and `PillarRow.split_join` prove both round trips. `P124Row.strict_separation` identifies the exact condition $B<\delta d$. `JetTest.identical_rows` proves equality of the rows computed by multiplicities and boundary degrees. The map from flags to rows loses data, as the two-line example shows. The isomorphism concerns comparison data only. The full #73 theorem about arbitrary late scales also needs late detection. Our application uses its finite-scale variant.

**Why strict?** The two estimates force $\delta d\le B$. At $d=1,u=1,\omega=\gamma=1,\epsilon=1/4,B=3/4$, both inequalities hold with equality on the crossing flags. `Controls.sharp_threshold` checks the counterexample to weakening the strict gap. In the divisor problem take $d=N,\omega=1,\gamma=M>0,\epsilon=0$ and $u$ the total order at the chosen points. This gives $MN\le B$ directly. If targeting $N\ge N_*$, the exclusion test is $B<MN_*$. This second observation uses unsigned local orders. Replacing them by an unweighted sum of signed shifts would require a new proof.

## Peel 2 · A conditional route for elliptic curves and pure motives

### Which line is being crossed?

For a pure weight $w$ use $z=s-w/2$ so that the unitary functional equation relates $z$ to $1-z$ on the dual. The exact conversion is proved in `MotivicLData.normalization`.

| Target | $w$ | Critical line in $s$ | Right edge corresponding to $\Re z=1$ |
|---|---:|---:|---:|
| Finite-image Artin | $0$ | $1/2$ | $1$ |
| $H^1(E)$ | $1$ | $1$ | $3/2$ |
| Pure motive | $w$ | $(w+1)/2$ | $(w+2)/2$ |

Under the standard good-place purity bounds, the Euler product converges absolutely for $\Re z>1$. Continuing holomorphically through this boundary is useful. Small neighborhoods of that line and their reflections can leave a gap in $0<\Re z<1$. For example, knowing only $\Re z>0.9$ and its reflection gives no coverage at $0.5$. Absence of poles on the line also gives no strip-growth estimate. Expected poles of trivial constituents must first be separated, particularly for zeta functions. The companion targets a pole-free converse package, on pure pieces as appropriate. It does not assign a single center to an arbitrary mixed object.

### Why start with $E/\mathbb Q$?

By [Breuil–Conrad–Diamond–Taylor, Theorem A](https://math.stanford.edu/~conrad/papers/tswfinal.pdf#page=1), building on Wiles and Taylor–Wiles, an elliptic curve over $\mathbb Q$ is modular. Its degree-two function comes from a weight-two newform. The usual completion is $N^{s/2}(2\pi)^{-s}\Gamma(s)L(E,s)$, up to fixed normalization. The center is one. Primitive character twists have their own root numbers and conductors, with the familiar $Nq^2$ in the coprime case. [Akbary, §1](https://www.cs.uleth.ca/~akbary/sntfinal.pdf#page=1) gives the corresponding twisted setup in shifted coordinates. At ramified places one must use the correct local factors. Dropping Euler factors of an imprimitive character can introduce extra zeros.

This supplies automorphy and the ordinary analytic framework. **What remains is zero detection.** A possible precise analytic target illustrates the size of this step. Write $-L'/L(z)=\sum a(n)n^{-z}$ on the right for the unitary normalization of an entire cuspidal function. An estimate $\sum_{n\le X}a(n)=O_\eta(X^{1/2+\eta})$ for every $\eta>0$ would, by partial summation, give a locally holomorphic logarithmic derivative in $\Re z>1/2$. A zero would give a pole there. The dual estimate and functional equation then give the other side. This is a strong sufficient input. Even the sign of the prime coefficients can vary. A one-sided positive counting estimate for a zeta function cannot simply be applied to these coefficients.

[The post-release outline, §11, pp. 13–14](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-theorems.pdf#page=13) describes competing height bounds, a prime inequality, a Mellin argument using positivity and reflection for Dedekind zeta. It discusses Artin poles separately using Brauer induction and positivity. This is evidence for how a height comparison can enter an explicit formula. It supplies no elliptic-curve instance of the test in this file.

### Why a converse theorem needs more than the right edge

One sufficient route starts from an admissible adelic candidate with the right central character and local factors. Each named theorem fixes its own twist family. They are not interchangeable.

| Route | Input that must actually be supplied | Output and remaining check |
|---|---|---|
| [Weil-type converse in degree two](https://people.math.osu.edu/cogdell.1/PSCT-www.pdf#page=2) | Appropriate untwisted and character-twisted series, gamma factors, conductors, analytic regularity, boundedness and precise functional equations for the chosen version | Modularity under that theorem's level, character and cusp hypotheses |
| [Cogdell–Piatetski-Shapiro, §2, Theorem 1](https://arxiv.org/pdf/math/0304230#page=3) | For $d\ge3$ with empty exceptional set, all prescribed cuspidal $\mathrm{GL}_r$ twists, $1\le r\le d-2$, right convergence, entire continuation for the completed twists and duals, boundedness in finite-width vertical strips and the standard epsilon equations | Cuspidal automorphy in this full case. Restricted twisting can weaken matching |
| [Booker–Krishnamurthy, Theorem 1.1](https://people.maths.bris.ac.uk/~maarb/papers/gln.pdf#page=1) | $d\ge3$, automorphic central character, all unitary isobaric $\mathrm{GL}_{d-1}$ twists unramified at finite places, absolute convergence far right, entire finite order and the local epsilon equations | Quasi-automorphy with matching at unramified finite places. Transferring the full completed function needs the missing local comparison |

For a nontrivial irreducible finite-image Artin representation, [Brauer’s meromorphic continuation as reviewed by Booker](https://annals.math.princeton.edu/wp-content/uploads/annals-v158-n3-p11.pdf#page=1) expresses the function via Hecke factors. On $\Re s=1$ their classical nonvanishing and the trivial-character multiplicity at $s=1$ already give regularity and nonvanishing for this untwisted target. See the [discussion around Lemma 2.29](https://msp.org/ant/2026/20-2/ant-v20-n2-p.pdf#page=183). This leaves global pole control and the larger twisted family as separate problems. [The released Artin holomorphy statement](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/statements/ArtinHolomorphy.lean#L36-L45) asks for an entire function matching the Euler product. Strong Artin automorphy asks for more. The phrase “over the line” cannot uniquely select one of these steps.

### What is the Lean implication?

`MotivicLData` carries $d,N,w$, a point type, real parts by rational cuts and a supplied predicate for **nontrivial** zeros. Its analytic predicates require an interpretation by an external theory. `ContinuationOverTheLine` records right convergence and crossing at the weight-adjusted edge. `ConversePackage` includes the candidate, `TwistedFunctionalEquations`, global entireness, growth and matching. In actual analysis entire continuation includes local crossing. Keeping the latter as a named checkpoint exposes the insufficiency of proving only that checkpoint.

`AbsoluteShtukaExistence` supplies a realization. `StepanovShtukaZeroLock` supplies tests at points of this realization, detects off-line excess, requires coercivity under automorphy and demands a capacity bound and a strict budget at zeros. The proof passes from boundary degrees to the very same scalar comparison used for detection. At a hypothetical off-line zero, $1\le d$ and $\delta d\le B<\delta$ contradict each other.

* `RH_for_E_over_Q` uses `EllipticCurveAutomorphyHypothesis`, existence and the comparison. It also identifies the target line as one.
* `RH_for_Motive` for $d\ge2$ first invokes `ConverseTheoremAutomorphy.recognize` on the two packages. It then uses the same comparison. Whenever automorphy is already known, `RH_of_automorphy` bypasses the converse step.
* `Controls.realized_model` exhibits a two-point interpretation with a central zero and an active off-line test. This checks compatibility, without interpreting those points as an arithmetic function.

**Where #619 enters.** If the height or explicit-formula statistic is a function of the declared observations, `factor_iff` lets it descend to the agreement quotient. A pair of indistinguishable inputs with different statistics refutes the descent. On a negative eliminated block the orthogonal representative $x=-Np$ gives the reduced form. For a scalar block $ax^2+2bxy+cy^2$ with $a<0$, the sharp comparison on that slice is
$$\gamma(1+(b/a)^2)<c-b^2/a.$$
This is `scalar_margin_iff`. It can certify the **lower bound on the chosen slice** after the realization, norm and error terms have been identified. It cannot supply the twist family, analytic continuation, automorphy or the association of zeros to jet tests. Those are distinct obligations.

## Peel 3 · How an effective Subspace estimate reaches a Skolem search

### Why split before applying heights?

Start with an exact integer linear recurrence, time indexed from zero. Check the finite transient from any nilpotent part separately. For distinct nonzero roots the remaining sequence is
$$u_n=\sum_i c_i\alpha_i^n.$$
For rational initial data the coefficients are obtained in the splitting field by solving the Vandermonde system. In general take $K$ containing both roots and coefficients. Discard zero coefficients. Include all infinite places and every finite place at which any surviving $c_i$ or $\alpha_i$ has nonzero valuation, including denominators. Every term is now an $S$-unit. Dividing a zero equation by the negative of one of its terms gives an inhomogeneous $S$-unit equation with right side one.

Set $L$ equal to the least common multiple of the orders of the torsion ratios $\alpha_i/\alpha_j$, taking $L=1$ for an empty list. Root-of-unity testing and orders are effective in a fixed number field, for instance via cyclotomic polynomials of degree at most $[K:\mathbb Q]$. For $0\le r<L$ combine equal bases as follows.
$$u_{qL+r}=\sum_{\beta} b_{\beta,r}\beta^q,\qquad
 b_{\beta,r}=\sum_{\alpha_i^L=\beta}c_i\alpha_i^r.$$
Discard zero sums and **recompute $S$** for the new coefficients. A surviving torsion ratio would make the original ratio torsion, forcing those bases to have been combined. With no terms the entire class vanishes. With one term it never vanishes. For example $2^n+(-2)^n-16(1+(-1)^n)$ vanishes on all odd indices and on the even class only at $n=4$.

[Skolem–Mahler–Lech](https://people.mpi-sws.org/~joel/publications/large-zeros-LRS25.pdf#page=1) describes a finite union of progressions and a finite exceptional set in characteristic zero. Qualitative finiteness or an explicit count of sporadic zeros does not say where to stop searching. The effective missing datum in this route is a bound on their **indices**. Effective Roth in dimension two alone does not provide the general higher-dimensional input.

### Why a bounded hyperplane suffices

Here is an explicit conditional derivation from the shape of the [released Subspace statement, definitions and lines 55–66](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/statements/EffectiveSubspace.lean#L55-L66). It is important to identify which bound the statement actually gives.

Let $z_i=b_i\beta_i^q$ be $m\ge3$ nonzero terms summing to zero. Put $r=m-1$, $x=(z_1,\dots,z_r)$, and $D=[K:\mathbb Q]$. Normalize absolute values with local multiplicities in products, $H_K(x)=\prod_v\max_i|x_i|_v$ and $h(x)=D^{-1}\log H_K(x)$. For a scalar $a$ use $h(a)=h([1:a])$. Use the fixed forms $X_i$ and $-\sum X_i$. Their values are exactly the $z_i$. At each place in $S$ omit a form of largest absolute value. The remaining $r$ forms are independent, since any missing coordinate can be recovered. For these frames the normalized product equals
$$\prod_{v\in S}\prod_{j\ \mathrm{kept}}
 \frac{|z_j|_v}{\|x\|_v}
=\frac{1}{H_K(z)\,H_K(x)^r}
\le H_K(x)^{-r-1}.$$
Indeed, the total product over all terms at $S$ is one by the product formula. Outside $S$ each norm is one. The omitted maximum gives $H_K(z)$, and adding a coordinate cannot lower that height. This is the small-product hypothesis with parameter $n=0$ in the published notation. The independent verifier checks the identity on 1,506 rational tuples with finite support in $\{2,3\}$.

1. **Small height.** If $h(x)\le A$ for the explicit input threshold $A$, then
   $$q\,h(\beta_1/\beta_2)\le h(z_1/z_2)+h(b_1/b_2)\le A+h(b_1/b_2).$$
   Kronecker’s theorem and nontorsion give a positive denominator. Compute a certified positive lower approximation to it and upper bounds for the numerator. Take an outward-rounded integer quotient. For two terms use $z_1/z_2=-1$, so the corresponding height is zero.
2. **Large height.** The stated conclusion gives a nonzero $y$ with $y\cdot x=0$ and $h(y)\le4^r(r+1)^2(1+h_{\rm list})$. Normalize one nonzero coordinate to one. Each ratio has bounded height and degree at most $D$, so an effective Northcott enumeration is finite. For example enumerate integral primitive minimal polynomials using coefficient bounds from the degree and multiplicative height, retain roots in $K$ and allow a finite superset. Use upper approximations throughout. The forms here have coefficients in $\{0,1,-1\}$.
3. **Why recursion terminates.** For every candidate $y$, the new equation $\sum_{i\le r} y_i b_i\beta_i^q=0$ has at most $m-1$ terms after discarding zero coefficients. It preserves the index, and ratios of surviving bases remain nontorsion. Recompute bad places at each node. Taking the maximum of the small-height bound, the two-term bounds and all descendant bounds gives a computable ceiling by induction on support size. The finite enumeration can be enormous.

This recursion uses a *new coefficient relation*. A second, complementary reduction is necessary when the available estimate only bounds **primitive** $S$-unit solutions. A zero may have a proper nonempty vanishing subsum. At $q=3$ the four terms $2^q,-8,125\cdot3^q,-27\cdot5^q$ give $8,-8,3375,-3375$. All base ratios are nontorsion, yet the equation splits into two primitive pairs. Choose a minimal nonempty vanishing sublist at the same index. Nonzero terms ensure at least two entries. For existence of a ceiling, bounding one such sublist suffices. For enumeration, candidate indices must still be tested in the whole recurrence.

### Where the kernel takes over

For a class with nonempty term list $T$, let $H(I,q)$ be an integer height bound in consistent units. The interface asks for

* `EffectiveSubspaceHypothesis` giving $H(I,q)\le C_I$ on primitive zeros,
* `NontorsionHeightGrowth` giving $q\le A_I H(I,q)+B_I$ for every sublist with at least two terms,
* preservation of zeros under the expansion, and no vanishing singleton.

The arithmetic construction of these certificates is external. For instance the previous ratio inequality gives the growth input by rounding. A bound on indices also gives a height cap by evaluating a height majorant up to that bound. The Lean proof `primitive_subsum_of_zero` descends strictly in length. `effectiveBoundOfSubspace` then computes
$$N_r=\max_{I\subseteq T}(A_I C_I+B_I).$$
The list enumeration retains repeated occurrences. The empty and singleton entries cannot witness a zero. On finite classes only, an original-index bound is $\max_r(LN_r+r)$, adjusted for any discarded prefix. An infinite zero progression precludes a global last-zero bound.

`skolem_decidable_of_effective_bound` proves the inclusive search is correct in both directions. `skolemDecision` returns the corresponding `Decidable` value. `skolem_iff_residue` gives the **existential** disjunction over classes. Given decisions for all classes the finite disjunction is decidable. In the other direction a single yes/no answer tells nothing about which other classes contain zeros. The constructive reversal in `restrictSkolem` uses a uniform procedure on a family closed under decimation. The converse procedure is `assembleSkolem`. The associated `Nonempty` equivalence expresses the logical version, without certifying Turing computability of arbitrary supplied functions. Integer recurrences are closed under decimation by using the powered companion matrix and its characteristic polynomial.

`SkolemClass` permits a zero progression or a bounded class. `periodic_tail` proves that from $L(1+\max_r N_r)$ onward equal residues agree on vanishing, assigning cutoff zero to all-zero classes. For the mixed example, $u_{2q}=0$ and $u_{2q+1}=2^q-4$. Its odd-class certificate uses height $|q-2|$, cap zero and $q\le |q-2|+2$. This gives cutoff two and a valid tail start of six.

| Checked recurrence | Kernel conclusion | Independent control |
|---|---|---|
| $u_{n+3}=6u_n-11u_{n+1}+6u_{n+2}$ starting at $(-535535,-535532,-535524)$ | Window through 11 is false, through 12 true. `delayed_three_exact` proves $u_n=0\iff n=12$ by an invariant on successive differences | Compare generating-series coefficients with $3^n+2^n-535537$ |
| $v_{n+4}=v_n+v_{n+1}+v_{n+2}+v_{n+3}$ starting at $(1,2,4,8)$ | Window through 24 is false. `positive_four_no_zero` proves positivity excludes zeros at every index | Divide $(1+x+x^2+x^3)$ by $1-x-x^2-x^3-x^4$ as a formal series |

### What changes for repeated roots?

After removing the nilpotent transient and splitting torsion, one has $P_i(q)\beta_i^q$. Nonzero polynomials can vanish at individual integers, and their values need not be units outside a fixed finite set. Check a prefix containing all integer polynomial roots using a root bound. For the remaining indices fix $S$ for the bases and coefficients. The omitted-maximum proof now incurs a numerator bounded by $\exp(D\sum_i h(P_i(q)))\le C(q+1)^A$. Outside $S$ all norms are at most one, so the denominator is at least $H_K(x)^{r+1}$. Meanwhile
$$h(x)\ge qh(\beta_1/\beta_2)-h(P_1(q))-h(P_2(q)).$$
The right side grows linearly up to an explicit logarithmic loss. Beyond a computable threshold the polynomial numerator is at most $H_K(x)^{1/2}$. Apply the small-product estimate with $n=1$ and repeat the shorter-relation argument. For two terms the ratio equality bounds a positive linear function of $q$ by $O(\log(q+1))$ with computable constants. One can certify a final cutoff by checking the inequality and derivative dominance for the linear and logarithmic envelopes. Compare [Goel, Definition 2.4 and Lemma 2.5](https://hexagonmath.org/pdf/2612.01119v1#page=9). This extension is a conditional mathematical outline, outside our Lean implementation.

The [published Skolem statement](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/statements/SkolemProblem.lean#L19-L34) separately specifies a first-hit ceiling, computable predicate and zero-set description. [Sutherland’s project 03 report](https://math.mit.edu/~drew/alpoge-anon-claude/projects/03-effective-mordell-skolem-ridout/index.html) records replay of that external development. We have neither imported it nor reproduced its uniform number-field algorithms. This standalone result establishes certificate checking and the transformations once the data are given.

## Peel 4 · What to transfer next

### SOP-27 false-bedrock sieve

| Proposed barrier | T1 · Is this a prototype or tooling artifact? | T2 · Change basis or metric | T3 · Dual, quotient or inverse test | T4 · Surviving certificate |
|---|---|---|---|---|
| No usable global Frobenius | Split off the independent prime blocks from general cohomological constructions | Unitary changes preserve singular values. Reweighting blocks changes the model | Taking the reciprocal determinant changes the reported function, while the central invertibility persists | The divergent prime lower bound excludes exactly the stated classes. Coupled operators remain possible |
| Positive degree at all legs | Replace flag arrays by actual subspace intersections | Simultaneous change of basis preserves $d_{ij}$. Different weights can change a weighted degree | Reverse a leg, transposing $m$ and negating every shift. A closed walk cancels | Rank positivity survives. Unweighted strict degree positivity at every leg fails |
| Continuation proves automorphy and RH | Separate numerical Euler data from a completed candidate | Shift $s$ to $z$. For $E$ the center and Euler edge differ by $1/2$ | Reflection on the dual leaves a middle strip if only narrow edge neighborhoods are known | A specified converse package plus local matching is required. Zero detection remains a separate certificate |
| Counting zeros decides Skolem | Replace any finite search window by a later isolated zero, e.g. $2^n-2^k$ | Rescale the exponential tuple. Projective height ignores the common factor | Quotient by torsion ratios and then examine proper subsums on each residue | A bound on indices, or a first-hit bound for decision alone, survives. A count does not |
| A numerical pivot establishes coercivity | Check exact rational margins on one signed front | Coordinate scaling changes norm constants, while congruence preserves inertia | Eliminate the negative block and transport the norm to the orthogonal slice | The margin after all losses is the transferable statement. Equality at the budget fails |

**Q1 · What is universal?** For an active defect, produce two estimates for the same observation with a strictly positive difference in their slopes. The actual observations differ by problem. On the recurrence side, a lower height growing with the index and an effective upper height give the same scalar comparison after carrying the offset.

**Q2 · What information disappears at the boundary?** The first moment forgets cancellation. A local Euler list forgets the completed function. A global Boolean answer forgets the residue that witnessed it. For a minimal-axiom check, the constraint-drop test deletes exactly one of rank detection, coercivity, the upper estimate or separation. With $d=1$ and zero loss, varying $u$ from zero to one shows why both bounds are needed. Without detection take $d=0$ despite a discrepancy. Without separation the sharp equality example survives.

**Q3 · What does the collision reveal?** Equal degree statistics for two distinct flags identify a quotient too coarse for complete detection. The corresponding inverse check on the scalar comparison succeeds precisely because it retains rank and the prescribed floor. An extra statistic such as $\sum (j-i)^2 m_{ij}$ detects the two-line collision. It still needs its own arithmetic upper estimate and a proof that it detects the discrepancy of interest. This is the higher-order residual to test before trying to infer positivity from a degree.

### Three proposed PRs, each with a Stage-1 kill gate

1. **[definition](https://github.com/[REDACTED_SECRET:private_org_ref]) · Weighted finite walks.** Prove the summation-by-parts identity
   $$\sum_{k=1}^{h}w_k(e_k-e_{k-1})=w_he_h-w_1e_0+\sum_{k=1}^{h-1}(w_k-w_{k+1})e_k.$$
   With zero endpoints, nonnegative degrees and a drop $\ge\eta$ wherever $e_k>0$, derive the floor $\eta\sum e_k$. Feed it to #73 with a separate defect budget. **Stage-1 test.** a single positive plateau with a flat weight over the plateau must be allowed to give zero. Reject any strict bound from nonincreasing weights alone.

2. **[math0](https://github.com/Foundation-0/math0) · Observation descent for a second jet moment.** Prove on a ranked modular lattice with strictly order-reflecting dimension on comparable subobjects that $\sum (j-i)^2m_{ij}=0$ iff the two flags agree. Nonnegative cells imply diagonal support. Telescope the southeast rectangles to recover $d_{ii}=d_{i0}=d_{0i}$ and then equality by inclusion. Apply #619 to determine which candidate observations descend to this refined quotient. **Stage-1 test.** identical versus transverse lines must collide under mass and signed degree and separate under the square statistic. Drop rank strictness on a two-element chain to force a counterexample to the converse.

3. **[continuum](https://github.com/Foundation-0/continuum) · Buckmaster signed-front residual transfer.** Starting from `Stage13EliminationCert.lean:399`, certify $\delta\|(z,u)\|^2\le q(z,u)+\|Az+Bu\|^2$. When $Az+Bu=0$ is solvable for each $z$ and a global form $Q$ dominates $q$ there up to loss $\epsilon\|(z,u)\|^2+B$, prove $(\delta-\epsilon)\|z\|^2\le Q(z)+B$ for $\epsilon<\delta$. Connect the actual solvability or deflation proof to `:524–560`. **Stage-1 test.** test missing loss coverage, $\epsilon=\delta$, and a singular negative map without a solvability witness. A certificate must reject any inferred strictly positive gap in these cases absent replacement evidence. This is a finite transfer target. It certifies no Navier–Stokes solution or production floating-point run.

### Final claim audit

The finite valuation, counting, comparison, residue and series arguments are the reusable results. The uniform production of effective arithmetic data, the passage from $W$ to a detecting jet test, and the estimates coupling that test to a completed L-function remain external. No claim about the truth of the other announced consequences follows from this file. The [receipt](STRIKE8A_RECEIPT.md) gives the theorem inventory and the exact replay outputs.
