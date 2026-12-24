# Strike 2 · Hasse–Weil over ℚ · math0 #291

**T3_VERDICT=SOUND_GENUINE** · LPI-200 · 2026-12-20

**The statement and the L-function pass the fidelity checks.** The exported theorem covers every nonsingular rational Weierstrass equation. Its witness must agree with Mathlib's point-count L-series throughout the open half-plane \(\Re s>3/2\). The proof uses every bad factor. I found no smuggled hypothesis or degenerate substitute in that chain.

**Which theorem is closed?** The PR exports `Math0.HasseWeilRat.exists_hasAnalyticContinuation_rat` with just the curve and ellipticity. All nine internal classes are supplied. The separately generated `Endpoint.exists_hasAnalyticContinuation_rat` requires an explicit proof of `XL.Modularity`. Its clean axiom list alone would leave the audit conditional. The source construction and the now completed [CI build and check](https://github.com/Foundation-0/math0/actions/runs/50593236401/job/156111536924) establish the closed PR result on the audited head. This is the basis for the final verdict, superseding the provisional assessment while CI was pending.

**Scope of the functional equation.** The public conclusion is continuation alone, exactly as in the pinned problem (`H/HasseWeilRat.lean:71-76`, `F/HasseWeil.lean:23-28,62-63,106-112`). Internally the proof has a completed reflection with sign ±1 at a positive level. The additive exponents of the arithmetic conductor and an independent local root-number formula are absent from the specification (`R/XL/Classic/Stages.lean:31-38`, `R/XL/EC/Endgame.lean:170-178`). This is no failure of the stated continuation problem. It limits any stronger interpretation.

## Source map

All paths start in `scratch/portals/math0_pr291/`. Line ranges are inclusive.

| Key | Directory or pin |
|---|---|
| P | `pr291_repo/studies/bsd-further-transfers` at `cd2afeb94a6dcb611016da22cff71effddb48080` |
| H | `P/hasse-weil`, Lean 4.34.1, `H/lakefile.toml:5-16` |
| B | `bsd-further/OAI/NumberTheory` at `1446e4a2e8e4e4ca21710aa47ace935c2db14e9f` |
| R | `B/RankCircuits` |
| T | `B/Transcendence` |
| M | `H/.lake/packages/mathlib/Mathlib` at `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| E | `M/AlgebraicGeometry/EllipticCurve` |
| F | `P/bridge/.lake/packages/formal_conjectures/FormalConjectures/Wikipedia` at `c77fdd446d23539302aa73bcfae4a9fa962b8382` |
| M₀ | `P/bridge/.lake/packages/mathlib/Mathlib` at `0df444a360eaa60ab8c11dca51a86af692955474`, v4.33.1 |

## What the theorem actually binds

`Math0.HasseWeilRat` is the namespace (`H/HasseWeilRat.lean:37-42`). The declaration is `exists_hasAnalyticContinuation_rat`. Its complete public proposition, with the binders made explicit, is

```lean
∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
  ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s
```

* `E` has precisely \(a_1,a_2,a_3,a_4,a_6\) (`E/Weierstrass.lean:77-87`). Its invariants and discriminant are polynomials in those coefficients (`E/Weierstrass.lean:101-133`). The sole instance binder is a proposition with one field `IsUnit E.Δ` (`E/Weierstrass.lean:366-372`). Over ℚ that is \(\Delta\ne0\) (`M/Algebra/GroupWithZero/Units/Basic.lean:264`). No semistability, conductor, point, rank, finiteness, reduction at 2 or 3, form, or analytic data occur in either input. For example \(y^2+y=x^3-x\) has \(\Delta=37\).
* All scalar, field, number-field and normed-space instances are inferred for fixed types. The threshold is division in ℝ, forced by `s.re`. The point \(s=2\) lies strictly inside. The existential binds **one** function before both universal quantifiers. `AnalyticAt` requires a convergent power series with positive radius (`M/Analysis/Analytic/Basic.lean:74-79,95-96,110-111`).
* The upstream predicate has an implicit number field and takes `E,L` (`F/HasseWeil.lean:51,62-63`). I re-elaborated the extracted PR type under each pin. Lean 4.34.1 checked equality by `rfl` with the verbatim upstream predicate and statement re-expressed in that environment. Lean 4.33.1 compared it by `Meta.isDefEq` with the **actual declaration type** read via `getConstInfo` at the formal-conjectures pin. Neither uses the upstream `sorry` at `F/HasseWeil.lean:112` as evidence.
* At each pin the fresh expression has **34 distinct referenced constants, 23 Mathlib, 11 Lean Init, 0 project-defined** (`strike2_r4_IB.log:163-232`). Literally outside Mathlib there are 11 core constants including `Rat`, `Exists`, `And`, `Eq`, `LT.lt` and numeral/division machinery. Counting them as custom definitions would be misleading. `audit_hw_t3_fidelity.py:124-170` uses `Expr.getUsedConstants` and module provenance after instance synthesis. The HW probe uses the two Mathlib imports needed for the type. This tests the extracted signature, independent of OAI imports. It does not read an elaborated PR theorem object or equate two different environments. The instances used to obtain the complex normed space differ in the two probes. Neither chain uses OAI.
* I compared the corresponding file diffs under M and M₀. `E/LFunction.lean:35-85` and `E/Affine/Basic.lean:149-158,211-216` are unchanged. The edits to `E/Weierstrass.lean:308-311,401-404` and `E/Affine/Point.lean:721-747,922-954,956-971` add results outside the definitions in use. `E/Reduction.lean:202-245` adds descent of integral variable changes, used in the transport proof. The minimality and reduction predicates below survive unchanged. I also checked the defining portions of `M/NumberTheory/ArithmeticFunction/LFunction.lean:66-69,262-263`, `M/NumberTheory/LSeries/Basic.lean:74-75,164-165`, `M/RingTheory/PowerSeries/Inverse.lean:84-85` and `M/Analysis/Analytic/Basic.lean:74-79,95-96,110-111`. This is a targeted comparison, with no assertion of binary compatibility or identity of all dependencies.

## Fifteen proof milestones

The six OAI roots are listed in `H/HasseWeilRat.lean:12-17`. The modular and analytic branches meet in row 12. The formal coefficient comparison in rows 13–14 is independent of the complex Euler product proof.

| # | Declaration and source | What its proof uses or supplies |
|---|---|---|
| 1 | `exists_hasAnalyticContinuation_rat`, `H/HasseWeilRat.lean:71-76` | Applies modularity to this E, passes its two outputs to continuation and rewrites the coefficient function. |
| 2 | `LT.modularity`, `R/LT/Coda.lean:9-11` | Applies `modularity_of_might` to `might` in the scoped assembly. |
| 3 | `LT.might`, `R/LT/Might.lean:21-36` and `Outer.doneMight`, `R/LT/Outer/Done.lean:18-21` | Constructs the analytic input for the mod-3 Artin lift through theta series and descent. |
| 4 | `modularity_of_might`, `R/XL/CommonFinal.lean:12-20` and `combine`, `R/XL/Assembly.lean:84-89` | Installs the Taylor–Wiles, switching and seed proofs and applies `EC.modular`. |
| 5 | `EC.modular`, `strong`, `strongShort`, `R/XL/EC/Endgame.lean:158-178` | Gets the all-prime atlas, changes to short form and exhausts the 3, 5 and exceptional cases. |
| 6 | `ledge`, `R/XL/Reef/LedgeProof.lean:47-57` and `Pier.exists_atlas`, `R/XL/Reef/Pier.lean:118-167` | Combines Tate realization with a polynomial identity at **every** prime. |
| 7 | `ready3`, `ready5`, `Beacon.strong`, `R/XL/EC/Endgame.lean:96-136,143-154` | Starts at 3, switches using another curve at 5, or uses a generic point. |
| 8 | `jump`, `R/XL/Sys/Landfall.lean:145-156` and `standard`, `R/XL/Patch/Gate.lean:144-154` | Lifts a seed to Hecke eigenvectors of prescribed positive prime-power order. |
| 9 | `reverie`, `R/XL/Classic/Dream.lean:61-86` and `Atlas.probed`, `R/XL/Classic/Resultant.lean:26-40` | Turns approximations at every depth into modularity of a cutoff series. |
| 10 | `concert`, `R/XL/Classic/Finale.lean:69-81` | Recovers the missing Euler factors and a normalized weight-two cusp form with Fricke sign. |
| 11 | `Cadence.fe` and `plain_eq`, `R/XL/Classic/Cadence.lean:67-89,160-165` | Mellin inversion symmetry, entire completion and agreement by evaluation on the ray. |
| 12 | `Elliptic.continuation`, `B/BSD/RADCOM/C09/Energy/Analytic.lean:196-220` | Builds `plain f` with the Euler product and series equality, using `Atlas.euler` at `R/XL/Classic/Song.lean:79-83`. |
| 13 | `Atlas.coeff_euler`, `B/BSD/AtlasEuler.lean:78-89` | Proves equality of arithmetic functions through agreement on prime powers. |
| 14 | `atlas_tune`, `H/HasseWeilRat.lean:46-67`, via `localPair_transport` and `localPolynomial_eq`, `T/Modularity/GalEC/Model.lean:144-153,195-210` | Identifies the exact input to Mathlib's series at all n. |
| 15 | `Differentiable.analyticAt`, `M/Analysis/Complex/CauchyIntegral.lean:728-730`, `E/LFunction.lean:79-85` | The final projection and rewrites yield analytic continuation of the specified Mathlib series. |

## Point counts, bad reduction and arithmetic coefficients

**From the endpoint down.** `E/LFunction.lean:79-85` takes the formal Euler product over height-one primes of the ring of integers, casts the resulting integer coefficients to ℂ and calls the root `LSeries`. `M/NumberTheory/LSeries/Basic.lean:74-75,162-179` gives the sum of \(c_n/n^s\) with term 0 at \(n=0\). The totalized sum can return zero outside convergence. The proof below explicitly supplies summability in the required region.

At a finite place, `E/LFunction.lean:35-58` takes the local polynomial on a minimal model, its unit-constant power-series inverse, and `ofPowerSeries` at the residue cardinality. There is no modularity predicate in these definitions. `E/Weierstrass.lean:231-237` maps each coefficient through the base-change homomorphism. `E/Reduction.lean:59-71,160-201,259-305` constructs an integral representative and maximizes the multiplicative valuation of Δ over integral variable changes. `minimal` chooses from that existence result, with `choose_spec` providing minimality. The residue map is `E/Reduction.lean:318-320`.

| Minimal reduction | Pair \((a,d)\) | Polynomial \(1-aX+dX^2\) |
|---|---|---|
| Good | \((p+1-\#\widetilde E(\mathbb F_p),p)\) | \(1-a_p X+pX^2\) |
| Split multiplicative | \((1,0)\) | \(1-X\) |
| Nonsplit multiplicative | \((-1,0)\) | \(1+X\) |
| Additive | \((0,0)\) | \(1\) |

The local factor is the **reciprocal** evaluated at \(X=p^{-s}\). For good reduction `E/Reduction.lean:325-339` identifies valuation 1 with elliptic reduction. `E/Affine/Point.lean:478-480` counts infinity once and the nonsingular affine solutions. `E/Affine/Basic.lean:149-158,211-216,243-251` shows that all solutions qualify here. `R/XL/Reef/Pt.lean:16,225-227` gives the equivalent finite type. Bad reduction branches on **c₄**, despite the prose saying a₄ at `E/Reduction.lean:344-356`. The fields at lines 349 and 356 use c₄. Split multiplicative reduction further requires the tangent polynomial to split (`E/Reduction.lean:360-370`). The comment discrepancy does not affect execution.

**No bad-prime substitution.** `T/Modularity/GalEC/RedPair.lean:22-28,50-65` uses the identical tangent polynomial and the four pairs above. Its change-of-variables proof transforms slopes bijectively, preserves the splitting test and transports point counts (`T/Modularity/GalEC/RedPair.lean:33-43,67-95`, `R/Analytic/HW/Variable.lean:109`, `R/Analytic/HW/Reduction.lean:18-22`). `T/Modularity/GalEC/Model.lean:158-210` separately proves each reduction case from the Mathlib predicates. `R/XL/Reef/Pier.lean:73-85,91-146` starts from the minimal equation over ℚₚ. It moves a singularity to the origin in the bad case and uses the splitting test in `R/XL/Reef/Tangent.lean:37`. The `True` and `False` witnesses at `R/XL/Reef/Pier.lean:136-146` are the local good/bad flag, fixed by the quadratic coefficient. The all-prime equality is already present at line 120. `HW.eventually_lp` (`R/Analytic/HW/Model.lean:77-99`) is used at `R/XL/Reef/Pier.lean:159-166` solely to prove that good primes are cofinite.

**The two local presentations agree.** `H/HasseWeilRat.lean:50-65` reindexes by `primesEquiv` and uses compatible equivalences of fraction fields and valuation rings (`M/NumberTheory/Padics/HeightOneSpectrum.lean:110-121,145-164,182-183`). The residue cardinality is exactly p by `M/NumberTheory/Padics/RingHoms.lean:349` and `H/HasseWeilRat.lean:56-58`. Thus neither the infinite-residue-field fallback nor the \(q\le1\) branch of `ofPowerSeries` can occur. `Subsingleton.elim` at line 61 identifies the two ring maps out of ℚ. It never identifies curves or coefficient systems arbitrarily.

`T/Modularity/GalEC/Model.lean:22-57,70-86,95-107,125-153` proves that a minimal integral model is economical, meaning the inverse rescaling to another integral equation is integral. Applying that property in both directions makes the change's scale a unit. The remaining parameters descend by `E/Reduction.lean:213-245`. This proves invariance of `redPair` and transports it across the completion equivalences without assuming the two choices of a minimal equation are definitionally identical. Only then does `H/HasseWeilRat.lean:66-67` rewrite by the polynomial equality supplied by modularity.

**No dummy product.** `R/XL/Classic/Atlas.lean:15-20,31-45` stores the good flag, integral trace, cofiniteness and the two trace bounds. There is no analytic witness field. The coefficients are
\[
 b_0=1,\quad b_1=a_p,\quad b_{k+2}=a_pb_{k+1}-d_pb_k,\qquad
 c_0=0,\quad c_n=\prod_p b_{v_p(n)}\ (n>0).
\]
Here \(b_k\) depends on p, and \(d_p=p\) at good primes and zero otherwise. `R/XL/Classic/Notes.lean:65-99` proves finite support of nonidentity factors, \(c_1=1\), prime-power values and coprime multiplicativity. `R/XL/Classic/Song.lean:18-20` casts to ℂ. `B/BSD/AtlasEuler.lean:15-28` multiplies the generating series by the polynomial, checks degrees 0 and 1 and cancels all higher coefficients by recurrence. It uses `M/RingTheory/PowerSeries/Inverse.lean:84-85,102`. Lines 30–76 of `B/BSD/AtlasEuler.lean` remove primes other than p at \(p^k\) by divisor support and eventual finite-product equality. The exact Mathlib operations appear in `M/NumberTheory/ArithmeticFunction/LFunction.lean:66-69,139,262-263,333-344`. Lines 78–89 then use multiplicativity and reindexing. This is equality of **all** arithmetic coefficients, stronger than a comparison of traces away from finitely many primes.

### Why a zero continuation cannot pass

The Hasse bound inside `Atlas` is proved in `R/XL/Reef/Pier.lean:53-68,154-167`. For \(p\ge5\), `R/XL/Reef/Island.lean:185-217` reduces to a short model and uses `R/EC/Hasse.lean:45-67`. The quadratic degree of \(r+mF\) is \(r^2+a_prm+pm^2\). Substitution \((-a_p,2)\) gives \(4p-a_p^2\ge0\). Frobenius has degree p, and \(1-F\) has degree the point count (`R/EC/Start.lean:63-70`, `R/EC/Count.lean:48-67`, `R/EC/Fiber.lean:39-54`). `R/EC/Atlas.lean:20-23,38-42` reveals a genuine \(p\ge5\) restriction on **that helper**. `R/XL/Reef/Island.lean:163-182,219-227` separately treats the small primes using the fixed and anti-fixed points of Frobenius, obtaining \(|a_p|\le p\) with \(p\le4\).

`R/XL/Classic/Growth.lean:22-91` completes a square in the prime-power recurrence at good primes, uses powers of the trace at bad primes, then derives \(|c_n|\le\tau(n)\sqrt n\). `R/XL/Classic/Song.lean:22-45` compares the norm sum with the convolution of two constant-one series at \(\Re s-1/2>1\), using `M/NumberTheory/LSeries/Basic.lean:393` and `M/NumberTheory/LSeries/Convolution.lean:164`. `R/XL/Classic/Song.lean:47-83` sums the shifted recurrence and proves that each evaluated denominator times the prime-power sum is 1. `M/NumberTheory/EulerProduct/Basic.lean:175` supplies `HasProd`.

As a separate mathematical check, at \(s=4\) the first term is 1. Since \(\tau(n)\le n\), the absolute tail is at most \(\sum_{n\ge2}n^{-5/2}\le\int_1^\infty x^{-5/2}dx=2/3\). Thus \(|L(4)|\ge1/3\). This estimate is a consequence of the proved bounds, independent of numerical floating-point evaluation.

## The analytic witness and the sign

`R/XL/Classic/Stages.lean:15-20,31-38` requires `HasSum` of the full width-one series at every upper half-plane point for a Mathlib `CuspForm (Gamma0 N) 2`. The group condition is the vanishing of the lower left entry mod N (`M/NumberTheory/ModularForms/CongruenceSubgroups.lean:79-87`). The form has slash invariance, holomorphy and zero at the cusps (`M/NumberTheory/ModularForms/Basic.lean:81-84`). `M/Analysis/Complex/Periodic.lean:40` gives the exponential q-parameter.

In `B/BSD/RADCOM/C09/Energy/Analytic.lean:203-218`, destructuring `A.Strong` gives \(N>0\) and that form f. The code sets \(w=-1\) for Fricke eigenvalue \(+1\) and \(w=+1\) for eigenvalue \(-1\). Thus \(f|_2 W_N=-wf\). The matrix constructor has an identity fallback for singular matrices (`T/MixedTate/Modular/Fricke.lean:24-31`), ruled out by \(\det W_N=N>0\) (`T/MixedTate/Modular/Slash.lean:119-127,480-489`). At \(z=ix/\sqrt N\) the slash factor is \(N/(Nz)^2=-1/x^2\). Hence \(f(i/(x\sqrt N))=w x^2 f(ix/\sqrt N)\), exactly `R/XL/Classic/Cadence.lean:41-62`. The ray uses positive x on the integration domain (`R/XL/Classic/Cadence.lean:20-32`).

`R/XL/Classic/Cadence.lean:64-91,105-165` gives
\[
 \Lambda_f(s)=\int_0^\infty x^{s-1} f(ix/\sqrt N)\,dx,\quad
 \Lambda_f(2-s)=w\Lambda_f(s),\quad
 L(s)=\Lambda_f(s)\,( (2\pi/\sqrt N)^{-s})^{-1}\,\Gamma(s)^{-1}.
\]
Mathlib's integral and changes of variables are `M/Analysis/MellinTransform.lean:91-92,150-156`. Cuspidality kills both constant terms of the strong functional-equation pair (`M/NumberTheory/ModularForms/LFunction.lean:169-179`). The growth estimates at both ends imply differentiability of the Mellin integral (`M/NumberTheory/LSeries/AbstractFuncEq.lean:219-234,474-491`). `Cadence.fe` derives the sign by inversion in the integral. The intermediate `_hw` nonzero premise is unused in its body, and the supplied sign already satisfies it.

The q-series on the \(2\pi\) ray becomes \(\sum c_n e^{-nx}\) (`R/XL/Classic/Cadence.lean:93-103`). `M/NumberTheory/LSeries/MellinEqDirichlet.lean:24-47` interchanges summation and integration under the norm bound. `Cadence.equals_L` uses precisely the \(3/2\) bound (`R/XL/Classic/Cadence.lean:131-135`). The scale never vanishes. The reciprocal gamma is entire and gamma is nonzero in the right half-plane (`M/Analysis/SpecialFunctions/Gamma/Beta.lean:454,522`). The identity \(\Lambda_f=(\sqrt N/(2\pi))^s\Gamma(s)L(s)\) is used for \(\Re s>0\), avoiding cancellation at gamma poles. The reflection identity applies globally to the Mellin-defined completion.

`R/Arithmetic.lean:27-38` defines `IsLFunction` as differentiability **and** `HasProd` of reciprocal Mathlib polynomials. The proof constructs both facts for `plain f` and separately proves the series equality. The assumption of nonvanishing for \(\Re s>1\) occurs in the antecedent of a **third output** (`B/BSD/RADCOM/C09/Energy/Analytic.lean:199-202,218-220`). The wrapper discards that output. Neither `Arithmetic` nor RH from `B/BSD/RADCOM/C09/Energy/Analytic.lean:222-239` enters its hypotheses. The wrapper also does not export the internal reflection proof.

The level has valuation 0 exactly at good primes, 1 at multiplicative primes and at least 2 at additive primes. This follows from `StrongAt.good/bad` and the polynomial coefficients. The code supplies neither exact wild exponents nor a comparison of w with a separately defined arithmetic root number. I found no sign or gamma mismatch in the stated convention.

## Inside modularity

### The obligations and their providers

`R/XL/Modularity.lean:14-23` defines the proposition \(\forall E,\ E.\mathrm{IsElliptic}\to\exists A,\ A.\mathrm{Strong}\land\forall q,\ P_{E,q}=A.\mathrm{poly}(q)\). It is a substantive goal. The one-line proof in `R/LT/Coda.lean:9-11` is not a Mathlib citation of BCDT. It uses a custom Langlands–Tunnell-style Artin argument, residual modularity, lifting and a 3–5 switch. Here is how the classes disappear from the public type.

* `R/XL/CommonFinal.lean:12-20` makes `Seed.cottage` available, introduces the proved `Might` and binds proofs of `Gal.TW`, `EC.Spinnaker` and `Seed.Octagon` before invoking `combine`. `R/XL/Assembly.lean:41-89` registers the other providers. In `fun E _ => EC.modular E` the anonymous proof is available for instance synthesis. `EC.modular` still demands `[E.IsElliptic]`.
* I used `#check @` and `#print axioms` on the already available `Endgame`, `Dream`, `Finale` and `Tempest` imports, via Lean stdin. The actual nine internal instances of `EC.modular` are listed below. `strike2_cached_interfaces.log:1-9` records those types and lines 10–14 the axiom lists. These checks inspect existing objects. They cannot certify the source-to-object correspondence of the whole DAG.

| Instance required by `EC.modular` | Where it is supplied | What prevents a vacuous handoff |
|---|---|---|
| `Reef.Ledge` | `R/XL/Reef/LedgeProof.lean:47-57` | Explicit Tate realization, chosen basis and all-prime equality. |
| `Classic.Concert` | `R/XL/Classic/Finale.lean:77-81` | Requires `Pervasive` plus cutoff modularity and normalizes a nonzero candidate. |
| `Classic.Reverie` | `R/XL/Classic/Dream.lean:61-86` | Uses exact-order symbols, approximate identities and a modularity criterion. |
| `Analytic.Generic` | `R/XL/Analytic/Helm.lean:161-215` | Constructs an elliptic curve of transcendental j with full torsion. |
| `Reef.Jetty` | `R/XL/Reef/JettyProof.lean:15-30` | Combines a nonconstant point with an irreducible realization and fiber laws. |
| `Seed.Octagon` | `R/XL/Seed/Bloom.lean:18-23` | Proves a congruent mod-3 lift via `Facet.fern` and `realizes`. |
| `Sys.Jump` | `R/XL/Sys/Landfall.lean:145-156` | Uses a seed, compatibility, visibility and patching at every depth. |
| `Gal.Twist` | `R/XL/Gal/Lode/Pale.lean:113` | Gives the twist used to obtain mildness in `R/XL/EC/Endgame.lean:48-74`. |
| `EC.Spinnaker` | `R/XL/EC/Turn.lean:91-118` | Constructs the switched curve or proves the exceptional-case implication. |

**Tate representations and local compatibility.** `R/XL/North/Sky.lean:24` and `R/XL/North/Pole.lean:19` use the algebraic closure of ℚ and its Galois group. `R/XL/Gal/GRep.lean:22-35,107-117` requires a continuous two-dimensional matrix representation with cyclotomic determinant. Adequacy is a span condition on the kernel of the residual cyclotomic character. `R/XL/Reef/Ledge.lean:19-24,44-55,146-154` imposes compatibility, exact kernel, surjectivity onto \(p^k\)-torsion and equivariance. `Matches` by itself is universal over realizations. The existential `Ledge.tate` prevents that quantifier from being empty. `R/XL/Reef/Tate.lean:69-110,114-162` builds the grid on the complex torus, transports it to algebraic points, produces the representation and proves the determinant. `R/XL/Reef/GeometryProof.lean:151` supplies the geometry input.

`R/XL/Classic/Match.lean:17-32` distinguishes the full Frobenius trace from the bad Euler coefficient. Good primes give the point trace. Multiplicative primes have invariants and full trace \((q+1)a_q\), while additive primes have no invariants. The branch proofs are `R/XL/Reef/GoodTrace.lean:81-119`, `R/XL/Reef/Node.lean:146-163`, `R/XL/Reef/Cusp.lean:153-169` and the case split in `R/XL/Reef/LedgeProof.lean:20-42`. The representation at p excludes the local prime \(q=p\). For **each** q, `R/XL/EC/NorthStar.lean:53-84` uses a negative Frobenius discriminant and a sufficiently large auxiliary p where it is nonsquare, giving an irreducible realization with \(p\ne q\). This is exactly `Pervasive` and explains why no omitted Euler factor remains.

### Seed, descent and patching

`Seed.Might` really does contain an analytic extension demand (`R/XL/Seed/Might.lean:16-36`). The object's inputs are an adequate residual representation at 3, a complex lift with prescribed kernel and determinant, a character twist, matched prime-power traces, and a reflected **weight-one** pair. `R/XL/Seed/Mirror.lean:65-78` requires agreement on \(\Re s>1\) and a denominator nonzero there. An identically zero pair fails that test. The output is local divisibility of two analytic functions on \(\Re s\ge1/2\). This is an intermediate Artin problem.

1. `R/LT/Might.lean:22-36` supplies the class-field, theta, geometry, finite-place, archimedean, trace and descent implementations. In particular `R/LT/Theta/Encore.lean:17-41` uses an explicitly nonzero theta function to extract eigenvalues. `R/LT/Match/Done.lean:15-22` builds the descent package using the cyclic trace comparison. The auxiliary providers are `R/LT/Kernel/Floor.lean:77`, `R/LT/CFT/Local/Done.lean:13`, `R/LT/CFT/Done.lean:26`, `R/LT/Geo/Comparison.lean:106`, `R/LT/Finite/Proven.lean:46`, `R/LT/Finite/Pad/Law.lean:46`, `R/LT/Arch/Symphony.lean:20`, `R/LT/Arch/Dawn.lean:59`, `R/LT/Whit/Sent.lean:27`, `R/LT/Whit/Scale.lean:98` and `R/LT/Kernel/Done.lean:13`.
2. `R/LT/Outer/Done.lean:18-21` composes `peak.plateau.satellite.tepee.might`. The dihedral construction (`R/LT/Outer/Peak.lean:16-38`) passes through cubic and quadratic descent (`R/LT/Outer/Cubic.lean:68-83`, `R/LT/Outer/Quadratic.lean:65-91`). The latter proves nontriviality at lines 76–82. `R/LT/Outer/Pin.lean:168-203` uses Frobenius matching and rigidity up to twist. `R/LT/Outer/Power.lean:37-79` matches the recurrence away from a finite set. `R/LT/Outer/Extension.lean:81-101` continues the clipped series, corrects the finite discrepancy and uses an analytic quotient with a nonzero denominator at the point in question.
3. `R/XL/Seed/Frond.lean:22-49` separates the meromorphic and trace data from realization by a weight-one form. `R/XL/Seed/Fern.lean:162-174` constructs the data. `R/XL/Seed/Shunt.lean:88-129` uses `Might.extend` for the contour shift, and `R/XL/Seed/Treillage.lean:148-162` proves the transformation law and realization. `R/XL/Seed/Raise.lean:176-187` gives the weight-raising provider. `R/XL/Seed/Seedling.lean:78-101` converts it into `Bud`, with the same residual representation and level bounds specified in `R/XL/Seed/Octagon.lean:14-24`. `R/XL/Classic/Bud.lean:14-28` demands approximation for **every** depth, including approximation to 1 at the first coefficient.
4. `R/XL/Gal/TW.lean:15-32` demands auxiliary prime sets of fixed size h at arbitrary depth, with a \(p^{h+2}\) bound for finite sets of framed cocycles. `R/XL/Seed/Auxiliary.lean:16-25` constructs the sets using `dispatch`, `salvo`, `pick` and `encode` (`R/XL/Seed/Dispatcher.lean:29,184-193`, `R/XL/Seed/Salvo.lean:27`, `R/XL/Seed/Pick.lean:93-97`, `R/XL/Seed/Patch.lean:108-122`). The last inequality is by an injective encoding. `R/XL/Seed/Swoop.lean:13-16` supplies the arithmetic inputs, including `fillChebot` (`R/XL/Seed/Scouts.lean:100-123`).
5. `R/XL/Gal/Woven.lean:86-95` combines these with the at-p and inertia proofs (`R/XL/Pit/Chart.lean:42`, `R/XL/Gal/Lode/Fork.lean:132`). `R/XL/Patch/Gate.lean:109-154` builds local data, transfers the patching condition and reaches the target. `R/XL/Sys/Navigate.lean:90-108` applies `Standard.lift`. `R/XL/Sys/Landfall.lean:93-113,145-156` starts with the seed and obtains the exact-order Hecke signal. `R/XL/Classic/Signal.lean:32-36` requires \(p^rx=0\) **and** \(p^{r-1}x\ne0\) for every positive r. The zero vector cannot serve.

### All three cases, then recovery of the full form

`R/XL/EC/Spinnaker.lean:14-28` defines `Clear` by existence of an adequate realization. The proof changes E to short form over ℚ using `E/NormalForms.lean:274` and `R/XL/Reef/Ledge.lean:132-140`. No short form over the small residue fields is assumed.

* If clear at 3, `R/XL/EC/Endgame.lean:96-111` uses the Artin seed and `Sys.Jump.signal`. If clear at 5, lines 116–136 use `Spinnaker.turn` to construct D with the same residual representation at 5 and clear at 3. `R/XL/EC/Turn.lean:95-118` excludes both obstructions to clarity at 3, with residual transport from `R/XL/EC/Harbor.lean:134`. `R/XL/Classic/Flower.lean:39-64` then makes the form already obtained for D into the seed at 5. The dependency is from `ready5` to `ready3`.
* In either clear case `R/XL/EC/Endgame.lean:48-90` realizes the quadratic twist, applies the signal-to-modularity argument to the twisted curve, and removes the twist on the cutoff (`R/XL/Classic/Twist.lean:67-101`).
* If neither is clear, `R/XL/EC/Chest.lean:14-26` and `R/XL/EC/Luminous.lean:14-23` cover the special loci. `Beacon` demands a point of transcendental x-coordinate under a generic-curve hypothesis (`R/XL/EC/Beacon.lean:14-25`). `R/XL/Analytic/Helm.lean:181-215` actually supplies the generic curve. `R/XL/EC/Endgame.lean:143-154` instantiates the premise, obtains the irreducible representation and calls `Jetty.signal` (`R/XL/Reef/JettyProof.lean:22-30`).
* `R/XL/Classic/Dream.lean:21-32,37-86` normalizes a nonzero evaluation to a prescribed torsion element and builds probes. `R/XL/Classic/Resultant.lean:15-40` derives `WeakMod`. `R/XL/Quasi/Finite.lean:140-148` supplies finite orbit, and `R/XL/Quasi/Proof.lean:88-114,121-146` derives slash invariance, including via Mathlib's prime-in-progression theorem. `WeakMod` alone is inadequate because `R/XL/Classic/Stages.lean:24-26` permits discarding small prime divisors.
* `R/XL/Classic/Lead.lean:16-22,66-99` starts with those cutoff records, proves nonzero via the coefficient at 1, chooses a least positive candidate level and obtains cuspidality using the Hasse exclusion \(a_q\ne q+1\). `R/XL/Classic/Rules.lean:23-45,47-95` uses `Pervasive` with `DL.euler` (`R/XL/DL/Wind.lean:127-146`) to recover all Hecke and U-operator recurrences. At exponent one the factor \(q+1\) in the full trace is explicitly cancelled (`Rules.lean:63-65`). At higher exponent the bad coefficient vanishes. `R/XL/Classic/Finale.lean:24-73` propagates the recurrence to every n, proves the first coefficient nonzero by uniqueness, divides by it and takes the Fricke eigenvector or a nonzero difference with its image. This is where the cutoff is removed.

The source graph therefore supplies concrete providers for the named milestones. The deepest remaining independent audit burden is internal to the descent, geometric comparison and patching arguments above. The closure-wide source scan does not validate generated terms. CI supplies the complete build evidence for this slice.


## Discharging the nine instances

The following lines are in `R/XL/Assembly.lean` except where qualified. They connect the providers above to the call at lines 88–89. These are the specific instances available in the scope used by `LT.Coda`.

| Input of `@EC.modular` | Binding at the call |
|---|---|
| `Reef.Ledge` | 79, `Reef.ledge`, with geometry at 78 |
| `Classic.Concert` | 77, `Classic.Music.concert`, via `DL.euler` at 76 and 69, 73–74 |
| `Classic.Reverie` | 51, `Classic.reverie`, using 47–49 |
| `Analytic.Generic` | 55, `Analytic.generic` |
| `Reef.Jetty` | 80, `Reef.jetty` |
| `Seed.Octagon` | `R/XL/CommonFinal.lean:19`, `Seed.octagon` |
| `Sys.Jump` | 86, `Sys.jump`, with `Gal.TW` from `Seed.auxiliary` at `R/XL/CommonFinal.lean:17` |
| `Gal.Twist` | 70, `Gal.Lode.twist_law` |
| `EC.Spinnaker` | `R/XL/CommonFinal.lean:18`, `EC.spinnaker` |

Thus `combine` has three instance binders, `modularity_of_might` needs one proof of `Seed.Might`, and `LT.modularity` has **zero** such inputs. The `inferInstance` in `H/HasseWeilRat.lean:73` supplies ellipticity to that last theorem. The cache inspection correctly stops at intermediate interfaces. A clean axiom list for `@EC.modular` coexists with nine class premises, as `strike2_cached_interfaces.log:1-14` demonstrates.

## Independent Lean replay and its boundary

`replay_hw_endpoint.py:36-46` removes the third conjunct about ramps and replaces the call to `LT.modularity` with an argument. Lean 4.34.1 checked the following exact type again via stdin with `#check @Endpoint.exists_hasAnalyticContinuation_rat` and an explicit type ascription (`strike2_endpoint_type.log:1-6`). Lean displays the unused dependent binder as an arrow. The unused-name warning concerns the added type ascription.

```lean
Endpoint.exists_hasAnalyticContinuation_rat :
  ∀ (hm : XL.Modularity) (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s
```

The replay has no hidden class obligations beyond ellipticity. Its **explicit** `hm` supplies the entire modularity conclusion. `Endpoint.joint` proves summability, agreement and reflection for the same witness under that same premise (`replay_hw_endpoint.py:47-59`). Exact original replay output follows.

```text
'Endpoint.joint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Endpoint.exists_hasAnalyticContinuation_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.RankCircuits.XL.Classic.Cadence.fe' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.RankCircuits.XL.Classic.Atlas.coeff_euler' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.Endpoint.atlas_tune' depends on axioms: [propext, Classical.choice, Quot.sound]
'Endpoint.continuation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Closure and reproducibility

The scanner follows six roots with 2,597 internal import edges and checks the bytes of the reached files against pinned Git blobs. It counts **1,405 OAI modules, 188,376 lines and 7,211,768 bytes**, excluding the wrapper. See `audit_hw_t3_fidelity.py:56-103` and `strike2_r4_IB.log:1-157`. The lexical checks mask comments and strings. They are a triage method, with no claim to parse arbitrary Lean syntax or exclude every possible elaborator trick.

- Zero hits for `axiom`, `axioms`, `admit`, `sorry`, `sorryAx`, `mkSorry`, `unsafe`, `extern`, `implemented_by`, `native_decide`, `ofReduceBool`, `debug.skipKernelTC`, `run_cmd`, `addDecl` and `addAndCompile`. No matching shadow declaration for the six tested target names.
- Three opaque declarations have bodies. `R/XL/Analytic/Kummer.lean:138-142` builds a subgroup model. `R/XL/Analytic/X.lean:77-82,92-99` seals an identity with an equality proof and constructs a chart from its subtype.
- All 63 partial hits are `partial def` in auxiliary code, including parsers, search and replay. The 71 false settings divide into 15 auto-implicit, 23 instance reuse, 28 transparency and 5 unused-section-variable settings. The exact locations are in the logs. No kernel bypass surfaced.
- Four explicit `Classical.choice` sites have witnesses in `R/LT/Theta/Clarina/Frame.lean:48`, `R/XL/Analytic/Primary.lean:78`, `R/XL/Auto/Divs.lean:46` and `R/XL/Auto/SymH.lean:58`. The two `Classical.choose` sites select an equal object and polynomial data with a specification (`R/XL/Auto/GL2.lean:16`, `R/XL/DL/Ink.lean:137-156`). Seven literal `noncomputable def` sites include `pointRank` and `localFactor` at `R/Arithmetic.lean:21,27`. These lexical counts exclude equivalent spellings and section-wide modifiers.
- The exact-integer controls count the good examples at 2 and 3 and the split, nonsplit and additive examples at 5. Traces are −2, −3, 1, −1 and 0. Multiplication by the polynomial gives the identity through degree 8. These examples check the recurrence independently of Lean. The universal proof is the coefficient comparison above.

**3× R4.** The saved files also compare byte for byte with `cmp`. All end in `PASS source and type checks only`. The SHA-256 of `audit_hw_t3_fidelity.py` itself is `e99585741e3e0d2229af71734bf4cf498058b19706365cfcfd08fb4b5d5fb0cb`.

| Python flags | Saved stdout | SHA-256 |
|---|---|---|
| `-I -B` | `strike2_r4_IB.log` | `87264344f452b2d27baf6f0dce390bf97de12268c2c3d3e481c3edffb16a0dad` |
| `-I -O -B` | `strike2_r4_IOB.log` | `87264344f452b2d27baf6f0dce390bf97de12268c2c3d3e481c3edffb16a0dad` |
| `-I -B -W error` | `strike2_r4_IBW.log` | `87264344f452b2d27baf6f0dce390bf97de12268c2c3d3e481c3edffb16a0dad` |

## Live build evidence and limits

`gh pr checks 291 --repo Foundation-0/math0` returned five passes. The [Hasse–Weil job](https://github.com/Foundation-0/math0/actions/runs/50593236401/job/156111536924) on `cd2afeb94a6dcb611016da22cff71effddb48080` ran 06:50:55–07:20:41 UTC on 2026-12-20, **success in 29m46s**. The [weak BSD statement bridge](https://github.com/Foundation-0/math0/actions/runs/50593236401/job/156111536627) passed in 4m42s. The PR was open at inspection.

The saved job log `strike2_ci_hw.log:367-385,1787-1802` records the clean dependency pin, exact dimensions, build and check. Extracting the names following `Built OAI.` yields 1,405 distinct modules. Their symmetric difference with the scanner's reachable set is empty. Lake's 10,331 jobs include dependencies and other work. `H/Check.lean:8-19` applies the PR theorem with only E and ellipticity in scope, rejects unlisted axioms, and prints the actual dependencies. Line 1800 of the job log gives

```text
'Math0.HasseWeilRat.exists_hasAnalyticContinuation_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Decision.** Accept the continuation theorem and the `EXACT_MATCH` statement comparison at these pins. The independent local replay covers the implication from modularity. CI supplies the full 1,405-module Lean build using cached Mathlib. No separate local clean rebuild or independent kernel recheck of the whole closure is claimed. Neither test builds the 14,016-module weak BSD proof. The [SOP-27 peel](SOP27_WHY_PEEL_PR291_HW.md) explains why that scope boundary matters.
