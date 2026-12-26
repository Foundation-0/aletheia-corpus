# The rank of a curve, a loss of dimension, and the cost of a relation

**Technical audit of [openai/math PR 10](https://github.com/openai/math/pull/10) · Family 386 · 19 December 2026 US Central**

**Verdict.** The Millennium claim is the entire rank conjecture for elliptic curves over $\mathbb Q$. The sources state it without additional hypotheses and supply proof terms for both directions. **Independent verification here is partial.** The analytic reduction and terminal comparison checked in Lean. The construction of the two inequalities and the full Comparator comparison remain outside that check. This report makes no determination of Clay acceptance. The most immediately testable transfer is an exact two-centre calculation over $\mathbb F_2$ in Section 7.1. The most direct improvement to the manuscript is the relation-sensitive bound in Section 7.2.

## 1. Evidence, scope and reproducibility

The local PR list and metadata identify one PR head `da599f2cecbc41da346df8a6f7af76ef37f27771`. The initial sparse checkout lacked `overview.tex` and `overview.pdf`. The requested depth-two clone gave merge `25d68c071b4859f800ddbe07a3d51f37830104d2` and first parent `d8a83e95f2784780115951f4e26343f0de305676`. The second parent and merge have identical tree `13ae10ea3f57f27ad97d081884434f99fdc44983`. The complete name/status diff matched the supplied list. All 23,628 changed Lean files matched the initial sparse checkout byte for byte. A concurrent cleanup then removed that checkout, the temporary clone and part of this work. I recovered the scripts, repeated the audit against a separate full clone, and compared the inventories. Ordering of equally frequent import prefixes may vary.

**Coverage limit.** The PDF text of all 2,569 manuscript pages, the TeX including six figure files, the overview, README files and every changed Lean source were processed end to end by script. The four main TeX files alone have 168,021 lines. I closely read selected proof passages, definitions and implementations, including the final arguments, and inspected the pinned Mathlib sources. I did **not** complete a line-by-line semantic reading of all 3,601,958 changed-file Lean lines or all four books. The generated indices are for navigation and replication. They cannot certify a proof. In particular the dependency map below is a source trace of the decisive paths, with some internally packaged lemmas, not an exhaustive kernel dependency export.

The [source lookup](SOURCE_LINKS.md) links the fully prefixed Lean references and every displayed TeX excerpt. The [specification appendix](SPECIFICATIONS.md) preserves all five challenge files and six internal modules including both rank comparisons. All line anchors below use [the PR head](https://github.com/openai/math/tree/da599f2cecbc41da346df8a6f7af76ef37f27771). For each manuscript the exact path is `preprints/<slug>-December-19-2026/build/main.tex`, with `paper.pdf` and `README.md` beside `build/`.

| ID and slug | Pages | Manuscript claim and precise formal scope |
|---|---:|---|
| B · `On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q` | 896 | B 215–293. All elliptic curves over $\mathbb Q$, both rank inequalities. No formula for the first nonzero coefficient in general. |
| S · `Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields` | 606 | S 150–153, 50498–50524. All abelian varieties over number fields, plus an independent elliptic-over-$\mathbb Q$ route. Selmer comparison is also in Lean. |
| R · `The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers` | 988 | R 166–176, 202, 315, 47278ff. Completed symmetric powers $m\ge1$ on $\Re s=(m+1)/2$. Formal scope here is **only $m=1$**, as part of the rank argument. |
| T · `The-Tate-conjecture-for-divisors-in-positive-characteristic` | 79 | T 158–210, 5043ff, 6098ff. Rational divisors on smooth proper varieties over finitely generated positive-characteristic fields, integral over finite fields away from the characteristic. Formal cycle results here cover smooth projective schemes of dimension $\le2$ over finite fields. Also full function-field BSD including the leading term and finiteness of Sha. |

### 1.1 Where the code lives

One Lake package `lean/`, pinned to Lean 4.34.1, with five new challenge JSON/Lean pairs and six statements. See `lean/docs/386.md`. Three library declarations added in `lean/lakefile.lean` are `OAI.ArithmeticGeometry.FunctionField`, `OAI.NumberTheory.BSD.RADCOM` and `OAI.NumberTheory.BSD.RADCOM.Chase`. The last uses module precompilation. The RADCOM options preserve two older elaboration behaviours. Existing library roots contain the other additions.

I use the following **literal path substitutions**. Declaration names after a path are relative to the file's namespace. `N/` expands to `lean/OAI/NumberTheory/`, `E/` to `N/EllipticRank/`, `Rk/` to `N/RankCircuits/`, `D/` to `N/BSD/RADCOM/`, `F/` to `lean/OAI/AlgebraicGeometry/FunctionFieldBSD/`, `A/` to `lean/OAI/ArithmeticGeometry/FunctionField/`, `C/` to `lean/ComparatorChallenges/`. A stem followed by a line number denotes its `.lean` file.

- New source directories under N include BSD (11,816 files below the directory, of which 6,383 below RADCOM), EllipticRank (2,124), RankCircuits (4,691), ShaAV (704), ShaFiniteness (1,155), HeckeWeil (861), StrongArtin (10) and Transcendence (308). The separate root files include BSD, EllipticRank, ShaAV, ShaFiniteness and ShaCohomology.
- F contains 1,595 new files, with a root file alongside. A contains ten. Support includes Blowup, Foundations, IdealSheaf, Resolution, Smooth, Analysis, Algebra, Geometry, Internal, LinearAlgebra, Logic and RingTheory. [scan.json](scan.json) enumerates all groups. The 23,659 changed files split into 23,624 additions and 35 modifications. The 23,600 new Lean files account for 3,592,928 lines.
- The two BSD trees cannot be treated as one sequential argument. The public `N/BSD.lean` also offers `independentPoints`, `rankLowerBound` and `main`. The challenge imports `N/BSD/WeakBSD.lean`, whose core dependency is `N/BSD/RADCOM.lean`. Following every similarly named chapter would misidentify the actual dependencies.

### 1.2 Trust boundary

The five configurations each permit only `propext`, `Classical.choice` and `Quot.sound`, set `enable_nanoda` false and have empty `definition_names`. [headers.json](headers.json) compares all six printed headers after collapsing whitespace, including the binder text in each header. All match. A second [comparison](spec_blocks.tsv) checked the text of 145 support declarations, including instances and a lemma, using the corresponding implementation directories. Of these, 142 matched after removing comments, normalizing whitespace and stripping leading visibility modifiers. Three matched after normalizing explicit instance names. In `C/ShaFiniteness:51–52` the local topology and discreteness instances are anonymous. In `N/ShaFiniteness/Comparator:43–46` they have names. In `C/FunctionFieldBSD:483` the localization algebra is named while `A/LFunction:54` leaves it anonymous. Both sides use `v.localization.toAlgebra`. No unmatched body remained under this test. It does not compare elaborated universes, section variables, instance resolution or the consequences of different imports. [DEFINITION_MAP.md](DEFINITION_MAP.md) links the full challenge definitions and same-name candidates in the implementation.

| Comparator entry | Solution | Approximate local import closure / PR files in it |
|---|---|---:|
| `C/BSD:56` | `N/BSD/WeakBSD:96` | 14,694 / 14,178 |
| `C/ShaAV:126` | `N/ShaAV/Comparator:107` | 5,493 / 5,262 |
| `C/ShaFiniteness:74` | `N/ShaFiniteness/Comparator:113` | 4,946 / 4,715 |
| `C/FunctionFieldBSD:721` | `F/Comparator:18` | 3,585 / 2,251 |
| `C/TateDivisorsSurface:327,339` | `F/Comparator:57,70` | same root as function-field BSD |

The six `sorry` tokens are at `C/BSD:57`, `C/ShaAV:128`, `C/ShaFiniteness:75`, `C/FunctionFieldBSD:749` and `C/TateDivisorsSurface:335,347`. These are challenge stubs. No challenge module appeared in the computed solution closures. I found no solution `sorry`, `admit`, custom `axiom` or `constant` declaration, `native_decide`, `sorryAx`, `mkSorry`, `implemented_by`, `skipKernelTC` or `ofReduceBool` in the source scan. The scan included 1,626 additional pre-existing local modules. For false positives see [matches.tsv](matches.tsv) and the reduced [tokens.tsv](tokens.tsv). For example `D/C07/Batch/Extern:173` names a theorem `extern`. `constant` occurs as a structure field. `lean/lakefile.lean:329` really does contain `unsafe env.evalConstCheck` in existing build tooling. The diff did not add that call. I also inspected the [42 lexical matches for opaque declarations](opaque.tsv). One is a comment about the transfer compiler. The remaining 41 include explicit definitions. A lexical scan cannot rule out generated axioms, an inconsistent imported component, a kernel issue, or an elaboration failure.

**Statement elaboration.** All six challenge statements elaborated on Lean 4.34.1 with one expected placeholder warning per statement. This took two runs. [The first log](first_challenges.log) reaches function-field BSD before the checkout disappears. [The second log](challenges.log) starts with both Tate declarations using byte-identical copies. I stopped the duplicate function-field check. The header comparison also includes all three internal local assignments through the final leading-coefficient limit in function-field BSD. These checks establish that Lean accepts the questions.

**Proof checks.** Against Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` I compiled six unmodified modules including `Rk/Analytic/HW/Radial` and `N/BSD/Assembly`. I also compiled a deliberately parameterized [adapter](Adapter.lean) preserving the final conversion with explicit inputs for `MainStatement` and the Dirichlet-series identification. [adapter.log](adapter.log) records `#print axioms` for `of_bounds`, `upper_of_arithmetic`, `Radial.rankBound`, `Radial.ellipticRH`, `IsCompletion.radial_iff` and that adapter. Each lists exactly the permitted three. These are implications from inputs. **No axiom report for the actual six top-level solutions was obtained.** Comparator was unavailable locally. A full build would require the proof-producing modules and pinned dependencies, including the repository patch in the larger project. For a decisive check replay the five JSON configurations per `lean/ComparatorChallenges/README.md`, then print axioms of each solution plus `EllipticRank.arithmetic`, `RADCOM.Join.LowerShort` and `SAV.cor10` in their solution environments. Never import a challenge in the corresponding solution session.

## 2. Which Millennium problem, exactly?

[Wiles’s Clay text, p. 2](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf) specifies the first nonzero Taylor exponent at one. Remark 1 separately describes its coefficient. In Wiles's incomplete product, a finite set of primes is omitted. For good reduction the reciprocal factor at one is $\#E(\mathbb F_p)/p>0$, since the identity is present. In bad reduction the possible values are $1-1/p,1+1/p,1$. These factors are holomorphic units near one. Multiplication changes the leading coefficient but preserves its order. Thus the label “weak BSD” is entirely compatible with full coverage of the **prize statement**. The namespace and the distinction between rank and coefficient correct two points in the preliminary triage.

### 2.1 The exact Lean boundary

The namespace of the challenge theorem is `WeierstrassCurve.Affine.Rat`. Its variables and the definitions it unfolds are below, with their source namespaces indicated separately. See `N/BSD/WeakBSD:64–104` and `C/BSD:23–57`.

```lean
-- HasseWeil
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

-- WeierstrassCurve.Affine.NumberField
variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : Affine K)
def WeakBSD : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

-- WeierstrassCurve.Affine.Rat
variable (E : Affine ℚ) [E.IsElliptic]
theorem weakBSD : NumberField.WeakBSD E := by
```

The definition is generic. The theorem specializes to rational coefficients. A meromorphic function can be reassigned a value at an isolated point without changing its punctured germ. Nor does the numeral returned by `finrank` alone exclude an infinite rank. The proof handles both issues by providing the stronger statement `OAI.NumberTheory.BSD.MainStatement` at `N/BSD/Statement:17–22`.

```lean
def MainStatement : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    (∃! L : ℂ → ℂ, EllipticRank.IsLFunction E L) ∧
    ∀ L : ℂ → ℂ, EllipticRank.IsLFunction E L →
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧
        EllipticRank.pointRank E = (a : Cardinal)
```

`E/Statement:20,29–38,41–46` supplies the actual data. `pointRank` is `Module.rank ℤ E.toAffine.Point` including infinity. `localFactor` constructs the prime instance, base changes to `Padic p.val`, takes `localPolynomial (PadicInt p.val)`, evaluates its integer coefficients in $\mathbb C$ at $p^{-s}$ and inverts. `IsLFunction` requires `Differentiable ℂ L` and `HasProd (localFactor E s) (L s)` for every $\Re s>3/2$. `Upper` also includes uniqueness, nonvanishing in that region and a finite order with cardinal rank at most that order. `N/BSD/Statement:25–29` defines `Lower` with **every** natural $m$ below the analytic order.

Mathlib anchors relative to `Mathlib/` are `AlgebraicGeometry/EllipticCurve/Weierstrass:367` (unit discriminant), `AlgebraicGeometry/EllipticCurve/LFunction:43–59,79–85` (minimal model, residue cardinality, point count, split tests, power series inverse, Euler product over height-one primes and the Dirichlet series), `Analysis/Analytic/Order:47`, `Analysis/Meromorphic/Order:50` and `LinearAlgebra/Dimension/Finrank:62`. The residue fields used here are finite. Matching two Euler products needs proof, since one runs over rational primes and the other over prime ideals. The adapter uses the entire witness, finite cardinal equality and `Module.finrank_eq_of_rank_eq` before converting order via `AnalyticAt.meromorphicOrderAt_eq` and `ENat.map_natCast`. The expression is never evaluated by summing the original Dirichlet series at one.

## 3. The proof spine in source order

[imports.tsv.gz](imports.tsv.gz) gives file hashes and immediate imports, [lean_index.tsv.gz](lean_index.tsv.gz) candidate declaration positions and [join.tsv](join.tsv) the explicit references in each of the 754 generated Join theorem bodies. All 754 are reachable from `Join.MainStatement` by that syntactic criterion. A reference to a service can package many proofs. The trace does not silently promote a typeclass field to an established theorem.

### 3.1 Upper bound and elliptic RH

1. `Rk/LT/Coda:10`, `LT.modularity` applies `XL.Assembly.modularity_of_might might`. `Rk/XL/Modularity:16–24` asks for an atlas with matching polynomials at **every** rational prime and provides `Modularity.completion`. `Rk/Arithmetic:42–47,74–76` requires entire $L,\Lambda$, equality with the completion using **some** positive $N$ on $\Re s>0$, and reflection with sign $\pm1$. It does not assert a minimal conductor. A different positive $N$ changes the factor by a nonvanishing exponential. This existence branch prevents a vacuous RH implication.
2. `E/Main:15–24`, `arithmetic` uses `placeAPI`, `production Desk.luxury`, `Tunnel.stood`, `Down.activate` and `Down.finish`. `E/Down/Finish:19–28` installs the soundness, tightness, passage, engine and variation services and supplies `MW.Breeze.coupons`. `E/Down/Test:23–45`, `Down.arithmetic` constructs **one** environment for both the tests and the rank estimate. `Rk/Assembly/Sink:28–45`, `Cab.airBudget` uses simultaneous choices, `Clutch.launch` and the two `budget` calls. `Rk/Assembly/Air:49–63`, `AirBudget.tests` intersects the good-prime set with the requested cofinite set and calls `Budgets.deliver`.
3. `Rk/Analytic/HW:18–21,33–50`, `HW.Tests` and `arithmetic_of_window` use `PNT.Effective`, `EC.existence` and the tests just constructed. `Rk/Window/End/Large:91–111`, `CellTests.radial` combines the raw and twisted estimates, the long test and rank bounds using `Palette.hot` and `radial_of_large`. `Rk/Analytic/HW/Continue:30,69,110`, `primitive`, `continued_pitch` and `continued_scores` pass to the continued function. This is the hard input to the checked analytic reduction. Bounding real values only along the radius would not exclude off-axis zeros.
4. `Rk/Arithmetic:59–67`, `HW.Radial` requires a witness agreeing with the Euler product, differentiable and nonzero in $\Re s>1$, and, for each natural $r$ below point rank and $c<r$, eventually
   $$c<x\,\Re\!\left(L'(1+x)/L(1+x)\right)\qquad(x\downarrow0).$$
   `Rk/Analytic/HW/Radial:43–64` identifies continuations locally, transfers the estimate and proves `estimate_iff`. Factoring $L(1+x)=x^a g(1+x)$ with $g(1)\ne0$ makes the limit $a$. At 119–131 `Radial.rankBound` excludes order $\infty$ using the identity principle and nonvanishing at 2. If rank exceeded $a$, using $r=a+1$ contradicts the estimate. At 133–153 `IsCompletion.zero_iff` removes Gamma and the nonzero factors, and `Radial.ellipticRH` reflects a putative left zero to the right. At 155ff `IsCompletion.radial_iff` proves the equivalence for an existing completion. **This equivalence precludes treating the word “radial” as an explanation.** The explanation must come from the tests.
5. `E/UpperOfArithmetic:12–19`, `upper_of_arithmetic` and `N/EllipticRank:10–11`, `upper` supply the entire witness, uniqueness, and the bound. `D/Join/Part01:54–56` passes that actual proof as `Join.EllipticRank.Upper`.

### 3.2 Lower bound from a zero

1. `D/HasOrder:18–26`, `HasOrder` includes the **original** curve, ellipticity, variable change to a short integral model, the original $L$ and the exact order $a$. `LowerShort` requires $a>0$ and produces $a$ points with zero integer relation kernel. No bad-prime transfer is assumed by changing the model.
2. `D/Hub/Spine:97–168`, `Spine.lowerShort` builds the tower, a simultaneous system for the actual curve and an auxiliary curve, a packet supply and common rotation (`C04.Construction.simultaneous`, `C06.Stage.build`, `C07.Stage.build`). `D/C09/Stage:38ff`, `C09.stage` gets `PacketBound` from the energy theorem, the phase collision and `AnalyticInput.ramps`. It produces the matrix laws for `C10.Room.Service.exists_room`.
3. **Shared dependency.** `D/Join/Part15:252ff` and `D/Join/Part16:74ff` wire `C09.Energy.provideAnalyticInput`. In `D/C09/Energy/Analytic:250–269`, `Elliptic.bound` extracts `(har E hE).2.1`, the elliptic RH component, then uses `spectral`, `logarithm` and `coarse_ramps` (`D/C09/Energy/Formula:219`). `D/C09/Energy/Ramps:23–35` sums only $j=1,2$ and uses normalized traces $t,t^2-2$. The assertion is `Coarse (fun x => ramps S (pairTrace W.tr) x + a * x^2 / 2)`. It controls **differences** by $C(1+|x-y|)$. This is distinct from the book's all-power limit. For $j\ge3$, Hasse bounds make the absolute sum of $\log p\,p^{-j/2}$ finite, so those ramps have bounded Lipschitz cost. Dropping squares would lose a borderline term. The branches share analytic work without assuming the desired rank equality.
4. `D/Hub/Spine:57–94`, `inner` and `calibrate` pass to successive limits with coordinates and transfer the variation. `D/C10/Wiring:35`, `C10.spine` supplies `C10.Spine.realize` at `D/C10/Spine:10ff` with parameter $1/a$. `D/C11/Spine:14–33`, `C11.stage` constructs labels and operators and calls `CToE.exists_frames` on `Fin (4*a)`. In `D/C11/CToE:37–44`, `cToE` combines spectrum, expected moments and `DToE`. The concrete sources are `D/C11/Moment/MomentPf:34ff`, `Moment.momentTheorem`, `D/C11/Gram/Rank:114ff`, `Gram.rank_bound`, `D/C11/Gram/Thin:120–132,205ff`, `rank` and `proveThin`, then `D/C11/Frames/Proof:136ff`, `fromDToE`. Compare `D/Join/Part19:249,264,275,283` and `Part20:95`. The rank ceiling is explicitly a real matrix rank $\le4a$.
5. `D/Hub/Spine:150–168` installs a final limit, saturation and splitting, then calls `C12.Stage.align`, `C13.Stage.exists_mix` and `C15.Stage.points`. Implementations include `D/C12/StageProof:98`, `D/C13/Assembly:10` and `D/C15/StageProof:28–56`. The last chooses five separate positions per axis and a common threshold dominating $200a$ and the propagation and comparison thresholds. It uses `ReturnsThm.simultaneous`, propagation, comparison, support and independence. `D/Join/Part23:256–319` records the concrete providers.
6. **Forcing a kernel.** `D/C15/SmallPolynomial:210`, `exists_many` and `D/C15/ChargeBlocks:38,78`, `noChain` and `exists_noChain` implement the budget contradiction. `D/C15/Force:119,166,189,259,272,285,302,310` tracks initial degree, a step, final degree, `Trial.charge_block`, `Trial.impossible`, `Found.locate`, `Found.support` and `Mix.provideSupport`. The Lean block bound here is `0.0001 * (t.rank * t.duration q) ≤ ∑ i ∈ Finset.range (block b.n₀ t.F.L q), t.fee (j+i) q`. It would be wrong to attribute the book's 0.98 to this lemma.
7. **Rationality.** `D/C15/ExcludedPrime:64–84,99–126` uses `frequently_derangement` and `frequently_excluded`. On a nontrivial transitive orbit Jordan gives a fixed-point-free element. `Chebot.often`, supplied from `Rk/XL/Seed/Swoop:13`, realizes the avoidance on arbitrarily large primes. `D/C15/Ranging:26,41,184,198`, `frequently_avoids`, `Session.Catch.excludes`, `Found.rational` and `Found.finish` force rational labels. The manuscript instead uses an ideal count. Both proofs first freeze the label.
8. **Checking a possible loophole.** `D/C15/Endpoint/Rectangle:22–24` defines `Site` by an implication. `Endpoint/Combine:129–137`, `rational_site` can return zero when no point realizes the labels. It would be invalid to infer existence from this step alone. `axis` and `track` (144–189) retain a nonzero ticket with simultaneous support for arbitrarily large widths. `Endpoint/Splitting:243ff` and `Endpoint/Descent:235,245` connect that ticket to an energy ceiling for any relation. In `Endpoint/Combine:214–240`, `Track.independent` uses `fresh`, `Splitting.split`, `Descent.bound` and `gain` on the **same** scaled relation. A dummy zero among the returned points would itself give a basis-vector relation. It is ruled out by this later argument, conditional on those providers.
9. `D/C15/Endpoint/Geometry:16–49,119–148,158–176ff` sets depth $8a$, mass $\sum |v_i|^2$ and scale $10\cdot\mathrm{depth}\cdot\mathrm{mass}$. `fresh` scales a relation into the eventual range. `weighted_bound` supplies `fits_four` and `le_Q_add_S`. `gain` gets at least $10aR\,\mathrm{scale}$ against `Track.enough` (`Combine:197–208`). This route uses a common $R$, $4S$ and a half-square estimate. The paper uses $R_i$, $3S$ and an optimized minimum. The improvement below addresses the latter.
10. `D/Join/Part24:147–187` supplies all 26 displayed arguments to `Spine.lowerShort`, then `Join.Lower` and `Join.MainStatement`. `D/ShortBridge:11,23,38,59` uses `reduce_short`, `torsion_indep`, `independent_of_short` and `lower_of_short`. The case $m=0$ is immediate. Otherwise `Upper` gives finite $a\ge m$. The change of variables gives a group equivalence, `LinearIndependent.map'` and `Fin.castLEEmb` retain $m$ directions, and `Module.le_rank_iff` concludes. An integer relation with torsion image becomes a zero relation after multiplying by its positive order.

### 3.3 Assembly and equality of functions

`N/BSD/Assembly:8–14`, `of_bounds` takes the $a$ from `Upper` and applies `Lower` with exactly that $a$, ending in `le_antisymm`. `N/BSD/RADCOM:11–25` exports `main`, `lower` and `independent`. In `N/BSD/WeakBSD:31–48`, `atlas_coeff` compares coefficients 1 and 2 of local polynomials using `N/Transcendence/Modularity/GalEC/Model:202`, then the Euler recursion `N/Transcendence/Modularity/Euler:169` and `GalEC/EulerProof:35`, `EC.LFunction_eq`. At 50–59 `lSeries_eq` uses `Rk/XL/Classic/Song:79`, `Atlas.euler` and uniqueness of `HasProd`. At 96–104 `WeierstrassCurve.Affine.Rat.weakBSD` invokes `RADCOM.main` and that identification. This last step is the exact point where the internal product and Mathlib's series meet.

### 3.4 Companion specifications and where their force comes from

**S.** `C/ShaAV:36–41,53–58,76–127` takes a proper geometrically integral group object over $\operatorname{Spec}k$. It gives its geometric points the discrete topology. The displayed `continuousCohomology 1` class must restrict trivially at every infinite place and every height-one prime of the integers. The coefficient morphism in the challenge is the identity on the restricted global coefficient system. In the usual local group the points are over the algebraic closure of the completion. This is a real specification distinction. `N/ShaAV/Comparator:67–117` maps a locally constant crossed representative into that larger system, checks coboundaries, then proves finiteness by **injection**. An injection from a possibly smaller group alone would not establish the usual assertion. The direction that matters is already provided by `SAV.main` at `N/ShaAV/Finiteness:44`, with `Statement/Finiteness:26–35` and `Statement/H1:138` defining localization to $A.H1(K_v)$. `afterBaseChange` uses `Bridge.noSimpleBad` (`N/ShaAV/Bridge:45`) and descent. `N/ShaAV:18`, `SAV.cor10` via `Selmer/Conclusion:14` proves `Statement/Selmer:192ff`, including injective Kummer map, finite quotient, greatest divisible range, corank equality and equivariant Tate-module comparison.

For the elliptic theorem `N/ShaFiniteness/Statement:70–84,129–183` defines the cocycle quotient and genuine localization to real and $p$-adic targets. `N/ShaFiniteness:38ff` uses `Spec/Main:43`, `reduceToSeed` and `Assembly/Top:19`, `impossible`. `Assembly/Detection:61–66` explicitly combines `EdgeCollision.collision` and `detection`. `N/ShaFiniteness/Comparator:58–121` transfers the result. S 50131–50139 and 50498–50524 show the quantitative reason. Unbounded periods give $P=\log p\to\infty$. Packing finds a nonzero signed difference with $|\delta_e|\le P^{-4}$ while repeated readings give $\delta_e\ge c_{X,F}/P$ uniformly. The model, map and local weights must agree. Picking different models would destroy the contradiction. B 1170ff invokes the packing machinery, without taking Sha finiteness as a premise.

**R.** `Rk/Arithmetic:42–76` and `E/Main:15` contain the quantified completed-function result and its proof route. R 47221–47229 bounds a weighted correlation on two separated short intervals uniformly in their positions. Flipping one wave extracts the cross term. R 47278ff combines this with continuation and reflection, using automorphy for higher powers and a separate CM decomposition. In unitary coordinates the line is $1/2$. The CM middle monomial is trivial when $4\mid m$, so one removes a zeta factor before stating entireness. R 46959–46965 gives the crucial two-sided estimate
```tex
0\le E(P,t_0)-\rankan|q(P)|^2\le C_E\delta(P)^2.%
```
The lower bound tests cancellation by adding a long wave of opposite mixed degree. A single positive upper bound would never identify the coefficient. No new general GRH theorem follows from the formal $m=1$ result.

**T.** In `C/TateDivisorsSurface:34–99,164–275,281–323`, line cocycles and coboundaries present Picard data. Kummer data specify finite-level cohomology, compatible projections, the multiplicative sheaf and the first Chern class via extension composition. `geometric` is inverse finite-field Frobenius. `cycleZ` and `cycleQ` linearly extend the class and pull back to the algebraic closure. `F/Comparator:57–98` quantifies a Picard system, then for each prime a Kummer system, then all eligible schemes and algebraic closures. It identifies the **range** with the fixed set, without claiming injectivity on Picard. `A/TateSurface:13–14` uses `Mu.FinishSurface.functionBSD.theoremB`. The integral branch invokes `Mu.conclusion_surface`. See `F/Assembly/TateSurface:210,226,250` for `SurfaceTate.Exclusion.functionBSD`, `Mu.SurfaceStrong.functionBSD` and `Mu.FinishSurface.functionBSD`. An excess fixed class would give growing Brauer data and a forbidden rank test. T 803–843 specifies one tensor letter per cell per summand, bounded-order exception subgroup, $s\asymp t^2$, simultaneous approximation and workspace $\log\dim W=o(st)$. A rank fraction $\ge1-t^{-10}$ on all zero inputs versus $\le1-\delta$ on all charged ones would permit excessive information exchange. The geometric work constructs the test under the contrary hypothesis (T 1713ff, 2928ff, 5016ff). Neither arbitrary matrices nor arbitrary circuits meet those requirements automatically.

**Function fields.** `C/FunctionFieldBSD:99–224` ranges over smooth projective geometrically connected curves of dimension one over finite fields and proper geometrically integral group objects over their generic fields. Lines 237–324 define points, duality, model heights, Néron–Tate pairing, torsion and regulator. Lines 333–553 specify étale pullbacks, inverse-limit data, inertia invariants, determinant and nonzero Euler-product continuation. The determinant uses $t/q_v$ and evaluation uses $q_v^{1-s}$, together giving $q_v^{-s}$. Lines 565–717 specify Néron models, Lie sheaf Euler characteristic, component counts and actual local maps on represented sheaves. The target is
$$c=\frac{|\Sha|\,\mathrm{Reg}}{|A(K)_{\rm tor}|\,|A^\vee(K)_{\rm tor}|}\,q^{\chi(\mathrm{Lie}\,\mathcal A)}\prod_v c_v.$$
`F/Comparator:18–55` includes existence of the structures, finite generation, finite Sha, uniqueness of the local polynomials, a continuation, nonzero $c$, order and the punctured-limit formula. `A/BirchSwinnertonDyerTheorem:13–17` calls `StatementComparison.birch`. `F/Assembly/BirchSwinnertonDyer:471,481,497,512,518,525` supplies `KatoTrihan`, `Mu.SurfaceBr`, `MinSha`, `TheoremA`, `ProperHeights` and local setup. The existential models are constrained by substantial compatibility laws. I have not independently proved the canonicity of every presentation or the equivalence of all such systems. This leading term lives in positive characteristic. It supplies no missing real period for a curve over $\mathbb Q$.


## 4. Nine successive why questions

Write $r$ for analytic rank and $m$ for a number of independent points. In each layer T1 checks the meaning of the words, T2 tests what is specific to this setting, T3 names the needed hypothesis, and T4 gives a boundary or states explicitly why the layer is still open. Short source equations below preserve the manuscript macros.

### 1. How does one number count two apparently different things?

At $p$ the graph of $F^j$ meets the diagonal simply at each fixed point since $dF^j=0$. Removing both fiber components leaves B 620–670,
```tex
  (\Gamma_0-H-V)\cdot(\Gamma_j-p^jH-V)
        =\#C(\F_{p^j})-1-p^j=-A(p^j).
```
Here $A(p^j)=1+p^j-\#E(\mathbb F_{p^j})$. Evaluating a section on both graphs forces equal values at crossings. This turns the count into the length of a cokernel. After weighting,
$$T_L=-\frac2{L^2}\sum_{p\nmid N,\ j\ge1,\ j\log p<L}
    (L-j\log p)\,A(p^j)\log p/p^j\longrightarrow r.$$
On the other side, moving flags by $m$ height-orthogonal independent directions costs at least $m$ in the same normalization. In reverse, varying a coupled vanishing condition reveals a loss $r|q|^2$ and eventually $r$ independent points.

**T1** The count is measurable as a cokernel length. **T2** Simplicity of crossings comes from Frobenius, while the evaluation argument works for other transverse graphs. **T3** A common arithmetic source and the analytic limit are indispensable inputs. **T4** A tangency $y=0,y=x^2$ has one distinct point but length two. Raw point count cannot replace length. Why should lengths at different primes add in the required comparison?

### 2. Why does the upper bound leave exactly one unit per direction?

Two estimates are made on the **same** gain array. The extra copy of each translated flag gains canonical height. Keeping the total increase small compels a loss elsewhere. Local coincidences limit that loss. Here are the actual competing estimates in B 2102–2122.
```tex
 W_j=\sum_i\ell_i(fs)_iG_{ij},\qquad
 \sum_{j=1}^N W_j\ge2\rankalg e^{-\rankalg/\lambda}
                         -O_{E,\lambda}(L^{-1/200}).
```
```tex
 NW_j\le 2h_j\big(\rankalg A_\lambda+\mathcal Q
                        +O_{E,\lambda}(L^{-2/25})\big).
```
With $2\sum h_j=N+5$ this gives $\mathcal Q\ge[2N/(N+5)]m e^{-m/\lambda}-mA_\lambda-O_{E,\lambda}(L^{-1/200})$ for maximal $m$. Take the infimum in layouts, lower limit in $L$, then $\lambda\to\infty$ (B 44000–44027). The mean dominates the infimum. The Frobenius recurrence on centered rates gives correlation $p^{-j/2}A(p^j)$ and crossing length supplies the other $p^{-j/2}$. Overlap of shifted intervals supplies $L-j\log p$. See B 865–919, 1462, 1858, 1952 and 10175ff.

**T1** The budget is a sum of defined gains with different lower and upper witnesses. **T2** If $a_p=0$ the recurrence goes $A,B,-A,-B$ and cannot determine the adjacent covariance by division. Averaging both origins kills that covariance. **T3** The errors must be uniform before optimizing. **T4** For $f_L(t)=-1_{t=1/L}$ on $[0,1]$, every fixed $t$ has limit zero while every infimum is $-1$. The order of operations matters. A one-sided budget still cannot produce points.

### 3. Why did a first-derivative strategy lose the data?

For $r>1$ both $L(1)$ and $L'(1)$ vanish. Multiplication by a holomorphic quadratic twist factor preserves both zeros. A first derivative of the product cannot distinguish orders two and five. A Selmer corank also contains a possible contribution from the divisible part of Sha. B 353–387 explains these two bottlenecks. This diagnoses those approaches. A universal claim about **every** historical attempt would exceed the evidence. The inversion here measures a second variation of a family of conditions whose coefficient encodes the **entire** multiplicity.

At fixed marginal degrees use the odd phase perturbation $e^{x/2}P=1_I(x)(B+4\langle\gamma,q\rangle)/L$, $B\ge8|q|$. Haar mean zero and covariance $I_4/4$ fix the marginal changes at zero and the mixed change at $q$ (B 946–1005). R 46959ff prices it. With positive semidefinite admissible $D$, B 44112–44131 gives
```tex
     [u_1\cdots u_n]\det(I+\operatorname{diag}(u_i)D)^{\rankan} .
```
In two variables, same-copy choices contribute $r(D_{11}D_{22}-|D_{12}|^2)$ and distinct copies $r(r-1)D_{11}D_{22}$. Thus the uncoupled product minus the actual width is exactly $r|D_{12}|^2$ in the limit. The determinant here is the positive fourth root of the real determinant in the stated convention.

**T1** Both the coupled and uncoupled quantities are defined before point recovery. **T2** The factor 4 is a covariance normalization, specific to this phase representation. **T3** A singular phase covariance leaves its orthogonal complement invisible. Positivity in the two-variable model requires $w_1 w_2\ge r^2|q|^2$ with $w_i=rD_{ii}$, $r>0$. **T4** A phase supported on a line kills every orthogonal perturbation. An observed quadratic coefficient alone still need not count directions.

### 4. Why is polarization the portable step?

On a real vector space $V$ take a nonnegative quadratic loss $Q$. Its symmetric bilinear form is $B(x,y)=(Q(x+y)-Q(x-y))/4$. On the quotient by its radical $B$ is positive definite. This construction determines a realization up to isometry of its span. B 44135–44144 obtains variations **on the same subobjects** by a second coupling that cancels the first on projection. That compatibility is where the abstract operation earns its use.

**T1** $Q$ must be measured independently from a rank target. **T2** This formula needs 2 invertible. Over $\mathbb F_2$, $x^2$ has zero bilinear polarization. **T3** Positive marginals are insufficient. Cross terms must obey the quadratic identities. **T4** The pairs $(e_1,e_1)$ and $(e_1,e_2)$ have the same individual squared lengths and ranks one and two. Mixed queries distinguish them.

**Stage A.** In the paper a translated condition changes the widths of sections. Its mixed second variation produces a frame, shortening produces supported functionals, and an integral map bounds the slope attached to every dependence. Each changes the kind of object being studied.

**Stage B.** Retain precisely the joint loss, an upper bound on dimension, incompatible support spaces, a separate bounded-potential argument to reach them, and the relation test below. For the potential step alone, if all transitions were injective and forced $p_{j+1}-p_j\ge a_j-b_j$ with $p_j\in[L,U]$, then $\sum_j(a_j-b_j)>U-L$ is impossible. The conclusion requires that failure of injectivity has the advertised support. This additional input is explicit in the typed chain.

**Bare key submitted verbatim** in [key.txt](key.txt) and used for the interposition call.

> Input: a lattice L, a real inner product space H, a positive quadratic form D on L_R, a linear map U:L_R→H, and dual subspaces J_x in a common space with J_x∩J_y=0 for x≠y. Polarize a quadratic loss on shared tests. For a random positive semidefinite Gram operator of rank ≤d with padded eigenvalues λ_i, E Σ(λ_i−c)^2<c² (c>0) gives a full d-mode witness. Decode nonzero kernels supported in J_x uniquely. Given an additive map P:L→A to an abelian group from decoded labels, test every relation v by all multiples kv. If for each such v, for unbounded k, the infimum of ||z||²/u+h||z+kUv||² over z∈H is ≤h(k²D(v)+o(k²))/(1+hu) with h,u>0, completing the square forces ||Uv||²≤D(v). Thus strict separation U*U>D implies injectivity modulo torsion. The Gram witness, support, and relation cost need separate proofs.

The notation $U^*U$ means the pullback form. The chain is typed as
$$
\{\text{joint quadratic probes}\}\to
\{\text{positive forms on }V/\mathrm{rad}\}\to
\{\text{frames}\}\dashrightarrow
\{0\ne K_i\subset J_{x_i}\}\to
\{P:L\to A\}\dashrightarrow
\{\ker(L\to A/A_{\rm tor})=0\}.
$$
Each dashed arrow requires an additional construction. An independent upper budget is needed to upgrade a lower dimension to equality. This is a composition of tests, with **no universal functor from a real frame to an arithmetic point**.

### 5. Why does the second moment get the dimension right?

Independent signs give $\mathbb E[\xi\xi^\top]=I$ although each sample has rank one. B 52894–52900 measures a different object. For $d=4r$ it pads the positive eigenvalues of $G/m$ to length $d$.
```tex
 \mathbb E\left[
   \left(\frac{\operatorname{tr}G}{m}-\rankan\right)^2
       +2\sum_{j=1}^d\left(\lambda_j-\frac{\rankan}{d}\right)^2
 \right]\le \frac{C}{m}.
```
Why can one estimate this? Averaging $(\epsilon^TG\epsilon)^2$ over independent signs leaves $(\operatorname{tr}G)^2+2\|G\|_F^2-2\sum_iG_{ii}^2$. The diagonal error is controlled separately. In B 52916–52946 the delicate dependence is $\mathbb E[h_i\mid\mathcal L_1,\ldots,\mathcal L_n]=\mathbb E[h_i\mid\mathcal L_i]$. Embed copies sharing just row $i$ and average all other rows. The $L^2$ error decays as $k^{-1/2}$ while the shared variable stays bounded in $L^2$. This justifies the mixed moments without declaring independent quantities that were built together.

**T1** This is a bound on per-sample deviations. **T2** For any $c>0$ one missing eigenvalue costs $c^2$ in the unweighted sum of squares. **T3** The ceiling $d$ and control of all modes are needed for the claimed exact dimension. **T4** $\operatorname{diag}(c,\ldots,c,0)$ attains the unweighted threshold. Section 7.3 finds the sharp threshold when the trace term is retained. Rank is now certified, but it lives on an auxiliary object.

### 6. Why are $4r$ real directions worth only $r$ candidates?

B 54640ff and 55886ff align two commuting quaternion actions and realize translations with a common slope law. $\mathbb H\otimes_{\mathbb R}\mathbb H^{op}\simeq M_4(\mathbb R)$. Matrix units split the module into four equivalent summands. Their isometric identification uses adjoint compatibility. One summand supplies $r$ orthogonal directions with the required compatibility, in the construction's enlarged space where necessary. B 58555–58591 then gives simultaneous returns at a good prime, $|c_i|\ge R\to\infty$, and, separately, uniform comparison for the two pencils at widths $n,qn$.

**T1** A choice of $r$ arbitrary eigenvectors has no specified action on the original data. **T2** For a unital $M_b(\mathbb R)$ action the multiplicity is dimension divided by $b$. **T3** The off-diagonal matrix units need to act invertibly between the diagonal images. **T4** The maps $E_{ij},E_{ji}$ compose to the corresponding projectors. A representation of just the diagonal algebra can have dimensions $(4,0,0,0)$. Equal splitting is then false. The action provides compatibility, not a rationality theorem.

### 7. Why must a local return ever produce a global kernel?

Fix a lower width, then a finite set of test primes, and only then a large common third width. Two diagonal comparisons convert $U(X)=U(Y)^q$ into the one-variable test $\Phi_q(V)=V_0V_1^q-V_1V_0^q$ (B 61645–61664). A small common binary form enables repeated shortening. **Assume all steps remain injective in characteristic zero.** Then rank is unchanged, and on equal-length reductions the cokernel length equals the kernel length. Lost degree must be paid for at every prime. B 61747–61756 states
```tex
\operatorname{slope}(J_{j+1})\ \ge\
\operatorname{slope}(J_j)-C_E-S/b^2+
       \rho\sum_{q\in\mathcal P}\lambda_{j,q}\log q.
```
```tex
\sum_{j\ \mathrm{in\ the\ block}}\lambda_{j,q}\ge 0.98.
```
The block length is $bnq$. Length subadditivity for composite kernels is sufficient. Telescoping and taking the large-width limit yields B 61765–61775,
$$2(R+\|\mu\|^2)+C_E\ \ge\ (0.98\rho/(bn)-1/b^2)\,S,\qquad S=\sum_{q\in\mathcal P}\log q/q.$$
The book takes $b\ge4n/\rho$, leaving at least $2.92/b^2$ as the coefficient. Positivity of the displayed coefficient alone requires $b>n/(0.98\rho)$. Fix $b$ before increasing $S$. Some generic kernel must occur. The scalar abstraction is a bounded potential whose hypothetical injective transitions have total required increase greater than its range plus all losses.

**T1** Positive local kernels alone are insufficient. Multiplication by $q$ on $\mathbb Z$ is injective and reduces to zero. **T2** Any common additive cost measure with the same budget gap works. **T3** Uniformity over the cuts and the order of the quantifiers control whether costs add. **T4** With a zero net price, a constant potential and equal charges and rebates satisfy every scalar inequality forever. A positive net gap is forced for this argument.

### 8. Why does support select a single rational point?

At first failure the generic kernel is supported on the finite divisor of the multiplier. The fixed lower cut and diagonal transfer force one support point (B 61776–61794). For a line of degree $b$, simultaneous jets of length $k$ at distinct $P,Q$ are independent when $b>2k$, by vanishing of $H^1(L(-kP-kQ))$ on a genus-one curve. Their dual images have zero intersection. At equality take $L=\mathcal O(kP+kQ)$, so the residual line is trivial and the evaluation map loses one rank. Each individual projection is still surjective. Its two dual images have a one-dimensional intersection. That is a genuine sharpness example.

A point over an extension can also be unique. Rationality needs another test. B 61796–61829 applies both pencils. For a coordinate field of degree $d$, at all sufficiently large unramified $q$, sectors without residue in $\mathbb F_q$ contribute zero. The length fraction in a degree-one sector is $1/d$. Thus at least $0.98d$ such places are needed. For $d>1$ choose two per prime. With one distinguished second-type factor of norm $q$ and arbitrary products of first-type factors of total norm $t\le X/q$ coprime to the excluded primes, unique ideal factorization gives $\gg X\sum 1/q$ ideals versus $O_F(X)$. The latter bound follows by a small box in an integral basis and the bounded norm of $(u)I^{-1}$.

**T1** Support, uniqueness and rationality are separate claims. **T2** The degree bound uses genus one. For genus $g$ the same sufficient vanishing test is $b-2k>2g-2$. **T3** Keep one coordinate field fixed over primes. **T4** An algebraic irrational can lie in the residue field at infinitely many primes, as $i$ does at primes $1\bmod4$. Changing the point with the prime destroys the inference.

### 9. Why can the recovered points have no hidden relation?

Assume an integer relation after clearing torsion. Put $T=\sum v_i\mu_i$, $u=\sum v_i^2/m_i$, $Q=\sum m_i\|Z_i-\mu_i\|^2$, $S=h\|\sum v_iZ_i\|^2$. The relation kills a power of the origin section on the product of the jets. Dividing by the companion section on jets gives a generic lift. It may carry uncontrolled denominators. B 61840–61910 constructs a postcomposition to a saturated pencil using $[D]$, clearing coefficients at bounded cost and factoring each monomial by a high power of one coordinate. This makes the twist $C_Eh$ **independent of the size of $v$**.

With $Y=\sum v_i(Z_i-\mu_i)$, weighted Cauchy–Schwarz attains its minimum at $Z_i-\mu_i=v_iY/(m_i u)$. B 61921–61925 gives
```tex
 \min_Z(Q+S)(Z,\mu)=\min_Y\bigl(\|Y\|^2/u+h\|Y+T\|^2\bigr)
     =\frac{h\|T\|^2}{1+hu}\ge\frac45 h\|T\|^2.
```
The final inequality uses $hu\le1/4$. The exact minimum follows by completing a square, attained at $Y=-huT/(1+hu)$. B 61926–61939 compares slopes, then applies the result to $kv$ to erase the fixed cost. Its bound $\|T\|^2\le10a\beta\sum R_i v_i^2$, $\beta=10^{-40}$, contradicts the sufficient hypothesis $\operatorname{Gram}(\mu)\succeq200a\,\mathrm{diag}(R_i)$ at B 61418–61423.

**T1** Relations are tested by a separate integral construction. A positive Gram matrix of arbitrary labels would say nothing about relations among points. **T2** The minimization works in any real inner product space. **T3** Subquadratic cost in the multiple and a strict gap on nonzero lattice vectors suffice. Positive definiteness on the whole real span is convenient and stronger. **T4** For $L=\mathbb Z$, $P=0$, $Uv=v$, $D(v)=v^2$, the abstract budget holds with equality yet every vector is a relation. Even with $D(v)=v^2/2$, a permitted error $k^2v^2/2$ defeats the conclusion. This proves sharpness of the abstract implication. It does not assert uniqueness of the arithmetic construction.

**What survives in Lean.** [Transfer.lean](Transfer.lean) checks `uniqueSupport`, `complete`, `obstruction` and `noTorsionRelation` on an arbitrary real inner product space and a torsion-free additive source. For every $\varepsilon>0$ the cost hypothesis asks for one positive integer $k$, positive $h,u$ and a vector $z$ with
$$(1+hu)(\|z\|^2/u+h\|z+kUv\|^2)\le h k^2(D(v)+\varepsilon).$$
The asymptotic hypothesis in the submitted key implies this by choosing a sufficiently large allowed multiple and using the explicit minimizer. Conversely, for the conclusion it suffices to use $\varepsilon=(\|Uv\|^2-D(v))/2$ on a violating vector. Neither fixed rates nor a quadratic extension of $D$ off the lattice are needed in this proof. A positive multiple of a torsion relation is a zero relation, and multiplication by its order is injective on the source. These are verified mathematical implications. They require the cost witness as input.

**Looking backward.** Imagine the points have already been returned. What evidence would identify them without their coordinates? A family of nonzero functionals supported at one label, incompatible with every other label, and a uniform bound on the cost of any claimed dependence. The unusual choice is to spend most of the argument building a common space where all three tests survive. The algebraic calculations explain why the last steps work. They do not manufacture the common space.


## 5. Interposition and exclusions

The requested command used the literal contents of [key.txt](key.txt), including the two quantified cost conditions, from the expedition root. [interpose_key.json](interpose_key.json) reports `rag_available=true`, eight retrieved records and **one of seven** pillar hits. That single match is the word *lattice* under optimization/quantization. It does not identify a transferable lower bound. The leading archive result is `astra:findings_astra_b20_math0_openai_tensor_abc_dec12` on jets and cut rank. Other hits are the fibral rigidity and null-cone notes, Foundation-0/math0, S93, S201, S241 and S87. The actual useful overlap with S241 is computation of the second variation on one input. A derivative engine alone guarantees neither a positive form nor a decoded object. No corpus score enters the theorem proofs.

**Law 5 legend.** X means `EXACT_ISOMORPHISM` only at an identified identity or bijective substep. O means `STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION`. R means `REJECTED_VOCAB_SMUGGLING`. No X below asserts equivalence between an entire target and BSD.

| Class | Target | Test and outcome |
|---|---|---|
| A | Refined BSD over $\mathbb Q$ | O. Replacing a germ $f$ by $uf$ with $u(1)\ne0$ preserves every order test and changes the leading coefficient. Such a change need not preserve the Euler product. It kills any **order-only** inference. Need an independent normalized determinant and local index calculation. |
| A | Langlands and broader RH/GRH | O. A local trace and reflection alone supply neither a uniform two-interval bound nor automorphy of the necessary factors. R 47221ff imposes a specific class of profiles. First test the normalized second moment and positivity for the proposed representation, with any invariant line removed. |
| A | Hodge, higher Tate | O. Replace the cycle map by its pairing with test cycles. A nondegenerate form on the target does not force the proposed source to span. The inclusion of a line into a Euclidean plane is a counterexample. T needs an actual low-workspace encoding of excess classes. |
| A | Navier–Stokes | O. A bounded total energy permits energy localized at frequencies tending to infinity. Unit $L^2$ Fourier modes have gradients growing like frequency. Need scale-uniform control of a critical quantity including flux and dissipation before using a telescoping contradiction. |
| A | Yang–Mills | R for a gap inferred from finite-dimensional positivity. The operators $I/n$ are positive definite with no uniform lower gap. Construction of the limiting theory is a distinct premise. |
| A | P versus NP and circuit lower bounds | O for T's restricted rank-test model, R for unrestricted circuits. Its cell-read and workspace bounds have no supplied complexity-preserving compiler. Repeated reads and large auxiliary space are explicit escape routes. |
| A | Kakeya | O. Directional incidence imposes joint restriction maps. Jets in small characteristic require Hasse derivatives, since the ordinary derivative of $x^p$ vanishes. No estimate here controls Euclidean tube overlap uniformly in scale. |
| A | Collatz | R. Averaged drift is compatible with a disjoint invariant cycle. No common positive charge on every bad orbit was supplied. |
| A, D | abc, Vojta and abc-lean | O. One can test cancellation of evaluation constraints on common coefficient spaces. A kernel vector with excessive poles fails the height budget. Section 7.1 gives an exact small instance. It gives no height or radical estimate for general triples. |
| B | Immediate corollaries | B 61964–62191 already contains weighted counts, sign components and multiquadratic extensions, Selmer consequences, Tunnell's criterion and basis computation. Do not claim priority for those. The actual opportunities are sharper hypotheses at B 52894 and B 61418, sparse rationality tests, and formalizing T's dimension reduction. |
| C | Erdős distinct subset sums | X for the fixed-moment packing calculation in 7.5. O for the global conjecture. A finite set of congruence tests can leave collisions undetected. |
| D | Foundation-0/math0, Witt and Belyi–Syzygy | X for the two-variable rank problem under `scratch/lpi178_pingpong/pp5_mistral_opus_pr211/ROUND2_B.md`, B.3. O for higher levels. The Belyi criterion in `scratch/BRIEF_neon-belyi-syzygy-pr.md` counts $s-2-R_{\rm out}$. Ramification outside the chosen support is extra data. Two-centre jet ranks alone cannot evaluate it. |
| D | continuum, DAZE and Krein rigidity | X for square completion on a positive compression. O for transporting a global spectral conclusion. `scratch/lpi163_daze_full_paper/DAZE_UNIFIED_EXEC_SUMMARY.md` records a negative star-kernel direction and a normalized inlet obstruction. Test leakage on the same vectors first. The star obstruction rules out automatic Hilbert positivity. |
| D | Davenport and Minkowski | O. Positive real cones admit fractional decompositions. Lattice minimality needs integral subrelations. Section 7.7 gives a finite cyclic test extending the two-ray argument in `scratch/lpi173_blitz/neon_duo_davenport_4/FINDINGS.md`. |
| D, E | Neural architectures and spectral geometry | X for the moment identity of 7.3 on one Gram matrix. O for replacing this with a mean across batches or a continuum spectral limit. Track block Gram spectra on the same frozen batch, project out known symmetries, then vary batch and resolution. No accuracy or generalization guarantee follows. |
| E | Coding and interpolation | X for dual support separation. On a curve with $\deg L>2g-2+2k$, sections separate two length-$k$ jets. This gives a unique support test for a nonzero syndrome confined to one such packet. With multiple unknown locations the test must cover their union. The degree-zero residual example in Layer 8 kills the equality shortcut. |

### The five nearby tests

- **U-1** Sweep $g$ around multiples of 3 and 5, block count around a missing rank, and $hu$ around $1/3$. The periods come from integer constraints. The positivity boundary comes from a real quadratic form.
- **U-2** Compare the image of restriction with its annihilator. Compare a trace or logarithmic derivative with the undifferentiated determinant. Unit factors disappear in the order limit. In the binary experiment finite vanishing and pole cost have distinct supporting inequalities.
- **U-3** Separate the one missing eigenmode, CM invariant line, even and odd residue fibres, and the three polynomial factors $G,H,X$ below.
- **U-4** Keep the one-unit miss. At $g=3$ a degree-four section passes both finite tests and fails the combined cap by one. At $g=5$ a product of two different factors meets all boundaries. This predicts the length-five recurrence.
- **U-5** Test the opposite failure as well. A deficient sample can have a full mean, a fixed coordinate can split on many primes, and a tight upper cost can coexist with no injectivity. The second pass is to add a third chart or a signed compression only after checking the common-space hypothesis. The gates below use exact integers and rational numbers.

## 6. Ranked first moves

Scores are judgments on a 1–5 scale. Impact is local mathematical leverage, solvability is for the displayed theorem, and speed is time to a checkable artifact. The product is for work allocation. It gives neither novelty nor probability of a grand-conjecture solution.

| Rank | Deliverable | Impact × solvability × speed | Evidence now |
|---:|---|---:|---|
| 1 | Exact finite and pole weight region for binary length-two Witt translation | 5 × 5 × 5 = 125 | Direct proof, integer Lean reduction, independent rank sweep |
| 2 | Replace the final isotropic relation budget by a weighted one | 5 × 4 × 5 = 100 | Derivation conditional on B's setup, Lean algebra |
| 3 | Optimal missing-mode threshold including the trace penalty | 4 × 5 × 4 = 80 | Deterministic inequality checked in Lean |
| 4 | Rationality with a sparse set of local tests | 4 × 4 × 4 = 64 | Analytic reduction and sharp boundary example |
| 5 | Residue-wise collision certificates for distinct subset sums | 3 × 5 × 4 = 60 | Proof and exhaustive finite experiment |
| 6 | Signed observation budget on a positive subspace | 3 × 4 × 4 = 48 | Sufficient criterion with equality counterexample |
| 7 | Three-ray obstruction for indecomposable nonnegative relations | 3 × 4 × 3 = 36 | Cyclic-count proof and bounded test |

## 7. Attack blueprints

The independent [exact probe](probe_key_transfer.py) produced [probe.json](probe.json). The checked algebraic steps are in [Transfer.lean](Transfer.lean) and [WittBounds.lean](WittBounds.lean). The following proofs distinguish a proved finite statement, a deduction from a manuscript interface, and a still-open transfer.

### 7.1 Binary Witt translation with an independent pole cap

**Target and result.** Over $\mathbb F_2[x,y]$, let $v_0$ and $T(P)$ be minimum and maximum monomial weights for weights $(1,2)$. Put $v_1(P)=v_0(P(1+x,y+x))$ and $D(P)=\max(i+4j)$ over nonzero terms $x^iy^j$. For integers $g,T,D\ge0$, a nonzero polynomial satisfying
$$v_0,v_1\ge g,\qquad T(P)\le T,\qquad D(P)\le D$$
exists **if and only if**
$$\boxed{4g\le3T,\qquad 2g\le D,\qquad 8g\le4T+D.}$$
Consequently the least $T$ without the pole cap is $\lceil4g/3\rceil$ and with $D=T+g$ it is $\lceil7g/5\rceil$. This covers the $p=2,m=1$ support model from the local frontier. No assertion about all negative charts in a longer Witt tower is needed.

**Typed transfer.** Let $V_{T,D}$ be the common finite span of allowed monomials. The two maps to the weight-$<g$ quotient are truncation and truncation after translation. Detect $\ker(J_0,J_1)$ by restricting again to carefully chosen graphs. This transfers the restriction, forced kernel and support-factor step of B. Characteristic two forbids importing the real Gram polarization. For length two, adding $(1,0)$ in Witt coordinates gives $(1+x,y+x)$ modulo 2 by expanding the second ghost equation over $\mathbb Z$. The multiplicative inverse of $(u,v)$ is $(u^{-1},v/u^4)$ in characteristic two by the second product coordinate. Thus the **ordinary** $u$-pole order with independent $v$ is exactly $D(P)$, since at fixed $i+4j$ distinct terms have distinct powers of $v$. Specializing $v$ or changing its valuation can change this test.

**Proof.** Set
$$G=y(y+x+x^2),\qquad H=y+x^2+x^3,\qquad X=x(x+1).$$
The tuples $(v_0,v_1,T(P),D(P))$ are respectively $(3,3,4,8)$, $(2,2,3,4)$ and $(1,1,2,2)$. Each of the four weights adds under products because the extremal initial forms multiply in a domain.

1. Restrict to $y=x^2+x^3$. At $x=0$ the second coordinate has order at least two. At $x=1+t$ it is $t+t^3$, so the translated second coordinate has order at least two as well. The restricted polynomial has degree at most $D(P)$ and two zeros of multiplicity at least $g$. If $D(P)<2g$ it vanishes identically, forcing $H\mid P$. Dividing reduces $g$ by 2 and pole degree by 4, retaining the strict violation. For $g=0,1$ the violation is impossible since division would require degree at least four. This proves $D(P)\ge2g$.
2. On $y=0$ the two ordinary orders are at least $g,\lceil g/2\rceil$. On $y=x+x^2$ the bounds exchange, since the translated ordinate becomes $t^2$. Each restriction has degree at most $T(P)$. If $2T(P)<3g$, **both** vanish identically. The two monic linear factors in $y$ are distinct primes, so $G\mid P$. Their ideals need not be comaximal. Remove $G$ and subtract $(3,4,8)$ from $(g,T(P),D(P))$. The two differences $3T(P)-4g$ and $4T(P)+D(P)-8g$ are unchanged. When stripping stops, $2T(P)\ge3g$ and the first step proves both required inequalities. For $g<3$ the stripping condition would force degree at least four, impossible.
3. Conversely, if $2T<3g$, choose $G^{3g-2T}H^{3T-4g}$. Its two orders are $g$, weight $T$ and pole degree $8g-4T$. Otherwise choose $H^{\lfloor g/2\rfloor}X^{g\bmod2}$, of weight $\lceil3g/2\rceil$ and pole degree $2g$. This exhausts the integer region. Substituting $D=T+g$ gives the second threshold. At multiples of five $(GH)^{g/5}$ attains it.

**Kill gate.** `threshold` builds actual translated columns using binomial parity and bitwise elimination, independently of the divisibility argument. It agrees for both thresholds for $1\le g\le50$ and 860 independent $(g,D)$ choices. At $g=3$, $G$ fits $T=4$ but $8>4+3$. At $g=12,24,36$ the observed pairs $(16,17),(32,34),(48,51)$ follow from the two ceilings. A single negative result at any independent cap rejects the region. This explains why extrapolating a constant ratio from multiples of twelve misses the slope.

**Lean path.** `WittBounds.lower`, `poleWall`, `region`, `realize` and `realizeFinite` check the integer implications with `Init`. The geometric inputs `Strip` and the pole lower bound remain hypotheses there. To close them, implement $P$ as `Polynomial (Polynomial (ZMod 2))`, use evaluation in the outer variable and the monic remainder theorem for each graph, and prove multiplicativity of extremal weights by substituting $(x z,y z^d)$ with independent coefficients $x,y$. Prove the two ordinary orders by divisibility at 0 and 1. Only then attempt the third coordinate. The first obstruction there is cancellation among leading pole forms of equal order.


### 7.2 A smaller, anisotropic relation bound for B

**Target.** Retain hypotheses 1–3 of B 61409–61418 and the large-$R_i$ requirements for the individual cuts. In place of (15.1) it suffices that for all $0\ne v\in\mathbb Z^a$,
$$\boxed{\|\textstyle\sum_i v_i\mu_i\|^2>4\beta\left(\sum_i |v_i|\sqrt{R_i}\right)^2},\qquad\beta=10^{-40}.$$
In particular strict Loewner domination of $4a\beta\,\mathrm{diag}(R_i)$ suffices. This is a proposed consequence of the book's preceding lemmas, independent of any claim that those lemmas have been fully verified here. It improves a sufficient extraction threshold. It does not improve the final rank equality, which is already exact.

**Transfer.** Use $L=\mathbb Z^a$, $Uv=\sum_i v_i\mu_i$, $P(v)=\sum_i v_iP_i$. The weighted $\ell^1$ square is an upper cost, generally not a quadratic form. Apply the scalar obstruction separately along each ray, or use Cauchy–Schwarz to get the single quadratic majorant $4a\beta\sum_i R_i v_i^2$. The step that permits the optimization is B 61834–61838, **independent widths with fixed points and fixed jet depths**.

**Proof of the improved bound.** B 61520–61523 gives slope at least $-R_i s$ for a nonzero prefix at threshold $s$. Keep the actual minimizer in B 61625–61642. For cap $M_i=2N_i$, $M_i/2<m_i\le M_i$ and $t_i=t_i(m_i)$ the infimum of the slope parameter, comparison against $M_i$ yields
$$t_i\le\beta M_i-0.01(M_i-m_i),\qquad
 \frac{t_i}{\beta M_i}+\frac{M_i}{m_i}\le2.$$
Indeed $M_i/m_i-1\le2(M_i-m_i)/M_i$ and $0.01\ge2\beta$. The chosen prefix costs $R_i(t_i+0.01)$. Replacing $t_i$ by $\beta m_i$ too early loses this compensation.

Fix a nonzero relation. For $v_i\ne0$ take even $M_i=L|v_i|/\sqrt{R_i}+O(1)$ by rounding up, and for zero coefficients take even $M_i=\sqrt L+O(1)$. This keeps **all** needed cuts eventually available. Put $w_i=|v_i|\sqrt{R_i}$, $W=\sum w_i$, $A=\sum R_i(t_i+0.01)$ and $u=\sum v_i^2/m_i$. Uniformly as $L\to\infty$,
$$\frac A{\beta L}+Lu
  =\sum_{v_i\ne0}w_i\left(\frac{t_i}{\beta M_i}+\frac{M_i}{m_i}\right)+o(1)
  \le2W+o(1),\quad Au\le\beta W^2+o(1).$$
Here $\beta$ is fixed before $L$ grows. Rounding terms may have large constants. Choose fixed $0<\theta<1/3$ and **after choosing widths** set $h=\lfloor\theta/u\rfloor$. Then $u\to0$, $hu\to\theta$, $h>\sum d_i$ eventually and $Q-3S$ has positive marker block by weighted Cauchy–Schwarz. The map at B 61845–61849 is available for precisely these conditions. The exact minimum gives
$$\|Uv\|^2\le(1+hu)(A/h+C_E).$$
Take the limit, then apply the same estimate separately to $kv$ and divide by $k^2$. The additive cost vanishes. Finally let $\theta\uparrow1/3$, so $(1+\theta)/\theta\downarrow4$. A torsion relation is handled by first taking its order multiple. This yields the claimed obstruction.

**Kill gate.** If the diagrams had to be chosen before the widths, or $C_E$ grew quadratically with $v$, this proof would fail. The tilt estimate passed 480 cases and the Schur identity passed 81. With equal weights and ratios $m_i/M_i=1/2,1$, the crude product of the two averages is $9/8$. The tilt supplies the missing compensation. At $3hu=1$ the rank-one subtraction has a zero direction $Z_i=v_iY/m_i$. Strict positivity fails. The coefficient four is the limiting value of this particular argument.

**Lean path.** `Transfer.retained`, `paired` and `schur` checked in Mathlib. Next prove the rounding and limit lemmas with `Filter.Tendsto` and the finite sum of weighted squares. Expose a record carrying the actual $t_i$, alignment and the uniform multiplier cost. The current `Endpoint.Geometry.fits_four` imposes a different $4S$ condition. Do not replace its constant by four without first changing that interface.

### 7.3 Sharp spectral defect with the trace retained

**Target.** Let $G$ be positive semidefinite with rank $\le d$, eigenvalues padded to $d$, and $c>0$. Set $F=(\sum\lambda_i-dc)^2+2\sum(\lambda_i-c)^2$. If at least $k$ directions are absent, $1\le k\le d$, then
$$F\ \ge\ B_k=\frac{2kc^2(d+2)}{d-k+2}.$$
The constant is sharp even pointwise. In B 52894 take $G$ already divided by sample size, $d=4r,c=1/4$. Then $\Pr[\operatorname{rank}G\le d-k]\le C/(mB_k)$. Thus $m>C/B_1$ suffices for positive probability of full rank, subject to the lemma's sampling range and with its unspecified $C$.

**Typed transfer and proof.** Map a common family of tests to its sample Gram operator, then to the ordered spectrum and the real scalar $F$. Reserve $k$ zeros. Write $s=d-k$, $x_i=\lambda_i-c$ on the other $s$ positions and $A=\sum x_i-kc$. The identity
$$(s+2)F-2kc^2(d+2)
=\sum_i(2x_i+A)^2+\sum_{i,j}(x_i-x_j)^2$$
proves the result, including $s=0$. Equality takes all retained eigenvalues equal to $c+kc/(s+2)$. The probability statement follows by integrating the lower bound on the bad event. For a neural batch the finite calculation applies to the same centered sample matrix after any fixed symmetry quotient. A stochastic moment estimate remains a separate obligation.

**Kill gate.** For $d=4,k=1,c=1/4$ the threshold is $3/20$. Eigenvalues $(3/10,3/10,3/10,0)$ attain it. An identity mean with rank-one samples defeats the mean-only alternative. The script checked 1,584 spectra including every $1\le k\le d\le32$.

**Lean path.** `Transfer.missing` proves the displayed inequality for an arbitrary finite sum. Compose with the Hermitian spectral theorem and the zero-eigenvalue multiplicity lemma, then integrate an indicator bounded by $F/B_k$. The proof needs no probabilistic independence beyond whatever was needed to obtain the expectation.

### 7.4 Rationality from incomplete local coverage

**Target.** For a fixed algebraic coordinate generating $K/\mathbb Q$ of degree $d$, let $n_q$ count degree-one places over $q$. Given a prime set $S$ and $\alpha>0$ with $n_q/d\ge\alpha$ on $S$ outside a finite set, put
$$\delta=\liminf_{s\downarrow1}\frac{\sum_{q\in S}q^{-s}}{\log(1/(s-1))}.$$
Then $\alpha d\delta\le1$. In particular $\alpha\delta>1/2$ forces $K=\mathbb Q$. This weakens only the **post-support rationality** stage of B. It does not reconstruct the earlier alignment or the common small polynomial for a sparse set.

**Typed transfer and proof.** A frozen coordinate maps each prime to the fraction of supported sectors on which the scalar kernel can be nonzero. B 61801–61812 bounds this above by $n_q/d$. Take the positive Dirichlet series over nonzero ideals. The box proof at B 61817 gives counting function $O_K(X)$, hence by partial summation $\zeta_K(s)\ll_K 1/(s-1)$ for real $1<s<2$. Unique factorization and $-\log(1-x)\ge x$ give
$$\alpha d\sum_{q\in S}q^{-s}-O(1)\le\log\zeta_K(s)\le\log(1/(s-1))+O_K(1).$$
Divide by the divergent logarithm. Neither analytic continuation of $\zeta_K$ nor a zero-free region is needed.

**Kill gate.** Take $K=\mathbb Q(i)$ and primes $q=1\bmod4$. Then $\alpha=1$ and $\delta=1/2$ while $d=2$. To see the endpoint, the log Euler products for $\zeta(s)$ and $L(s,\chi_4)$ give the sum and difference of odd-prime weights up to bounded higher powers. The alternating odd series tends to $\pi/4$, so the difference stays bounded. The script counts 37 split primes among 77 odd primes below 400, and checks fixed-point counts in cyclic actions and $S_3$. That sample does not prove density. Even full splitting on a set of density exactly one half is insufficient.

**Lean path.** First prove the scalar limit comparison in Mathlib for abstract nonnegative weights. Then instantiate with finite partial Euler products using ideal norm multiplicativity and unique factorization. Pin a single coordinate field before taking filters. A weaker finite-model guard checks whether the fixed-point threshold is compatible with the orbit-counting average.

### 7.5 A stronger rejection test for the Erdős distinct-subset-sums problem

**Target.** For positive integers $a_1,\ldots,a_n$ with all subset sums distinct, fix any modulus $m\ge1$. Group the $2^n$ sums by residue $r$. Record only counts $k_r$ and first moments $s_r$. For each occupied class set
$$b_r=(s_r-k_rr)/m-\binom{k_r}{2}=k_r q_r+e_r,\quad 0\le e_r<k_r.$$
Then
$$\sum_r\sum_{i=0}^{k_r-1}\big[r+m(q_r+i+1_{i\ge k_r-e_r})\big]^2
 \le 2^{n-2}\left[(\sum a_i)^2+\sum a_i^2\right].$$
The right side counts the exact second moment with multiplicities. This is a test of candidate sets in the problem studied by [Dubroff, Fox and Xu](https://arxiv.org/abs/2006.12988). No asymptotic improvement for the extremal maximum is claimed.

**Typed transfer.** Map a candidate to a counting measure on $\mathbb Z$, push it to each residue, and compare the same second moment against the cheapest injective support with those marginal data. This uses the common-object cost comparison. A set of moment summaries cannot recover arbitrary points. For streaming evaluation initialize $k_0=1$ and all other entries zero. In one simultaneous update for each $a$, add $k_{r-a}$ to $k_r$ and $s_{r-a}+ak_{r-a}$ to $s_r$ using old arrays. Time is $O(nm)$ arithmetic operations plus the closed-form last sum, which can use sums of integers and squares. The reference probe expands that last sum.

**Proof.** Write a distinct sorted class as $r+m(i+c_i)$ with nondecreasing integer $c_i$ of sum $b_r$. If the spread is at least two, raise the last minimum by one and lower the first maximum by one. The new list is still nondecreasing and the two actual values become strictly closer with unchanged sum. Their square sum decreases. At termination the $c_i$ are $q_r$ and $q_r+1$, the latter on the final $e_r$ positions. This proves the sharp class minimum. Equality is attained for each prescribed integral class count and sum by that list, without asserting it comes from one common subset-sum system.

**Kill gate.** On every five-element subset of $\{1,\dots,18\}$, the $m=1$ test rejected 1,107 sets. Moduli 2 through 9 rejected 6,768 additional sets. Explicit enumeration verified zero false rejections, 429 distinct-sum sets and 264 undetected collisions. For $(1,2,3,5,18)$ the global minimum 9,456 is below the actual 9,632. The parity minimum 9,856 certifies a collision. Never add the deficits from different moduli, since they reuse the same budget.

**Lean path.** Use ordered integer lists or `Fin k → ℤ` and prove the two-site exchange by `ring` and `omega`. Use well-founded induction on the natural square sum, then partition `Finset.powerset` by residue and double-count the first two moments. The next falsifiable test is whether combining two moduli via their common refinement prunes partial candidate families before enumeration.

### 7.6 Signed observations, operator rigidity and spectral stability

Let $B_+,B_-$ map the same finite real input space to Hilbert spaces. On a specified subspace $V$, suppose $\|B_+v\|^2\ge a\|v\|^2$, $\|B_-v\|^2\le b\|v\|^2$. If $a>b+d$, the signed quadratic form exceeds $d\|v\|^2$ on every nonzero $v\in V$. Transfer only the final strict-gap test. A relation map must still be shown to have cost at most that value. This is usable for finite signed sensor arrays and projected PDE modes. For a mesh limit the constants and the observation subspace must persist. For $B_+=2I$, $B_-=(3/5,4/5)$, $d=3$, equality occurs on $(3,4)$. [Transfer.lean](Transfer.lean) checks the scalar step. The probe checks 5,440 strict cases. Next use quadratic form order on the constrained subspace. A known negative star direction is a reason to measure $b$, never to declare a positive Hilbert embedding.

### 7.7 A three-ray lattice obstruction for Davenport-type problems

Take a simplicial cone with independent integral primitive rays $u_1,u_2,u_3$. Let $x=\sum (a_i/d)u_i$ be a nonzero indecomposable lattice point in the half-open fundamental parallelepiped, $d>1$ minimal. Then
$$\sum_i a_i\le2d+2-\sum_i\gcd(a_i,d)\le2d-1.$$
Indeed, in $\mathbb Z/d$, the set of $k$ with least residue $ka_i\bmod d\le a_i$ has size $a_i+\gcd(a_i,d)$, including the case $a_i=0$. Their intersection contains only 0 and 1. Another $k$ would give the lattice point $kx-\sum\lfloor ka_i/d\rfloor u_i$ strictly between 0 and $x$ in cone order, by minimality of $d$. Count complements. The fractions $(d-1,d-1,1)/d$ are sharp for the cyclic model, realized by rays $e_1,e_2,(1,1,d)$ and $x=(1,1,1)$. The third coordinate prevents two nonzero summands, since a summand at height zero cannot subtract a unit from either first coordinate while staying in the cone.

Map a nonnegative relation lattice to a simplicial subcone of its kernel and multiply a hypothetical indecomposable element, retaining fractional parts. This is the same integer-multiple obstruction in a different order structure. The probe tested 33,641 minimal cyclic candidates through denominator 24 with 469 attaining $2d-1$. The existing two-ray result has a stronger sum-of-coefficients ceiling of one. In three rays it fails already at $d=2$. To infer a box Davenport constant one would still need bounds for the **lengths of the three rays jointly** and the correct kernel lattice. Formalize first with `Fin d`, a fibre-cardinality lemma and the union bound, then extend to a lattice via integer ray coordinates.


## 8. Reproducing the evidence

The checks use a clean repository with the merge and both parents, Poppler's `pdftotext`, Python 3, Lean 4.34.1 and built packages at the Mathlib revision in Section 1.2. The temporary source clones are excluded from the deliverables. Set `SOURCE` to an **absolute** path to the clean merge checkout. Running the following in the output directory regenerates source indexes and tests. The default package path below is the prebuilt cache used here.

```bash
set -eu
ROOT=[REDACTED_SECRET:unix_home_path]/Projects/expedition
o="$ROOT/scratch/portals/openai_math_pr10/astra_hard_peel"
PACKAGES="$ROOT/scratch/portal_lsernau_abc_lean/fc_wt_fermat_catalan/.lake/packages"
test "$(git -C "$SOURCE" rev-parse HEAD)" = 25d68c071b4859f800ddbe07a3d51f37830104d2
cd "$o"
python3 -I -B scan.py "$SOURCE"
python3 -I -B bindings.py "$SOURCE"
python3 -I -B spec_index.py "$SOURCE"
python3 -I -B adapter.py "$SOURCE"
SLICE_ONLY=1 SOURCE="$SOURCE" bash verify_slice.sh "$PACKAGES" > adapter.log
bash check_transfer.sh "$PACKAGES" > transfer.log
lean +v4.34.1 -DautoImplicit=false WittBounds.lean > witt.log
python3 -I -B probe_key_transfer.py > probe.json
python3 -I -B verify_evidence.py "$SOURCE"
```

Omit `SLICE_ONLY=1` to elaborate all five challenge modules after the proof checks. That run still does not perform Comparator verification. [The nine Mathlib checks](transfer.log) and [five Init checks](witt.log) concern the transfer lemmas. The [probe hashes](probe_hashes.txt) agree in isolated mode, with optimization enabled and with warnings promoted to errors. The probe uses explicit failures, so optimization cannot disable its checks.

The corpus run used the expedition root and the exact string in `key.txt`, with the trailing newline removed by the shell. The result depends on corpus state. The saved JSON is the observation used for the ranking discussion.

```bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition
PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py \
  --title "openai/math PR #10 1k Master Key" \
  --text "$(cat "$o/key.txt")" --json \
  > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/openai_math_pr10/astra_hard_peel/interpose_key.json
```

**Decision.** Pursue Section 7.1 for a self-contained theorem and Section 7.2 for the closest test of the source construction. The first separates two previously confounded degree budgets. The second has a specific failure test at the point where the widths must be chosen independently. The spectral and local-density results give cheap tests of whether a proposed successor construction has enough information. None of these rankings establishes bibliographic priority.
