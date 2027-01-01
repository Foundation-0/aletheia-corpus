# LPI-486 — Phase-1 peel of `emad-ii/physics` and `emad-ii/tfp`

Kernel census, exact identities, and typed maps onto live tracks. No pull-request text. The oracle is `oracle_emad_physics_grok.py`. It finished in 0.43 s with zero failures under `[REDACTED_SECRET:unix_home_path]/Projects/astra-m2-honex/.venv/bin/python3`. This pass did not rebuild the Lean project. Declaration counts are syntactic. Identities below are the equations named in the Lean, rechecked in `int` and `Fraction`, with `numpy` only for a tensor rank and for the named transcendentals.

## 1. What the 227 files actually contain

`repo/` has 227 `.lean` files. A scan of every line found:

| Kind | Count |
| --- | ---: |
| `theorem` | 2623 |
| `def` / `noncomputable def` / `abbrev` | 2677 |
| `structure` / `class` | 104 |
| declaration `axiom` | 0 |
| declaration `opaque` | 0 |
| `sorry`, including tactic uses outside comments | 0 |

`tfp/` has 200 `.lean` files under `proof/`, also with zero `axiom`, zero `opaque`, and zero `sorry`. `tfp/docs/CASCADE.md` says the witness of consistent inference does not select an experiment, a reference, or a physical spectrum.

`Replay.lean` and `Checks.lean` allow exactly three kernel axioms on the headline closure: `propext`, `Classical.choice`, `Quot.sound`. A local axiom or a local opaque declaration is a hard error. The replay also rejects a proof of `False` and a proof that cites a missing constant. So “kernel-verified” here means: no local axioms, no sorry, and the dependency cone of the checked theorems uses only those three standard axioms. It does not mean the mathematical content is free of classical choice, and it does not mean a physical hypothesis has been discharged.

`Physics.fromTrue` (`Derivations.lean`) is one line:

```lean
theorem fromTrue : ∃! y, Entailment.run Corollaries.implication y ∧ Derived y.2 :=
  (equationsFromInference _).mp ⟨(True, True), fun k => k trivial, id⟩
```

The hypothesis is the inference system whose contexts and sentences are propositions, whose consistency predicate is `¬(p → False)`, and whose entailment is `p → q`. The witness is the pair `(True, True)`, the proof that `True` is consistent, and the identity function. `CASCADE.md` records that `premise` and `same` for this system print with no axioms. The unique table is then the determined table of `Physics.determination`. Any other conclusion from the same context `True` is also a consistent inference, including `Physics.Result` itself. The inferred sentence is not an input to the differential equations.

`equationsFromInference` is the biconditional the rest of the repo hangs on:

`S.MU ↔ ∃! y, Entailment.run S y ∧ Derived y.2`.

`MU` means: some context is consistent and entails some sentence. The two predicates are arbitrary. Nothing in the type relates them. Existence of one such pair is enough. The determined law does not read which pair it was.

## 2. The six steps, in the order the dependency table gives them

`Determination.lean` states six steps plus the assembly equations. `CASCADE.md` and `Physics/Cascade/Equations.lean` name the determined values.

1. **Patterns.** One consistent inference produces every finite yes/no list (`Physics/Inference/Context.lean`). The converse is one sound “yes”. On the tables that already satisfy steps 2–6, the patterns of length at most 2 may each be present or absent. That is `2^7 = 128` first entries per scale, free to vary with the scale, and every one of them carries the same law (`Derivations/Entries.lean`). Step 1 is the only step that reads `S`.

2. **Pairing and reflection.** Width at least 3, uniform weights forced by reversal, even loss `t ↦ t²`, shift `1/n`, one reflection. Unequal permutation-invariant weights can change the off-diagonal of the pairing and still leave the reflection fixed. Entries 4–6 use the reflection.

3. **Dimension.** `Physics/Dimension/Uniqueness.lean`, theorem `dimension`: under a `Coverage` record (a response class in every dimension, with carrier naturality, calibration, a nonzero torsion probe in dimension 2, a curvature witness in dimension 3, and the higher de Sitter comparison), `Pass (C d) ↔ d + 3 = 5`. The passing slot is `d = 2`, which the file treats as four spacetime dimensions. The carried pair then lives on five labels. Below four, a common solution is constant-curvature, or the response class is empty, or two responses disagree. Above four, the linear response and the quadratic response disagree on the torsion-free field of curvature `c = h² + 1` at every real `h`, including `h = 0` (`Derivations/FourDimensions.lean`). With only the linear response, those higher dimensions would also have a unique vacuum set at `h ≠ 0`. `Checks.lean` records that fact. The uniqueness is a property of the pair of responses, not of the integer 4 alone.

4. **Geometry.** In four dimensions every response that matches the stated equations has the same vacuum set: regular frames, Levi-Civita connection, `Ric = 3 h² g`, scalar curvature `12 h²`.

5. **Correlations.** On the unit four-sphere, inverses that are positive polynomials in the Laplacian and are nontrivially reflection-positive form the family `b⁻¹(−Δ + s)⁻¹` with `b, s > 0`. The fermion vacuum later selects weights `w_n = 1/(2(n+1))`. The member of amplitude 1 and shift 2 takes the value `1/(n(n+3)+2)` at eigenvalue `n(n+3)`.

6. **Scale and planes.** One curvature sample, one displacement commutator, and the boost commutators fix the coefficient `−h²` and one ordered frame of planes. The time-time Ricci component is matched to `−3 k²` for a real `k`, so the cosmological constant on this branch is `Λ = 3 h² ≥ 0`. A negative `Λ` fails step 6 because `k` is real. At `h = 0` the table contains flat Minkowski space. For `H > 0` the de Sitter temperature in free fall is `T = H/(2π)`, and the two ratios `Λ/T² = 12 π²` and `Scal/T² = 48 π²` are independent of `H`.

Assembly then reads a Weyl generator from the ordered planes and attaches evolution, a fermion vacuum, and thermal states (`Physics/Cascade/Equations.lean`). The eight modes, the split into the five and the three, the 55 current coordinates, the nine-dimensional complement `K(D)`, the `U(2)` light-cone locus `det(U−V) = 0`, the return time `period = 4π/3` (`Physics/Cascade/Clocks.lean`), and the cube root `ω = (−1 + i√3)/2` (`Occupation.lean`, `ω³ = 1`, `ω ≠ 1`) all sit downstream of that generator.

`Limits.lean` is conditional. Newtonian motion is a slow-speed limit of the geodesic equation. Poisson takes the cosmological term `3 h²` from the law. The spherical ansatz defines

`f(H, M, r) = 1 − 2M/r − H² r²`,

and recovers `M` from the angular excess. Schrödinger and the Lorentz force have their own hypotheses in the same file. `Physics.Conditional` (`Derivations.lean`) is a separate bundle of five equivalences that hold for every solution: Taylor–Green viscosity, a coupled Maxwell–Weyl cylinder, the chiral dispersion relation, a quartic doublet potential, and the static cylinder at `H² = 1/2`, `κ = 1`.

## 3. Oracle: what is an exact identity

### Beat spectrum and beat mass

`Physics/Scalar/Spectrum.lean` sets `lambda d n = n * (n + d - 2)`. On five labels, `d = 5`, so the scalar eigenvalue is `λ_n = n(n+3)`. Mode gaps are `Δ = n + 3/2`. `BeatSpectrum.matchesShell` asks for frequency differences `2n+3` and `3`. The exponent arithmetic is an identity of rationals, checked for every `n` from 0 through 40:

`( (2n+3)² − 3² ) / 4 = n(n+3)`.

So the limit of the contrast ratio is exactly `exp(−λ_n t)`, the heat eigenvalue, with the reference gap `3 = 2·(3/2)` cancelling the constant term in the square. This is a discrete quantization condition: the shell index `n ∈ ℕ` labels the spectrum `n(n+3)`, and the detectors are modes whose gaps differ by an odd integer of that form. It is not a mass ratio of two particles. The mass statement is the next integral.

`Zonal.weight n = 1/(2(n+1))`. `BeatMass.integral` says the time integral of the limiting profile equals `4 w_n w_{n+1}`. Both sides equal `1/((n+1)(n+2))`, because `λ_n + 2 = (n+1)(n+2)`. The visible gap used as the reference is `(5/2) − (3/2) = 1` (`BeatMass.visible_eq`). `Chiral.fromRun` in `MassivePair.lean`, still inside the `Physics.Chiral` namespace, then proves

`Orbit m (√3) ↔ m² = 2`,

because `dispersion` is `ω = √(1+m²)` and `√3` is the positive square root. Both signs `±√2` share that frequency. A rational witness of the underlying hyperbolic identity, not on the mass shell, is `a = 5/3`, `b = 4/3`: then `a² − b² = 1`, `m = 2ab = 40/9`, `ω = a²+b² = 41/9`, and `ω² = 1 + m²`.

`BeatSpectrum.spectrum` also records that the Taylor–Green vortex of decay rate `λ_n` solves Navier–Stokes at viscosity `ν` if and only if `ν = λ_n / 2`. `Conditional.vortex` states the same equivalence for every positive rate. The profile works at every viscosity, with the rate retuned. The law matches a decay to a viscosity. It does not select one viscosity.

### Clock projection

`ClockProjection.lean` studies the quadratures of `angle(H, τ) = arctan(sinh(H τ))`. On that curve `X = cos(angle) = sech(Hτ)` and `Y = sin(angle) = tanh(Hτ)`, so `X² + Y² = 1`. The cubic

`Residual = second − L z + B z³`, `z = c + a X + b Y`,

vanishes for every `t`, when `H ≠ 0`, `B > 0`, and `(a, b) ≠ (0, 0)`, if and only if `c = 0`, `b = 0`, `H² = L`, and `B a² = 2 L`. The forward direction is a polynomial identity on the circle. The oracle reduces it modulo `y² − (1 − x²)` and checks the cosine branch for `a = 3/2`, `H² = 1`, `B = 8/9`. The proof only needs seven points. Those points are the Pythagorean nodes `(1,0)`, `(3/5, ±4/5)`, `(4/5, ±3/5)`, `(5/13, ±12/13)`. The four monomials `x, x², x³, x² y` have rank 4 on those nodes.

One of the nodes is attained at an ordinary rational time. For `H = 1` and `τ = log 2`,

`cosh(log 2) = 5/4`, `sinh(log 2) = 3/4`,

so `(X, Y) = (4/5, 3/5)`. The certificate is rational-exponential. It is not a Pisot condition.

The hypothesis `B > 0` is sharp. The pure sine quadrature `a = 0`, `c = 0`, `b = 1`, `L = B = −2`, `H² = 1` reduces to `2y(1 − x² − y²)` and vanishes on the circle. The same sine data at the Yang–Mills sign `B = +2` does not. `yangMills` specialises to `L = B = 2` and concludes `H² = 2`, `a² = 2`, `b = c = 0`. The sine branch is excluded by the sign of the cubic, not by the circle.

`realize` divides by `H`. The classification does not apply at `H = 0`.

There is no Diophantine defect inside `Residual`. Once `(X, Y)` is on the circle, the identity is algebraic. How well a discrete clock approximates `τ` never enters. For the golden unit `φ`, `sech(log φ) = 2/√5`, which is irrational and is not one of the seven nodes, while the cosine branch still vanishes. The return phase of the five modes is the cyclotomic number `ω` with `Φ₃(ω) = 0` and `|ω| = 1`. The plastic unit, the real root of `x³ − x − 1` near `1.324717957245`, satisfies `Φ₃(β) > 2`. Same integer 3, different polynomials.

### Curvature, Maxwell, thermal

An algebraic Riemann tensor in four indices, skew in each pair, symmetric under pair swap, and obeying the first Bianchi identity, has dimension `256 − 236 = 20`. That matches the measurement count in `docs/Curvature.md`: 10 Ricci values and 10 tidal values.

For `R_{abcd} = K (η_{ac} η_{bd} − η_{ad} η_{bc})` and `η = diag(−1, 1, 1, 1)`, the contraction is `Ric = 3 K η`, `Scal = 12 K`, and the Einstein tensor equals `−3 K η`. Vacuum `G + Λ η = 0` forces `Λ = 3 K`. With `K = H²` this is step 6. The ratios `12 π²` and `48 π²` follow from `T = H/(2π)` by cancelling `H²`. The sign is tied to this index convention. Flipping the sign in the curvature ansatz flips `Λ`.

`docs/Curvature.md` recovers the odd part of a boosted tidal measurement by dividing by `sinh s · cosh s = ½ sinh 2s`. At rapidity `s = 10⁻⁸` that denominator equals `s` to the printed precision, so the Lipschitz constant of the odd block is `1/|s|`. Small boosts magnify error. The algebraic inverse exists for every `s ≠ 0` and becomes unbounded as `s → 0`.

`CurvatureDynamics` then splits the time derivative of curvature into pieces fixed by spatial derivatives and a `3×3` Hermitian rate `Δ`. In vacuum `Ric = 3 H² g` implies `Δ = 0` and the spatial trace `P = 0`, so the spatial jet determines all twenty components of the covariant time derivative wherever the derivatives exist. `CurvatureJet.jet` is that first covariant derivative, a section of the same algebraic bundle, corrected by the connection term `adjust`.

On the spin side, `Physics/Cascade/Maxwell.lean` packages a structure `Facts`: a complex equation `div d = ρ` and `I · ∂t = curl − I · j`, and the real split `div E = ρ`, `div B = 0`, `∂t E = curl B − j`, `∂t B = −curl E`. Charge conservation on the five modes is the trace identity proved from `∑_i clifford_i · dT_i = constRows − T` by `ring`. The `3/8` trace ratio is the integer sentence in `Gauge.RelativeTrace`: with `a = 72` and `b = 48`,

`(a/36) / (b/9) = 3/8`,

together with the listed quadratic sums, closed by `decide +kernel` on a fixed charge table. It is an identity of that table.

`docs/ThermalReconstruction.md` derives `p = (1 + exp(Δ/T))⁻¹` from `T² p' = Δ p (1−p)` and the hot limit `1/2`. The odds form `p/(1−p) = exp(−Δ/T)` holds at the sample points `Δ/T ∈ {0, 1, 5/2, 7/3}`. Three-gap closure is an offset lemma. If `Δ_n = n + α` and `n_d = n_a + n_b + n_c + m`, then `Δ_d = Δ_a + Δ_b + Δ_c` for all indices if and only if `m = 2α`. The repo uses `α = 3/2` and `m = 3`, which closes. The Dirac-looking offset `α = 1/2` does not close under `m = 3`. It closes under `m = 1`. The shift `+3` is forced by the gap `n + 3/2` already present in the five-label spectrum. It is not a free parameter in the moment argument.

The same document’s counterexample is exact. The patterns `{2,5,7,8}` and `{3,4,6,9}` each have four particles and index sum 22, hence energy `22 + 4·(3/2) = 28`. The mixture weight `w = β²/(1+β²)²` has maximum `1/4` at `β² = 1`. The mixed state matches every finite Gibbs table, is stationary, and differs on the intertwiner `V`.

### Kottler horizons, which the file defines and does not classify

Set `ρ = |H| r` and `μ = |H| M`. Positive roots of `f` are positive roots of `ρ³ − ρ + 2μ = 0`. The local minimum on `ρ > 0` sits at `ρ = 1/√3`, and the value there vanishes at

`μ_* = 1/(3√3)`.

The oracle checks four regimes. `μ = 0` has the positive root `ρ = 1`. `0 < μ < μ_*` changes sign twice, two positive horizons. `μ = μ_*` is a double root. `μ > μ_*` stays positive on a grid through `ρ = 3`, so the curvature singularity at the origin is not behind a horizon. `H = 0` is the separate root `r = 2M`. This trichotomy is elementary and absent from `Limits.Spherical`.

## 4. Steelman, then the sieve

The strongest theorem in the repository is the dimension classification together with the uniqueness architecture around it.

`dimension` says that a coverage by Lorentz-covariant responses, natural in the frame and calibrated so that one channel sees torsion while another sees curvature beyond the constant-curvature line, passes in exactly one degree: four dimensions, five labels. The higher-dimensional failure is an explicit pair of evaluations on one field, `u = 1` against `u − u²`, at every scale including zero. The lower-dimensional failure is equally explicit. Once that degree is fixed, reflection positivity cuts the scalar family down to two positive parameters, one curvature sample fixes `−h²` and the planes, and `equationsFromInference` says a solution of the whole package exists precisely when `MU` holds, in which case the solution is unique and satisfies `Derived`. For steps 2–6 alone the law is already unique, whether or not `S` has a consistent inference. The 128 short patterns change the table and do not change the law. `Palomar.oneLaw_iff` transports this statement onto the standalone formulation in `Solution.lean`. Several bridges in `Bridge/Equations.lean` are `Iff.rfl`: the two presentations are the same function on the same carriers.

That is a real formal theorem about a specific mathematical package. Classical choice sits in the cone. The three allowed axioms are named. The alternatives (drop a step, change the response class, allow a negative cosmological scale, drop the star automorphisms in the thermal theorem) are proved to give a different set of solutions, not waved aside.

`ClockProjection.classify`, the Maxwell `Facts` equivalence, the Bianchi reconstruction of the twenty-component jet, `Chiral.amplitudes`, and the Kottler ODE under a static spherical ansatz are the same kind of result: unconditional algebra or calculus, with hypotheses written on the left of the equivalence.

The physical dictionary is a second layer, and the repository says so. `CASCADE.md` points at `Musings.md` for the proposal that the law describes what is measured. The names Maxwell, Weyl, Heisenberg, Fermi–Dirac, Bose–Einstein, Newton, Poisson, Schrödinger, Standard Model, and weak mixing are attached after the algebra. Concretely:

- `MU(True)` is the consistency of implication, the same switch `tfp` isolates when it says a witness does not choose a spectrum. The differential equations live in the six corollaries. They are imported by `fromTrue`. They are not derived from the identity function.
- `Λ ≥ 0` is the image of a real square. Step 6 has no slot for a negative scale.
- `ν = λ/2` pairs one vortex with one viscosity and then allows every viscosity.
- `m² = 2` is the preimage of the chosen frequency `√3` under `ω² = 1 + m²`, which itself is the image of the scalar shift 2.
- `3/8` is `(72/36)/(48/9)` on the charge list inside `S(U(3)×U(2))` built from energies `5/2` and `3/2`. It is the trace ratio of that embedding.
- Gibbs tables plus stationarity do not imply KMS. `StationaryCoherence` is the witness, with a strictly positive gap `w · ω(V†V)` on the intertwiner. The thermal theorem needs the complex-linear star automorphisms that mix particle number.

Calling the package “the law of physics” is an interpretation of a uniquely determined mathematical structure. The uniqueness theorem is the part that is proved.

## 5. Typed maps onto live tracks

Each map is a pair of operators with their types. Shared integers that are not the same polynomial are recorded as non-identifications.

### Pisot / Dirichlet (`math0` PR 622, `PisotDirichletTransferEngine.lean`) and the clocks

The live engine proves three families over a commutative ring: a plastic no-triple bound `f_c(n) ≤ 2` for `β³ = β + 1`, with signed defect `E_29 = 0` and unsigned defect `U_29 = 58`; a multinacci multiplicity dichotomy; and a Dirichlet unit window whose `2×2` block is an opposite-sign log-determinant of full rank.

`ClockProjection.Residual` has type

`(H, L, B, c, a, b, x, y) ↦ ℝ`,

restricted to `x² + y² = 1`, `x > 0`. The content theorem is a coefficient evaluation `ℝ⁶ → {cosine branch} ⊔ {rejected}`, decided by seven rational points and the sign of `B`.

`Clock.period` has type `ℝ`, value `4π/3`, and the grading lands in the cyclotomic ring `ℤ[ω]/(ω² + ω + 1)`.

The plastic relation `β³ − β − 1 = 0` and `Φ₃` are different polynomials. The oracle’s root `β ≈ 1.324717957245` is not on the unit circle. `ω` is on the unit circle, so it is not a Pisot number. The golden log gives an irrational point of the same circle identity. A Dirichlet window of rank `r₁ + r₂ − 1 ≥ 2` does not act on the single rapidity `Hτ`.

The typed analogy that does survive is cancellation of a signed count. Steps 2–6 kill the effect of the `128` short patterns on the law, just as the signed plastic defect can vanish while the unsigned defect stays positive. That is a shape of theorem, not a common constant.

### Hurwitz–Kreiss, 2-adic versus continuous ULP, viscous shell (`continuum` 116) and the curvature jet

`CurvatureDynamics` takes spatial derivatives of an algebraic curvature, type of a `3×3` Hermitian matrix `Δ`, and returns six real tidal rates plus a scalar-curvature rate. In vacuum `Δ` is the zero section. The reconstruction map on the odd tidal block is division by `sinh s · cosh s`, type `ℝ\{0} → ℝ`, Lipschitz constant `1/|sinh s cosh s|`. That constant is the continuous ULP horizon of this inverse: below a rapidity of one unit in the last place, the odd Weyl data is lost in the noise. A `2×2` Kreiss matrix bound does not govern this scalar denominator. The nearest matrix object is `Δ` itself, and vacuum sets it to zero rather than bounding a pseudospectrum.

`AdvectedFlow` and `BeatSpectrum` send a shell eigenvalue `λ_n : ℕ → ℝ` to a viscosity `ν = λ_n/2` for one vector field, the Taylor–Green field of unit wave numbers. `Backreaction` fixes a hidden Hermitian matrix and a scalar curvature from a sourced equation at a point. `Limits.Spherical.f` is the static metric coefficient above. None of these is a shell-flux stability criterion for a discrete scheme. The contribution from the continuum track, if it is brought across, is a Lipschitz bound on an inverse that already appears in `TidalObservers`, plus the horizon trichotomy for `f`.

### AlphaTensor mod-4 Witt obstruction, Strassen square (`math0` 629), multipartite rigidity `S²` / `S³` (`math0` 625), and dimension

`dimension` is a predicate on a family of response types, `ℕ → Prop`, true only at one index. It does not mention a bilinear complexity tensor. The gauge block `S(U(3)×U(2))` and the fifteen matrix units from the three to the five are representation data of that embedding (`Gauge.Facts`). A mod-4 Witt class of the `3×3` matrix-multiplication tensor is a different bilinear map. Equating them would be a change of type.

The sphere that the spinor Maxwell chart uses is the unit sphere in `ℂ²`, hence `S³`, through `unitPoint` and `Affine.chart`. The light-cone condition is `det(U − V) = 0` for `U, V ∈ U(2)`, which is the Hopf picture of null directions inside that chart. `S²` appears as the space of spatial directions `n` in the tidal vector `v = (cosh s, sinh s · n)`. `S⁷` and a multiplication by octonions do not appear. The eight slots are an occupation set graded by energies `5/2` and `3/2`, closed into an `E₈` root count of 240 in the cascade text. A Radon–Hurwitz theorem would be a new lemma. The eight slots do not become `𝕆` by having cardinality 8.

### Jet filtrations and absolute shtukas (`definition` 75) and `CurvatureJet`

`jet E Γ x e` has type `Curvature`, the covariant derivative of `curvature E Γ` along frame vector `e`, minus the four connection corrections. `adjust` is the algebraic action of an endomorphism on that tensor. Bianchi is the linear relation `N_{e;abij} + N_{i;abje} + N_{j;abei} = 0` on this 1-jet. The filtration degree is ordinary order of differentiation in characteristic zero.

An absolute shtuka is a Frobenius-linear object over a divided-power envelope in positive characteristic. `CurvatureJet` has no Frobenius, no divided powers, and no base of positive characteristic. The typed statement is that the vacuum 1-jet is a linear quotient of the spatial 1-jet by the Bianchi relation, over `ℝ`. A crystalline lift is a different category.

### Naked singularities, `E₅`, spinorflow, and the spinor files

`Limits.Spherical.f` is where a naked-singularity statement can be attached without a new axiom. The bound `μ ≤ 1/(3√3)` is the condition that this already-proved metric coefficient has a positive root. `Chiral.Orbit` is the predicate “there exist real amplitudes solving the doubled Weyl system at every event”, and `dispersion` identifies it with `ω = √(1+m²)`. The half-angle formulae in `available` are `a = √((ω+1)/2)` and `b = m/(2a)`. That is a boost rapidity in a `2`-component spinor, the same algebra as `a² − b² = 1`, `2ab = m`. `Dirac.lean` and `DoubletFlow.lean` sit on that spinor and on the hypercharge grading. They do not state the Birch–Swinnerton-Dyer conjecture for a curve of rank related to `E₅`, and they do not state a Hopf flow on `S³` beyond the `U(1)` phase already in `Clock.plane`.

`spinorflow`’s `S³` chart and this repo’s `S³` chart have the same carrier, the unit sphere in `ℂ²`. A map worth writing is the identity on that carrier, plus the observation that `Clock.period` rotates by a cube root while a Hopf fibre rotates by a full circle. Those are different circle actions.

## 6. Three contributions worth offering

Ranked by what would make this repository stronger as mathematics.

**1. Horizon trichotomy for `Limits.Spherical.f`.**
The function is already defined, and `mass` already characterises `M = 0` by bounded angular curvature at the origin. The missing lemma is the positive-root classification of `ρ³ − ρ + 2μ = 0` with `μ = |H| M` and `μ_* = 1/(3√3)`: two positive roots, one double root, or none. The last case is the parameter region in which this metric has a curvature singularity not covered by a horizon. Hypotheses stay inside the static spherical ansatz the file already uses. No identification with a cosmic-censorship conjecture is required for the lemma to be true. It is the natural meeting point with a no-naked-singularity development, and the oracle has checked the four sign regimes.

**2. Record the sine branch and the rational time in `ClockProjection`.**
`classify` is the sharpest algebraic theorem downstream of the beats, and its hypothesis `0 < B` is doing real work. The lemma to add is: if `a = c = 0`, `b ≠ 0`, `H ≠ 0`, and `B b² = −2 H²`, `L = −2 H²`, then `Residual` vanishes on the circle, and this forces `B < 0`. Together with the evaluation `(X(1, log 2), Y(1, log 2)) = (4/5, 3/5)`, this shows that the seven-point certificate is a rational quadrature identity and that `yangMills` selects the cosine branch by the sign of the cubic. It also blocks a false import of the plastic Pisot relation or of a Dirichlet unit window. The cyclotomic return `ω³ = 1` and the plastic equation `β³ = β + 1` should be stated side by side as non-equal.

**3. Freeze the gap offset next to `ResonantMoments`, and quote `StationaryCoherence` in the uniqueness hypotheses.**
The moment argument needs a spectrum closed under three-gap sums. For `Δ_n = n + α` that closure with integer shift `m` holds exactly when `m = 2α`. Publishing `α = 3/2`, `m = 3` as that equivalence makes the Fermi ladder a consequence of the five-label gap `n + 3/2`, and it shows why a shift of `+3` on a half-integer Dirac ladder would fail. The same patch should name the star-automorphism hypothesis in the statement that occupation tables determine the thermal state, with the energy-28 mixture as the counterexample when the hypothesis is dropped: `w ≤ 1/4`, and the two states differ on `V`. The prose in `docs/ThermalReconstruction.md` already tells this truth. The public theorem list is where a reader loses it.

A smaller fourth item, if a later pass wants one: the odd-tidal Lipschitz constant `1/|sinh s cosh s|` as a named lemma beside `TidalObservers`. The reconstruction is already proved. The blow-up as `s → 0` is the conditioning fact a numerical consumer of the twenty measurements will hit first.

## 7. What this pass did not do

The Lean project was not typechecked here. The census cannot see an axiom hidden inside a syntax quotation that is never elaborated, and `Replay.lean` is the authority for the elaborated cone. The oracle checks equations extracted from the sources. It does not replay kernel proofs. Classical choice remains in the allowed cone of the headlines. Negative cosmological constant, octonionic multiplication, a Pisot defect for `Residual`, and a derivation of one viscosity or one measured weak angle are absent because the stated theorems do not provide them.
