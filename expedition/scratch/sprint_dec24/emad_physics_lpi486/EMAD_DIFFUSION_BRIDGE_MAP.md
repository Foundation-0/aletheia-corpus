# LPI-488 Phase-1 exact-operator map

`emad-ii/physics` (Lean 4.35.0) and `emad-ii/tfp` collided with `Moissanite-Labs/diffusion` `main` and `#10` (`feat/schur-convergence-audit`). Domain labels were stripped before any comparison. The independent oracle is `oracle_emad_diffusion_bridge.py` (standard library, `Fraction` only). It checks 17 typed candidates in well under 10 seconds: **4 SURVIVED, 3 PARTIAL, 10 FALSIFIED**.

Global disposition: **`HOLD_NO_PR`**. Nothing here is a pull request, a patch, or Lean boilerplate. Four survivors are small enough to formalize later; they are marked `ESCALATE_TO_PROVER` at the end. Three partials reopen only inside a named portal.

## T0. Bare operators, own terms

### Physics and *The First Principle*

A consistent inference is a pair `(context, sentence)` with the context consistent and the sentence valid there (`Physics/Inference/Context.lean`). `tfp` Result 1 separates that from sound denial. Result 2 says a relation is a function exactly when its graph is single-valued. That is a statement about relations. It does not supply a diffusion step.

The score in `Physics/Inference/Scores.lean` is the average, over every boolean pattern `f`, of the square of a linear residual. `Represents` asks for a symmetric biadditive form whose diagonal matches that table. The Hessian of a sum of squares of linear forms is constant, so the third derivative is zero.

`Surprise` (`Physics/Thermal/Equilibrium.lean`) is a strictly antitone `J:(0,∞)→ℝ` with `J(xy)=J(x)+J(y)`. The lemma `log_iff` returns `J(x)=-c log x` for a unique `c>0`. Regret against that `J` is `c` times

```text
KL(p||g) = Σ p_i log(p_i / g_i)
```

on a finite simplex, with `g` strictly positive. The free gap is exact:

```text
cost(β,E,p) - cost(β,E,gibbs) = KL(p || gibbs),
gibbs_i = exp(-β E_i) / Z.
```

`tfp` Result 5 (`native_kl_formula`, `unique_up_to_scale`) is the same sum on a supported finite record: one calibrated log carrier, cost unique up to one positive global scale, zero-mass atoms dropped by the mask. Result 8 characterizes the reached chart by signed cell cuts of that sum. Neither result mentions a covariance, a scan, or a noise schedule.

The occupation law is Fermi–Dirac on Weyl modes. Gap `Δ_i=|ω_i|>0`, inverse temperature `β`,

```text
p_i = 1 / (1 + exp(β Δ_i)),    Var(N_i) = p_i(1-p_i).
```

`N_i` is a projection, so `N_i²=N_i`. Thermal reconstruction adds three conditions: as `T=1/β→∞`, each mean occupation tends to `1/2`; for every singleton and every distinct pair,

```text
d/dT F_T(E_S) = Var_T(E_S) / T²,    E_S = Σ_{i∈S} Δ_i N_i;
```

and `F_T` is invariant under complex-linear star automorphisms that commute with the Weyl evolution. The singleton ODE is `T² p' = Δ p(1-p)`. The quantity

```text
e^{Δ/T} p / (e^{Δ/T} p + 1 - p)
```

is constant and the hot limit forces the constant `1/2`, hence `p=(1+e^{Δ/T})^{-1}`. Subtracting the two singletons from the pair equation forces `Cov(N_i,N_j)=0`. Higher moments then use a spectrum closed under three-gap sums, not a Gaussian conditional.

Channel contraction, when it holds, is Gibbs preservation. For `s∈(0,1]` and `g` fully supported,

```text
KL((1-s)p + s g || g) ≤ (1-s) KL(p||g).
```

`dissipates` says every probability channel lowers the free energy if and only if it fixes `gibbs`. `jarzynski_iff` needs a protocol kernel between two energy tables. A kernel with a one-way transition is outside that hypothesis.

The scalar heat family is the multiplication semigroup

```text
decay(λ,t) = exp(-t λ),    heat(t+s)=heat(t)∘heat(s)  (t,s≥0),
```

on nonnegative spectral symbols, with generator slope `-λ exp(-t λ)`. `AdvectedFlow.moving_vortex` reads a two-time carrier whose limit is the explicit field

```text
u = (V + e^{-a t} sin(x-V t) cos y,  -e^{-a t} cos(x-V t) sin y,  0),
p = e^{-2 a t}/2 · (cos(x-V t)² + cos² y).
```

`FluidProjection.viscosity` says this pair satisfies Navier–Stokes with viscosity `ν` if and only if `ν=a/2`. The advective speed extracted at `t=0` is `gap_i-gap_j`. On a ladder `gap(f_n)=n+3/2` the adjacent speed is `1`. A second, unrelated drift sits in `Limits.lean`: `2 δ ⟨v, grad⟩ / N²`, the slow-limit coefficient of a lapse geodesic. The scan blend below is a third scalar.

`BeforeProjection` compresses three hidden diagonal axes on an ambient doublet. The response and its primitive are

```text
response(z) = (|z|² - 1) z,    energy(z) = (|z|² - 1)² / 4.
```

At a unit point the derivative in direction `w` is `(2 ⟨z,w⟩) z`: pure radial, no tangential restoring term. The spin test then forces acceleration `-(3/4) z`.

`ClockProjection` reads one oriented beat through `c + a X - b Y` with `X²+Y²=1`. The cubic residual `second - L z + B z³` vanishes at every time, for `H≠0`, `B>0`, and some motion, if and only if `c=b=0`, `H²=L`, and `B a² = 2 L`. `BeforeReading.frame_speed` differentiates the adjacent-pair probability: `-q' = (m/2) sech²(m t)` with `q'= -m q(1-q)`.

`CurvatureTransport.defect` is the cyclic sum `N_e + N_i + N_j` on a curvature jet. Its `curl` is the two spatial terms of that jet. `vacuum` recovers time derivatives from spatial curls once the defect is identically zero. `Backreaction.closed` is an Einstein equation on the unit cylinder: it holds exactly when `H²=1/2` and `k M` equals the hidden matrix `slow`, whose first moment is the diagonal tensor `(3/2, 1/2, 1/2, 1/2)`.

Occupation symmetry includes the involution `1-2N_i`. It fixes every occupation projection and flips the phase of one mode. An orthogonal remix of coordinates is a different linear map.

### Diffusion, DSSC, bedrock, PR #10

The conditional Gaussian step starts from `x_t = α x_0 + σ noise`, `λ=σ²/α²`, prior covariance `Σ>0`. The conditional mean is the resolvent `(Σ+λ I)^{-1} Σ`. The posterior covariance is `(Σ^{-1}+I/λ)^{-1}`. On a variance-preserving pair `α²+σ²=1` these are the same operator written two ways (Woodbury).

The probability-flow check (verifier D5) uses the linear drift

```text
drift = -(a/2) x + (a/2) C^{-1} x
```

and the Lyapunov identity `drift C + C driftᵀ = -a C + a I`. Equilibrium is `C=I`. The score form is that drift with `score = -C^{-1}`. This is an Ornstein–Uhlenbeck generator on a Gaussian covariance. It does not act on a Bernoulli coordinate.

D7 fixes one joint on two bits: mass `1/2` on `(0,0)` and on `(1,1)`. Margins are uniform. The product law is uniform on four atoms. Then

```text
TV = 1/2,    χ² = 1,    covariance = 1/4,
```

and every live atom has likelihood ratio `2`, so `KL(joint || product) = log 2`.

PR #10 evaluates the same prior `[[2, 1/5],[1/5, 1]]` along `α,σ = (3/5,4/5)` then `(5/13,12/13)`. Sequential Woodbury downdates, either order, and a direct determinant oracle all return

```text
32761/20736.
```

Freezing the first marginal pivot overshoots by `+25/20736`. The same scan with the off-diagonal set to `0` returns `16393/10368` whether or not the pivot is frozen. On a unit-variance mode the cumulative gain `1+1/λ` rises from `169/144` to `25/9` along that schedule, while one extra unit-noise read `1+σ²` falls from `313/169` to `34/25`.

Reynolds–Orr: for `e'=J e` and `S=(J+Jᵀ)/2`, `d‖e‖²/dt = 2 eᵀ S e`. The fixture `J=[[-1,5],[0,-1]]` has eigenvalues `-1` and `λ_max(S)=3/2`. At `e=(1,1)` the energy rate is `6`. The guard `J_r=S-(λ_max(S)+γ)I` drops the skew part `[[0,5/2],[-5/2,0]]`. At `γ=1/2`, `h=1/4` the symmetric Euler eigenvalues are `7/8` and `-3/8`.

Helmholtz projection removes a declared circulation and keeps a divergence constraint. Hyperviscosity gain on a symbol `λ` is the resolvent

```text
g_ν(λ) = 1/(1+ν λ^{p-power}),
```

one shot, not a time parameter. Two passes at `ν=1/2` on a unit symbol multiply to `4/9`. The heat semigroup on the doubled symbol is `1/2`. Those numbers differ.

Honeycomb about a unit axis `v` is `H=I-β(I-vvᵀ)`. Shipped `β=3/4` has eigenvalues `1` (axis) and `1/4` (transverse). Ideal RMSNorm (`ε=0`) has Jacobian `I-xxᵀ/(xᵀx)`, eigenvalues `0` on the radius and `1` on the tangent. Finite `ε` leaks a radial eigenvalue `ε/ρ³`.

The minimum-jerk clock is the polynomial `m(u)=10u³-15u⁴+6u⁵` on `[0,1]`, with `m(0)=0`, `m(1)=1`, `m'(0)=m'(1)=0`, leading term `6u⁵`. The state path is the straight blend `(1-m)z+m y`.

Stage-2’s “surprise” ledger is an integer partition of charged edits into repair, neutral, and regress, plus the incidence bound: each binary violation touches at most `r` sites, each editable site meets at most `D` rows, and

```text
|V(x)-V(y)| ≤ D d_H(x,y),    C ≥ ⌈(V_init-V_final)_+ / D⌉
```

for a complete charged path. Here `D=2`. The bound is sharp: one shared symbol can repair two rows. The documented walk `1→3→1→0→1→0` costs five and splits `2/2/1` into repair, neutral, and regress. `V` is not monotone. The normalized margin `(p-p_second)/√((16-k)/16)` with thresholds `±0.12` is a latch input, not a KL.

Bedrock 8: the absorbing mask kernel `q_t(a|x_i)=(1-t)δ_{x_i}+t δ_M` has revocation probability `0` after unmasking. Bedrock 6: an orthogonal map preserves `‖Hx‖` and need not preserve a group-maximum scale. Bedrock 9: `H(X_{1:L})≤Σ H(X_i)`, gap equal to `KL(joint || ⊗ marginals)`, with equality exactly at independence. The H128 table is an empirical KL ratio on one model (`2.31`, `2.90`, `1.87` at three mask rates). The exact algebraic content is the quadratic form `tr(δ Hᵀ G H δᵀ)`: the Gram `G=XᵀX` moves under `H`, so the quantizer scale moves while total energy stays fixed.

Hone’s blend `B=[[3/4,1/8],[0,3/4]]` satisfies `Bᵀ P B = P-I` for the documented positive definite `P`. The first row sums to `7/8`, so `B` is not a stochastic kernel.

## Collision

| id | verdict | typed statement the oracle actually checked |
| --- | --- | --- |
| C1 | FALSIFIED | Fermi reconstruction ratio is `1/2` at every positive odds stand-in `u`. Variance `u/(1+u)²` peaks at `1/4` when `u=1` and is `9/100` at `u=9`. Scalar VP posterior at prior variance `2` and `λ=16/9` equals `16/17`, which no Bernoulli variance attains. Posterior variance increases with `λ`. |
| C2 | PARTIAL | Hypothesis: one shared nonnegative symbol `λ`, and the diffusion gain is the resolvent of the heat generator. `(1+νλ)g=1` gives `g=2/3` at `ν=1/2`, `λ=1`. The semigroup identity `g(λ)²=g(2λ)` fails: `4/9≠1/2`. One Yosida step returns `1/2`, not `λ`. |
| C3 | SURVIVED | On D7, `p/g=2` on the live atoms, so the multi-information equals `KL=log 2`, and the uniform law is the Gibbs state of a constant energy, so the free-gap identity applies. `χ²=1` and `TV=1/2` are not positive scales of that KL: proportionality on this table and on Bernoulli`(3/4)` forces `3³=2⁵`, and `27≠32`. |
| C4 | FALSIFIED | Hamming bound sharpness at `D=2` is the integer `1`. The `2/2/1` walk is not a monotone free-energy drop. Absorbing detailed balance fails: `0` against `1/4` on the two-state mask chain with uniform `g`. Hone’s quadratic drop `BᵀPB=P-I` is true and its row sum `7/8` still blocks the KL mixture theorem. |
| C5 | SURVIVED | On the audited prior, both observation orders give determinant gain `32761/20736`. The frozen pivot overshoots by `25/20736`. With off-diagonal `0`, live and stale both equal `16393/10368`. |
| C5b | FALSIFIED | The pair heat identity sets occupation covariance to `0`. The audited cross is `1/5`. The overshoot `25/20736` is the value of that mismatch. |
| C6 | FALSIFIED | Spectral abscissa `-1` coexists with energy rate `6`. Vortex energy slope at decay rate `1` is `-2`. NS locks `ν=a/2`. The guard deletes skew `(0,5/2)` and replaces it by a free `γ>0`. |
| C6b | FALSIFIED | At `sin=3/5`, `cos=4/5` the vortex divergence is `0` and the scalar vorticity is `18/25`. Bianchi `curl` is a summand of a 4-index jet. |
| C7 | SURVIVED | On the unit sphere, `(1/2) D(response)=zzᵀ` and `zzᵀ+J_RMS(ε=0)=I`. Checked at `z=(3/5,4/5)`. The spin acceleration `-(3/4)z` lies in the kernel of that Jacobian. |
| C7b | PARTIAL | Hypothesis `β=1`: Honeycomb equals `zzᵀ`. Shipped `β=3/4` has transverse eigenvalue `1/4`. |
| C8 | FALSIFIED | `m` is a nonconstant polynomial (`m(0)=0`, `m(1)=1`, endpoint derivatives `0`, leading coefficient `6`). No real polynomial partner `r` satisfies `m²+r²=1`, because the degree-10 leading term `36` cannot be cancelled by a square. The circle lock `B a²=2 H²` has no polynomial representative on an interval. |
| C9 | SURVIVED | For `R` the rotation by the `3-4-5` angle, `‖Rx‖²=‖x‖²=1`, and the coordinate `(1,0)` moves to `(3/5,4/5)`. The occupation involution `1-2N_i` fixes occupations. The probe gap `q-q²` at `q=1/2` equals `1/4`. |
| C10 | FALSIFIED | Softmax Hessian on one tangent pair is `-4/3` at `(1/2,1/3,1/6)` and `-48/25` at `(1/5,1/5,3/5)`. A quadratic score table has vanishing third derivative. Hellinger equals Fisher`/4` (`5` versus `4·5/4`) and is the softmax geometry, not the score table. |
| C10b | PARTIAL | Hypothesis: the active readout is linear velocity, whose Hessian is `0`. Masked cross-entropy uses the softmax branch. |
| C11 | FALSIFIED | `1+1/λ` increases from `169/144` to `25/9` while `1+σ²` decreases from `313/169` to `34/25`. No single monotone function of one `β` reproduces both orders. Fermi variance is separately non-monotone in the odds stand-in. |
| C12 | FALSIFIED | Einstein source at `H²=1/2` is the diagonal 4-tensor `(3/2,1/2,1/2,1/2)`. Vortex pressure at unit decay and `cos=3/5` is the scalar `9/25`. |
| C13 | FALSIFIED | Adjacent advective speed is the constant `1`. Slow-limit drift is `2δ⟨v,grad⟩/N²`. Scan blend weight is `1/2`. |

## Why-peel

### Question 1. Thermal family versus scan-cycle conditional, schedule, and score flow

**T1.** One object is a curve of states `β ↦ F_β` on a Weyl algebra, cut out by a hot endpoint, a heat-capacity ODE, and a symmetry algebra. The other is a conditional Gaussian update `(α,σ,Σ) ↦ posterior`, optionally iterated as an Ornstein–Uhlenbeck probability-flow ODE, then published by a synchronous commit. Shared vocabulary (“diffusion”, “score”, “gap”) is not a map.

**T2.** Compare them on coordinates each definition already uses. The occupation coordinate is a number in `(0,1)` with variance `p(1-p)≤1/4`. The Gaussian coordinate is a covariance matrix. The OU Lyapunov equation closes on that matrix. The Fermi ODE closes on `p`.

**T3.** Reverse the temperature arrow. Hot Fermi (`u→1`) sits at variance `1/4`. Noisy Gaussian (`λ→∞`) sits at the prior variance. The fixture prior variance `2` produces posterior variance `16/17` at `λ=16/9`. A Bernoulli cannot land there. Reversing the arrow (identify `β` with `λ`) sends the Fermi mean to `1/2`, while the small-noise posterior concentrates on the observation. The mean formulas do not match at either end. C11 is the schedule-shaped form of the same split: two rational gains extracted from one `(α,σ)` list move in opposite directions, so they are not one function of `βΔ`.

**T4.** The boundary that still holds is C2. If a mode symbol `λ≥0` is literally the same number in `decay(λ,t)=exp(-tλ)` and in `g=1/(1+νλ)`, then `g` is the resolvent of that generator, equivalently the Laplace transform `∫₀^∞ e^{-u} exp(-u ν λ) du`. It is not `exp(-tλ)` for any `t` that would also satisfy the Cauchy identity on symbols. Stacking two gains (`4/9`) is not the semigroup at doubled time or doubled viscosity (`1/2`). Outside a shared symbol, no map was found.

### Question 2. Inference, projection, reading, `tfp`, versus Stage-2 and bedrock

**T1.** `tfp` and `Physics/Thermal` determine a log cost on a finite positive record, unique up to scale. Stage-2 counts edits and violated rows of a fixed checklist. Bedrock 9 is the entropy gap of a joint against its marginal product. These three are already different types: a real functional on simplices, an integer Lyapunov on labelings, and one special case of the first.

**T2.** On D7 the special case is an equality, not an analogy. Likelihood ratio `2` on a set of mass `1` is `log 2`. Constant energy makes the uniform law Gibbs, so the free-gap lemma rewrites that number as a free-energy difference. The scale theorem then excludes `χ²` and TV, because a single positive scale cannot fit both D7 and Bernoulli`(3/4)` unless `27=32`.

**T3.** Invert the hope that “surprise” in the Stage-2 title is that cost. The incidence bound is sharp for a reason KL contraction does not see: one Hamming step repairs `D=2` rows, and a later step is allowed to make `V` worse (`2` repairs, `2` neutral, `1` regress). `Statistics.contraction` multiplies KL by `1-s` only along the segment toward a fully supported fixed point of the channel. The absorbing mask kernel has a transition of probability `0` one way and `1/2` the other; against `g=(1/2,1/2)` the detailed-balance products are `0` and `1/4`. Hone’s `P`-norm drop is real (`BᵀPB=P-I`) and still sits on a matrix whose row sum is `7/8`. Turning the KL theorem around does not produce Stage-2, and turning the Hamming bound around does not produce `native_kl_formula`.

**T4.** C10 stops at the Hessian. The inference score is quadratic, third derivative zero. Softmax curvature is the Fisher form `diag(p)-ppᵀ`, and the oracle watches it change from `-4/3` to `-48/25` when `p` changes. The partial portal is only the linear velocity readout, whose Hessian the diffusion verifier already records as `0`. Masked cross-entropy is the other branch. `BeforeProjection` meets RMSNorm in C7, which is a projector identity on the unit sphere, not a KL identity. `ClockProjection` meets the jerk clock in C8: the circle constraint `X²+Y²=1` has no nonconstant polynomial section.

### Question 3. Advected vortex, backreaction, curvature transport, versus relaminarization and exact Schur

**T1.** The vortex is one divergence-free field with an angular speed read off two carriers, a pressure scalar, and a viscosity locked to half the decay rate. Relaminarization is a menu of linear maps (symmetric shift, Hodge projector, Honeycomb, modal gain) applied inside a scan before a joint metric projection. Schur convergence is Gaussian elimination of a Gram matrix. Backreaction is an Einstein equation for one hidden `8×8` matrix. Curvature transport is a Bianchi identity for a jet.

**T2.** Energy monotonicity separates C6 inside the menu. The non-normal shear increases `‖e‖²` at rate `6` while every eigenvalue has negative real part. The vortex amplitude squared decays at slope `-2a` when the viscosity is `a/2`. The guard restores monotonicity by deleting the skew block that carries `gap_i-gap_j`. What remains is a different vector field, parameterized by `γ>0`, not by `a/2`.

**T3.** The divergence-free property does not identify the two curls. At a Pythagorean point the vortex has divergence `0` and vorticity `18/25`. `CurvatureTransport.curl` is what is left of a cyclic 4-index defect after the time slot is removed. Setting that defect to zero constrains the jet. It does not set the vortex vorticity to zero. The pressure names split the same way: a diagonal 4-tensor fixed by `H²=1/2`, versus a scalar built from two cosines (`9/25` in the unit-decay sample). C13 records three “drifts” whose values on their own standard fixtures are `1`, `2δ⟨v,grad⟩/N²`, and `1/2`.

**T4.** C5 is the piece that transfers, and only as an update rule. On this `2×2` Gram, exact cross `0` is the hypothesis under which a frozen marginal pivot equals sequential elimination (`16393/10368` both ways). Cross `1/5` produces the exact error `25/20736`. The occupation theorem supplies cross `0` for `N_i,N_j` in the Gibbs family. It does not supply cross `0` for the Gaussian prior used in the audit. Using the thermal theorem to skip a downdate on a hidden-state Gram is the move C5b falsifies.

## Direction A. What diffusion can contribute back to `emad-ii/physics`

These are statements already proved or checked on the diffusion side, written so a physics development can use them as hypotheses or as countermodels. They are not claims that the physics repository is missing a theorem it already has.

1. **Eigenvalue stability is not energy decrease.** The matrix `J=[[-1,5],[0,-1]]` is a witness next to `FluidProjection.viscosity`. That theorem locks `ν=a/2` for one ansatz whose energy slope is `-2a`. A nearby linearization can have stable eigenvalues and energy rate `+6`. A spectral-gap hypothesis has to name the quadratic form (`eᵀ S e`, the `P` of a discrete Lyapunov, or KL). `Bᵀ P B = P-I` is a complete discrete certificate for one non-stochastic `B`; it should not be derived from `Statistics.contraction`.

2. **Marginal Gibbs tables do not determine the joint.** D7 has both margins equal to the Bernoulli`(1/2)` Gibbs state and joint KL `log 2` away from the product, with TV `1/2` and `χ²=1`. The pair heat identity is what kills the covariance. A reconstruction that stops at one-mode means is the D7 situation. The integer obstruction `27≠32` keeps `χ²` and TV out of the one-scale family characterized by `unique_up_to_scale`.

3. **A reused marginal pivot double-counts correlation.** On the audited two-step Gaussian, the determinant error is exactly `25/20736`. Any composition of carriers that freezes the first marginal precision and then observes a correlated second channel commits that class of error. `AdvectedFlow.drift` is a product of two complex carriers of `lower i` and `lower j`; replacing the joint by two separately normalized margins is the same shortcut whenever those carriers are correlated.

4. **Crooks and Jarzynski need a reverse edge with positive weight.** The absorbing two-state kernel gives detailed-balance products `0` and `1/4` against the uniform state. That is a minimal countermodel for applying `jarzynski_iff` to a kernel that only unmasks. The hypothesis “protocol kernel between two energy tables” already excludes it; the numbers make the exclusion auditable without analysis.

5. **A polynomial clock is not a quadrature of the beat.** `m(u)=6u⁵+⋯` cannot lie on `X²+Y²=1` together with any real polynomial partner. `ClockProjection.classify` stays on the circle, with the coefficient lock `B a²=2 H²`. A minimum-jerk reparameterization of a latent segment does not give a new solution of the residual.

6. **Axis tests can miss an indefinite pencil.** For `M(t)=t I + [[-1,1/2],[1/2,-1]]`, the coordinate witness `(1,0)` returns the cut `0`, and `w=(1,-1)` returns `t≥1/2`. This is worth copying only where a remainder is that quadratic form. It is not a test on KL.

## Direction B. What physics and `tfp` can contribute to diffusion

1. **Radial stiffness is the complement of ideal RMSNorm.** On `‖z‖=1`,

```text
(1/2) D(response)_z = z zᵀ = I - J_RMS(ε=0).
```

The only force the spin test produces, `-(3/4) z`, is annihilated by `J_RMS(ε=0)`. A damper that wants that linearization applies `zzᵀ`, which is Honeycomb at `β=1`, or it applies the vector field `(|z|²-1)z` before any normalization. Shipped `β=3/4` leaves transverse eigenvalue `1/4`, so it is a different operator. This becomes a scan change only if the latent is that doublet on the unit sphere (`RE_ENTER_PORTAL_DOUBLET`). On a generic Euclidean residual it is an identity about projectors, not a training update.

2. **Pick the semigroup or the resolvent, and keep the viscosity lock separate.** If a Fourier symbol is the heat eigenvalue `λ`, the physics family multiplies that mode by `exp(-t λ)` and, for the vortex ansatz, demands kinematic viscosity `λ/2`. The laminar gain `1/(1+ν λ)` is one resolvent application. Two unit-mode passes produce `4/9`, which is neither `exp` nor the resolvent at `2ν`. A continuous arm that stacks `g_2` on top of an already integrated heat step deletes amplitude the clock cannot restore. Portal: `RE_ENTER_PORTAL_HEAT`, and only after the symbol lists are identified term by term.

3. **Soft mixture inherits the KL factor `(1-s)`; hard unmasking does not.** `tfp`’s native formula plus `Statistics.contraction` give a schedule with a theorem: replace the current positive law `p` by `(1-s)p+s g` for a full-support predictive `g`, and KL to `g` contracts by `1-s`. The absorbing bedrock kernel is the operator that cannot cite the theorem (C4). This does not say the mixture will beat the withheld Qwen KL numbers. Those are measurements of a quantizer. The operator distinction is the support of the kernel.

4. **Downdate where the Gram is not certified diagonal.** C5 is an exact test, already at fixture scale: cross `0` allows a frozen pivot; cross `1/5` costs `25/20736` in determinant gain. The occupation algebra certifies the diagonal case for number operators in the Gibbs family, in the mode basis, because the pair ODE forces the covariance to vanish. A Hadamard remix moves those coordinates (C9: `(1,0)↦(3/5,4/5)` at constant Euclidean energy) and destroys the basis in which the shortcut is valid. That is the same non-commutation bedrock 6 records for group-max scales, and the same order gap `q-q²=1/4` that `QuantumSource` records between “square, then project” and “project, then square”. Practical consequence inside `#10`: keep the rank-1 Gram downdate on the open-slot matrix. Do not drop it because a thermal theorem diagonalizes a different family. Do not rotate into a Hadamard basis before that downdate and still use diagonal pivots.

5. **Quadratic readout versus softmax readout.** If a head is the linear velocity, its Hessian is zero and it sits in the same derivative class as `Inference.Scores`. If a head is masked cross-entropy, the Hessian is the Fisher form and the Hellinger metric is exactly one quarter of it, as D6 already checks. `BeforeReading` tying `φ(t)²` to `-q'` is a third shape: a square of a profile proportional to a logistic derivative. It matches neither a constant Hessian nor a state-dependent softmax Hessian at arbitrary `p`. Portal `RE_ENTER_PORTAL_READOUT` only for heads that are linear.

## Dispositions

| item | disposition | why |
| --- | --- | --- |
| Repository pull request, Lean port, or schedule patch | `HOLD_NO_PR` | Survivors are identities across differently typed spaces. Each portal below is a hypothesis, not a diff. |
| C7, the unit-sphere complement `zzᵀ + J_RMS(ε=0) = I`, together with the spin vector in the kernel | `ESCALATE_TO_PROVER` | One matrix identity. Domain: unit vectors. No analytic estimates. |
| C3, D7 likelihood ratio `2`, free-gap reading `log 2`, and the scale separation `27≠32` | `ESCALATE_TO_PROVER` | Finite countermodel beside `unique_up_to_scale`: `χ²` and TV leave the log-cost line. |
| C5, frozen pivot equals live pivot at cross `0`, and the audited error `25/20736` at cross `1/5` | `ESCALATE_TO_PROVER` | Exact `2×2` rational lemma. State the Gram; do not instantiate it on `N_i`. |
| C9, orthogonal energy preservation with occupation coordinates moved, gap `q-q²=1/4` | `ESCALATE_TO_PROVER` | Finite witness that a Euclidean isometry is not an occupation symmetry. |
| C2, resolvent versus heat Cauchy identity | `RE_ENTER_PORTAL_HEAT` | Reopen only with an explicit bijection of symbols. |
| C7b, Honeycomb at `β=1` | `RE_ENTER_PORTAL_DOUBLET` | Reopen only if the latent is the unit doublet whose linearization is `response`. |
| C10b, linear velocity versus quadratic score | `RE_ENTER_PORTAL_READOUT` | Reopen only for a head whose Hessian is identically zero. |
| C1, C4, C5b, C6, C6b, C8, C10, C11, C12, C13 | `HOLD_NO_PR` | Each has an explicit numerical obstruction in the oracle. Further renaming will not remove it. |

Replay: `python3 oracle_emad_diffusion_bridge.py`. A mismatch with the 17 expected tags exits nonzero.
