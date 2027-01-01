# Paper, Lean and the Lions wall: a recursive why-peel

Sources: `navier-stokes` at `04d6f97` (paper of 31 December 2026, 89 pages, L. Alpöge and T. Buckmaster), `fluid_lean` at `d012468`, `P124MasterEngine.lean` (`definition#73`), and our `DSSFractionalCriticalityEngine.lean`.

Evidence labels: **[L]** proved in our Lean file. **[V]** exact check in both Python verifiers. **[U]** read in the upstream source. **[P]** stated or proved in the paper. **[W]** written argument here, not machine-checked. **[O]** open.

## 0. Four corrections to the working picture

The brief merged two separate constructions. The sources keep them apart, and the rest of this document follows the sources.

| Working picture | What the sources say |
|---|---|
| The paper proves fractional blow-up with `1 < α < 5/4` | The paper treats the classical equations, `α = 1`. The exponent `501/500` occurs once, in the AI statement (Section 1.6): "a simpler mechanism sufficed to produce unforced hyperdissipative Navier–Stokes blow-up". The paper gives no proof of that sentence **[P]** |
| The `α = 501/500` result uses rotating DSS | The formal hypothesis is `RotatingFractionalProfileExists`: a **steady** profile in a frame turning at a constant rate. `NOTICE` calls its certificate "time-independent data". `lean/README.md` says the `Fractional*` files "are not used by the paper" **[U]** |
| 48 spectral modes | 48 is `k`, the number of parameters. Each has a tangent, a force, a generator and an adjoint field (`data/format.py`, `field_names`; `checks/clauses.py:23`). It is the size of a finite-dimensional border. The profile itself is a sum of many harmonics `(ι1, ι2)`, and the number varies by rectangle (Figure 6) **[U][P]** |
| The package proves blow-up at `α = 501/500` | It proves that data satisfying `CellSystemCondition` imply blow-up. `NOTICE` says "No such data are given in this package" **[U]** |

The two constructions are related. A steady profile turning at angular speed `a` satisfies `W(s+P,y) = R W(s,R⁻¹y)` for **every** `P`, with `R` the rotation by `aP`. So it is a special case of rotated DSS. The `α = 1` profile has one discrete period instead.

## 1. Architecture map

### 1.1 The chain at α = 1

| Step | Paper | Lean | Status |
|---|---|---|---|
| Profile: `W(s+S,y) = R W(s,R⁻¹y)`, `\|W\| ≤ C/(1+\|y\|)` | (1.2), (1.3) | `PeriodicSimilarityProfileExists` | hypothesis of Theorem 1.1 |
| Mild theory in `Ḣ¹`, kernel `τ^(-3/4)` | Lemmas 3.1 to 3.5, (3.7) | `Breakdown/Base`, `Breakdown/Transfer` | formalized |
| Monodromy = contraction `e^(-S/4)` + compact | Lemmas 4.4, 4.5 | `Breakdown/Transfer/Monodromy.lean` | formalized |
| Right inverse, finite-dimensional correction `E` | Proposition 4.3, (4.14) | `Breakdown/Transfer` | formalized |
| Quadratic contraction | Lemma 4.8, `ε₁ = 1/(8C)` | same layer | formalized |
| Cutoff on `R³`; gluing on `T³` with error `L^(-1/2)` | Sections 5, 6 | `breakdown_on_space`, `breakdown_on_torus` | formalized; rate and convergence are not in the formal statement |
| Certificate ⇒ profile | Theorem 7.1, Proposition 7.10 | `extended_certificate_orbit`; box fixed point in `Cert/FixedPointBox.lean` | formal conclusion is a weak profile |
| Finite conditions ⇒ certificate | Proposition B.14 | `breakdownOnSpaceAndTorus_of_cell_system_condition` | Propositions B.1 and B.4 are proved only in Lean |
| The data satisfy the conditions | Appendix D | none | external program `nsorbit`, about 1.4 TB of data, eight H200 cards |

The certificate's profile has isometry `I`, period about `0.36`, 19-fold symmetry about the axis and a half-turn about `y1`. Half a period rotates it by `π/19`. By Remark 7.3 it is therefore also a rotated profile with period `S/2`.

### 1.2 The fractional branch

| Step | Lean | Range |
|---|---|---|
| Rotating steady profile ⇒ blow-up on `R³` and `T³` | `fractional_breakdown_on_space`, `fractional_breakdown_on_torus` | every `1 < α < 5/4` |
| Time-independent certificate ⇒ profile | `fracCertificate_profile` | every `1 < α < 5/4` |
| Cell data ⇒ blow-up | `fractional_breakdown_of_cell_system` | `α = 501/500` only |

Only the last layer fixes the exponent. Moving to another `α` needs new cell data and a cell layer restated for that `α`. The two upper layers already cover the whole interval.

### 1.3 The Schur bridge and the number 48

Near-singular directions of the linearized operator are bordered by `n` forces `b_i` and `n` constraints. In the program `n = k = 48` **[U]**. Each force is a free unknown on which the quadratic form is negative. Proposition B.8 needs the number of negative columns to match the number of free unknowns. Three of our theorems isolate that logic **[L]**: `schur_free_unknown` (one unknown), `free_unknown_closure` (abstract form) and `free_transversal` (the count). Both verifiers check the multi-dimensional rule on random exact matrices: the Schur complement is positive iff `n_- = b` **[V]**. In the program `b` is larger than 48, since it also counts real global unknowns, zero-block unknowns and complex ports (`checks/free_count.py`) **[U]**.

## 2. Exact exponents

For dissipation `(-Δ)^α` in three dimensions, `u = (T-t)^(-(2α-1)/(2α)) W(s, y)` with `y = x/(T-t)^(1/(2α))`.

| Quantity | Formula | α = 1 | α = 501/500 | α = 5/4 | Sign change |
|---|---|---:|---:|---:|---|
| Sup-norm rate | `(2α-1)/(2α)` | 1/2 | 251/501 | 3/5 | 1/2 |
| `L²` coefficient, `damp 0 α` | `(4α-5)/(4α)` | -1/4 | -124/501 | **0** | **5/4** |
| `Ḣ¹` contraction and blow-up rate, `damp 1 α` | `1 - 3/(4α)` | 1/4 | 42/167 | 2/5 | 3/4 |
| Kernel singularity, `duhamel 1 α` | `3/(4α)` | 3/4 | 125/167 | 3/5 | |
| Enstrophy load | `(4α-3)/2` | 1/2 | 63/125 | **1** | **5/4** (load = 1) |
| Dissipation rate | `(6α-5)/(2α)` | 1/2 | 253/501 | **1** | **5/4** (rate = 1) |
| Critical Sobolev index | `(5-4α)/2` | 1/2 | 62/125 | 0 | 5/4 |

The `damp`, `duhamel`, load and index rows are **[L]**. Apart from the sup-norm rate, which is **[W]**, the table is also **[V]**.

The regularity balance is `duhamel s α + damp s α = 1` for every `s` (`duhamel_damp`). The kernel is integrable in time exactly when the free flow contracts. Both conditions say `s > (5-4α)/2`.

## 3. Peel (a): why a periodic orbit works, and what stops at 5/4

Sieve used at each layer. **T1**: is it an artefact of method or notation? **T2**: does it rest on a hidden shared assumption? **T3**: does a counterexample or limiting case break it? **T4**: is it a theorem at which the peel may stop?

**Why 1. Why did continuous self-similarity fail at α = 1?**
Nečas–Růžička–Šverák and Tsai exclude steady profiles in `L^p`, `3 ≤ p < ∞`, and a profile here has slices in `L⁶` **[P]**. The engine of their proof is the head pressure `Π = |W|²/2 + p + y·W/2`. For a steady solution it obeys a maximum principle.
*Sieve:* T1 passes, since it is a theorem and not a failed search. T2 fails: the argument assumes `∂_s W = 0`. Peel on.

**Why 2. What does dependence on `s` change?**
For an exact divergence-free solution with its pressure,

`∂_s Π + (W + y/2)·∇Π - ΔΠ = -|curl W|² + ∂_s p`.

The identity holds exactly on random polynomial fields once the residual terms are kept, and it fails if `∂_s p` is dropped **[V]**. In the steady case the right side has a sign. A periodic orbit has the extra term `∂_s p`, with mean zero over a period and no sign. In a steadily rotating frame that term becomes a multiple of the angular derivative of `p`, again without a sign **[W]**.
*Sieve:* T3 matters here. Losing an obstruction does not produce a solution. For small period, or small or large angular speed, profiles are still excluded (Chae–Wolf; Pineau–Vicol) **[P]**. So "DSS works" means "DSS is not excluded, and a certificate is claimed". It does not mean periodicity makes blow-up automatic.

**Why 3. Why might a steady rotating profile be enough just above α = 1?**
For `α > 1` the semigroup of `(-Δ)^α` does not preserve positivity. If its kernel were a probability density, its second moment would be `-∂²` of `exp(-|ξ|^(2α))` at zero, which vanishes, so the density would be a point mass. The identity above also uses the Leibniz rule for `Δ`. The known exclusion proof therefore loses two supports as soon as `α > 1` **[W]**.
*Sieve:* T1 warning. This explains why a known *proof* stops. It does not show that non-rotating steady profiles exist for `α > 1`. The paper does not explain its "simpler mechanism". Identifying it with the steady rotating profile is our inference from the Lean files.

**Why 4. Why does an orbit with unknown unstable directions suffice?**
The free flow over one period contracts `Ḣ¹` by `e^(-S/4)`, and the profile adds a compact operator. Only finitely many multipliers lie outside a disc of radius `Θ < 1`. Each is cancelled by adjusting the datum. Our Lean file proves the algebraic core for any rank: forward stable bound, backward unstable solution on every finite horizon, and infinite-horizon selection with uniqueness (`dss_codim_closure`, `unstable_selection`) **[L]**. Convergence and completeness enter the last theorem as hypotheses.
*Sieve:* T3 is sharp. Without correction a mode with multiplier at least one never decays (`uncorrected_mode_persists`). In the exact model an error of `10⁻⁶` grows to `17179869184/15625`, above one million, in 40 periods **[V]**.

**Why 5. Why a border of 48?**
It removes the computed near-kernel, including time translation, so the remaining operator has a usable inverse bound. The count is a property of this certificate.
*Sieve:* T1 catches it. **False bedrock.** Nothing found in the sources makes 48, or the 19-fold symmetry, necessary. The structural fact is finite rank together with `n_- = b`.

**Why 6. Does the stability engine weaken as α rises to 5/4?**
No. It gets stronger. The `Ḣ¹` contraction rises from `1/4` through `42/167` to `2/5`, and the kernel singularity falls from `3/4` to `3/5`. A Sobolev index `s` with `s_c < s < 3/2` exists for all `α > 1/2` (`engine_index_exists`) **[L]**.
*Sieve:* T3 rejects the natural guess that the linear theory breaks at the wall.

**Why 7. What does break?**
The energy ledger. If period `k` dissipates `D r^k`, then with `α = m/n` the ratio solves `r^(2m) λ^(4m) = λ^(5n)`, so `r = λ^((5-4α)/(2α))`.

- `r < 1` iff `α < 5/4` (`period_ratio_wall`) **[L]**.
- In an Archimedean field, a nonzero orbit fits some finite budget iff `α < 5/4` (`energy_wall`) **[L]**.
- At `α = 5/4` every period costs the same, and no budget suffices (`ledger_at_wall`) **[L]**.

There is a second view in space. A profile with tail exactly of size `|y|^(-(2α-1))` has infinite energy for `α ≤ 5/4`. Below the wall the tail is cut off at finite cost. Above it the profile lies in `L²`, and the period-mean identity `damp 0 α · X + Y = 0` with `X, Y ≥ 0` forces `X = 0` (`l2_profile_trivial`) **[L]**. Deriving that identity from the equation is **[W]**.

**Why 8. Why is 5/4 the number?**
Energy scales with exponent `2(2α-1) - 3 = 4α - 5` (`energy_eq_damp`) **[L]**. At zero, a blow-up bubble carries the same energy at every scale.
*Sieve:* T1 passes, since the exponent depends only on dimension, the order of dissipation and one derivative in the nonlinearity. T2 names the assumption: energy is controlled, which fails with unbounded forcing or infinite-energy data. T3: the window `1/2 < α < (d+2)/4` moves with dimension as expected (`ns_window`). T4: for `α ≥ 5/4`, Lions' classical theorem gives global regularity. **True bedrock. Stop.**

So 5/4 is a theorem about the equation, and a better certificate cannot cross it. The open region is inside the interval.

### 3.1 What separates 501/500 from 5/4

1. **Distance.** `501/500` covers `1/125`, or 0.8%, of the gap from 1 to 5/4. The symbol gains only `|ξ|^(1/250)` over the Laplacian. The fractional certificate accordingly splits off an ordinary viscosity `splitVisc` and treats the rest as a remainder **[U]**.
2. **Energy toll.** The profile part of the dissipation is `(T-t)^((5-4α)/(2α) - 1)` times a periodic factor. With `T = 1` and constant mean rate `Y`, it totals `2αY/(5-4α)`. The energy inequality then asks for initial energy of at least `4α/(5-4α) · Y`. The factor is `4` at `α = 1`, `501/124 ≈ 4.04` at `501/500`, and it diverges at `5/4`. This is leading order only and ignores the perturbation **[W]**.
3. **Existence.** No scaling argument here excludes a profile at any `α` in `(1, 5/4)`. None supplies one either. Continuation in `α` from `501/500` is open, as is its limit `α → 1⁺`, which bears on rotating steady profiles of the classical equations **[O]**.

### 3.2 Where upstream Lean uses α < 5/4

The `Frac`, `FracCell` and `FracCert` folders write `α < 5/4` 438 times and `α < 3/2` 134 times. Much of the regularity layer in `Frac` (`apriori`, `flow`, `mildRegular`) is stated up to `3/2`. We scanned lines whose arithmetic mentions the hypothesis and read the candidates. This was not a full dependency trace.

| Location | Condition needed | Verdict |
|---|---|---|
| `Frac/TorusCutoffMass.lean:142, 239` (`radial_le`) | `2α - 1 < 3/2` | **Exactly the wall.** It bounds the energy of the cut profile. The constant contains `1/(5-4α)`, which is `125/124` at `501/500` and diverges at `5/4` |
| `Frac/SpaceLowerBound.lean:425` (`integrable_nearFarKernel`) | `4α - 2 < 3` | Also exactly `5/4`, but it looks **accidental** (below) |
| `Frac/TorusApproxDatum.lean:86` (`inner_bound`) | `7/2 - 2α ≥ 0` | slack up to `7/4` |

On the second row: the proof splits `d^(-(1+2α))` into `d^(-4)` and `d^(-(4α-2))`. A split `d^(-p)`, `d^(-(4α+2-p))` needs `p < 5` and `p > 4α - 1`. Such a `p` exists for every `α < 3/2`, and the choice `p = 4` is what gives `5/4`. This is a reading of the exponents **[W]**. We did not rebuild the lemma.

The lower end `1 < α` is also an artefact of representation. `fractionalNormalizer` integrates a second-order remainder against `|z|^(-(3+2α))`, which converges only for `1 < α < 2`. Its tail grows like `1/(2α-2)`, which is `250` at `501/500` **[W]**. So the two ends of `(1, 5/4)` differ in kind: the left comes from a formula, the right from the equation.

## 4. Peel (b): three operators compared

### 4.1 Comparison

| | Navier–Stokes DSS | `fluid_lean` staircase | P1 + P2 + P4 engine |
|---|---|---|---|
| Object | periodic orbit of an unforced viscous flow | forced inviscid Euler (3D), Boussinesq (2D) | pairs in an abstract comparison system |
| Step operator | one fixed monodromy `M`, repeated | a new stage each time, `A(n+1) ≥ q^n A(n)` eventually for every `q` | inequality at each scale `n` |
| Dissipation | order `2α`, compact correction | none | none; `γ` is an abstract gap |
| Forcing | zero | smooth and essential | not applicable |
| Unstable directions | finite rank, cancelled by the datum | no fixed operator to diagonalize | not applicable |
| Key scalar | `1 - ϑ`, and `a < Θ`, `qΘ < 1` | superexponential growth | `ω γ - ε > 0` |
| Conclusion | existence of a blow-up solution | existence; uniqueness in a Lipschitz class | uniqueness (`Unique X`) |
| Trust | Lean implication plus external computation | inside the Lean kernel | inside the Lean kernel |

### 4.2 Against the staircase

**Why are the two not one mechanism?** A DSS orbit has amplitude `A_n = A_0 ρ^n` for fixed `ρ`. A `Staircase` needs `A(n+1)/A(n) ≥ q^n` eventually for every `q`. With `q = 2` this asks a constant to exceed `2^n`. **No DSS orbit is a staircase** **[W]**.
*Sieve:* T2 passes, since the statement uses only the field `superexp` of the structure.

**Why does one need force and the other not?** With viscosity, scaling fixes one amplitude law and smoothing makes the unstable space finite-dimensional. Without viscosity there is no smoothing, so the compactness argument has no input. Our criterion records this: Euler fails only the smoothing test, while its energy test passes (`euler_closed`) **[L]**.
*Sieve:* T1 warning. This is a statement about *this engine*. The paper cites an unforced Euler blow-up result by another route **[P]**, so force is not necessary for Euler blow-up in general.

**What about viscous Boussinesq?** With nonzero temperature the bounded quantity `‖θ‖_∞` has exponent `4α - 1 > 0`, so the criterion closes for every `α > 1/2` (`boussinesq_temperature_closed`) **[L]**. The inviscid staircase is outside that hypothesis, and there is no conflict.

### 4.3 Against the master engine

| Component | Exact correspondence | Where it stops |
|---|---|---|
| Absorption | `reference_absorption`: `(1-ϑ)n ≤ c1 F + f + p`. This has the shape of `rigidity_bound` with `ωγ = 1`, `ε = ϑ` | one scale; the budget stays positive |
| Block Schur | `schur_free_unknown` with `B = -c` is the scalar case of `Block.schur` with negative `B`. The completed square is the same, and the gain is `b²/c` | the engine assumes the negative block; the certificate must count it |
| P1, detection at arbitrarily late scales | nearest relative: one period determines all others | not a comparison of two objects |
| P4 collapse | would need the budget to vanish | the certificate's residual is fixed and nonzero |

**Why does the engine not give the profile?** It proves that two objects coincide. The certificate needs one object to exist, and it gets this from a fixed point. Its conclusion allows other profiles nearby.
*Sieve:* T1 rejects the slogan "DSS is an instance of P1 + P2 + P4". The shared part is one linear inequality and one completed square. The fixed point, the compactness and the spectral splitting are outside it. The correspondence is **[W]**: no Lean file imports both developments.

## 5. Theorem inventory: all 75

Seven use no axioms. The other 68 use `propext`, `Classical.choice` and `Quot.sound`. Generic results hold over any linearly ordered field.

| Group | Theorems | What they give |
|---|---|---|
| Ordered-field helpers (14) | `mul_le_left`, `mul_lt_left`, `mul_nn`, `pos_of_mul`, `mul_self_le`, `lt_of_mul_self`, `sign_of_mul`, `pow_pos'`, `pow_nn`, `mul_pow'`, `one_le_pow'`, `pow_succ_lt_one`, `pow_strict_anti`, `pow_anti` | products, signs, powers |
| Exponents (10) | `damp_mul`, `energy_sign`, `h1_damp`, `h1_damp_values`, `duhamel_damp`, `damp_pos_iff`, `engine_index_exists`, `enstrophy_wall`, `cutoff_mass_exponent`, `l2_profile_trivial` | Section 2 |
| Energy ledger (5) | `ledger_closed`, `ledger_bounded`, `rep_le_ledger`, `period_ratio_wall`, `energy_wall` | Why 7 |
| Group identities (5, no axioms) | `g_sub_zero`, `g_sub_add`, `g_cancel`, `g_neg_sub`, `g_add_sub_add` | abelian groups |
| Norms and orbits (10) | `GNorm.sub_le`, `GNorm.sub_comm` (both no axioms), `stable_bound`, `unstable_horizon`, `correction_rigid`, `traj_of_rec`, `traj_diff`, `select_aux`, `select_aux2`, `unstable_selection` | recursion (4.14), infinite horizon |
| Closure (3) | `dss_codim_closure`, `closure_constants`, `uncorrected_mode_persists` | finite-codimension trapping |
| Nonlinear trap (4) | `quadratic_trap`, `quadratic_trap_full`, `quadratic_trap_sharp`, `picard_trapped` | Lemma 4.8: `1/8` for rate one half, `< 1/4` for any contraction, no scalar solution above `1/4` |
| Certificate algebra (5) | `reference_absorption`, `multiplier_absorption`, `certificate_size`, `certificate_sup`, `appendixB_constants` | (7.52), Lemma B.2, (7.59), and `M < 0.01695`, `ε < 0.0075` |
| Free unknowns (4) | `schur_free_unknown`, `free_unknown_closure`, `free_transversal`, `clamped_newton_kills_force` | Proposition B.8, (7.29), (7.30) |
| Transfer criterion (9) | `ns_window`, `ns3_window`, `energy_eq_damp`, `ns3_examples`, `boussinesq_temperature_closed`, `sqg_closed`, `ns2d_closed`, `euler_closed`, `lower_order_fades` | scaling tests by family |
| Rational instances (6) | `rep_rat`, `rat_arch`, `closure_instance`, `trap_instance`, `ledger_at_one`, `ledger_at_wall` | hypotheses are satisfiable |

## 6. Honest boundaries (Law 4)

1. **We do not prove blow-up**, existence of a profile, or global regularity. The Lean file contains no partial differential equation.
2. **We did not verify the certificate.** The `α = 1` result depends on an external computation that we did not run. Upstream also says the patched Lean package "was not rebuilt when this repository was assembled", and we did not rebuild it.
3. **`501/500` is unverified here.** We have the implication and the authors' sentence. The repository contains no fractional data.
4. **`EngineOpen` is a definition of necessary scaling tests.** Passing it is no evidence of blow-up. Failing it closes only this route.
5. **`unstable_selection` assumes** geometric completeness and decay of `D(qΘ)^L`. `clamped_newton_kills_force` assumes the fixed point.
6. **`energy_wall` starts from the per-period cost `D r^k`.** That a discretely self-similar orbit has this cost is a scaling computation **[W]**, not a Lean theorem about a flow.
7. **The wall is classical.** The regularity theorem for `α ≥ 5/4` is due to Lions. What we add is the exact separation of the energy ledger from the stability engine, and the reading of the upstream sources.
8. **The staircase and master-engine comparisons are written arguments.**

## 7. Three findings at the wall

1. **The wall is in the energy, not in the stability.** From `α = 1` to `5/4` the contraction improves from `1/4` to `2/5`. The per-period energy ratio tends to one, and the energy toll `4α/(5-4α)` diverges.
2. **The interval `(1, 5/4)` has one real end.** The left end comes from the singular-integral formula. At the right end one upstream use (`radial_le`) is the true threshold. Another (`integrable_nearFarKernel`) appears to hit `5/4` only through the choice `p = 4`.
3. **`501/500` is a different construction from the paper's.** Its formal hypothesis is a steady rotating profile, and only its cell layer fixes the exponent. What is missing between `501/500` and `5/4` is a profile with data at each new `α`.

**Next test.** Continue the rotating steady profile in `α` in both directions. Towards `5/4`, track `Y/(5-4α)`. Towards `1`, test whether the angular speed and the decay constant stay bounded. A bounded limit would be a candidate rotating self-similar profile for the classical equations, the question recorded as Open Problem 5.2 by Bradshaw and Tsai.
