# U-3 multi-PDE boundary

This note classifies the DSS (dynamically self-similar) weighted-coercivity machine on seven equations. The clock is `τ = T* - t`. A field scales as `τ^{-p}` and lengths scale as `τ^{μ}`. The weight is either the singular power `|y|^{2w}` or the smooth bracket `<y>^{2w} = (1 + |y|^2)^w`.

Every algebraic claim below is checked with `fractions.Fraction` in `pde_boundary/smooth_weight_sqg_4dns_hallmhd.py`. Failures raise `CheckFailure`. The source contains no assertion statements. Seven planted false claims are caught on every run.

## Receipt

Three runs of the final source, each with empty stderr and exit 0, print the same stdout:

- `python3 -I -B`
- `python3 -I -O -B`
- `python3 -I -B -W error`

The SHA-256 is taken over the sorted `key=value` lines only, before the hash line and the status line.

```text
sha256=cc7b8f43696a1e5c100bcb6de5168450312a172c6e421756453eb07bd0b98831
status=PASS
planted_caught=7
```

Rounded outward certificates inside that receipt, still strong enough for the sign they are used for:

| quantity | certified bound |
| --- | --- |
| `J(1/2) = ∫_0^∞ e^{-s/2}/(1+s) ds` | `92257523/100000000 ≤ J ≤ 46376637/50000000` |
| modified-SQG test Rayleigh at `w = -5/4` | `≤ -420837/100000000` |
| 4D Gaussian Rayleigh at `w = -16/5`, `a = 1/2` | `≤ -3638869/50000000` |

`J(1/2)` upper bound is also `< 24/25`.

Exact values added in the same receipt:

| quantity | value |
| --- | --- |
| kernel degree `d + 2α` at `(2, 5/8)` | `13/4` |
| degree after one derivative on the weight | `9/4` |
| degree after the squared weight difference | `5/4` |
| commutator factor at `w = -5/4` | `π * 317/240` |
| Riesz Gamma argument `(d + 2α)/2` | `13/8` |
| Hardy square `((d-2)/2)^2` | `0` at `d = 2`, `1/4` at `d = 3`, `1` at `d = 4` |
| Hall minus ideal induction | `1/2` on the classical clock |

Planted claims that must fail, and do fail: `dilExp_4(1) = 1/4`; `(d, α) = (4, 1)` inside the open 3-wall set; Hall balanced at `(1/2, 1/2, 1/2)`; `λ(-5/4) = 1/5` for modified SQG; 2D Hardy constant equal to 1; Boussinesq `λ(-1/2) = 0`; kernel degree `d + 2α = 3` at `(2, 5/8)`.

## Shared identities

Let `ρ` be radial, `c_0` the similarity weight of the unknown, and `μ` the length exponent. The dilation piece

```text
Q = ∫ ρ [c_0 θ + μ y·∇θ] θ dy
```

equals `∫ [c_0 ρ - (μ/2) div(ρ y)] θ^2 dy`.

Singular weight `ρ = |y|^{2w}`:

```text
div(y ρ) = (d + 2w) |y|^{2w}
Q = κ ∫ |y|^{2w} θ^2 dy
κ = c_0 - μ (d + 2w) / 2
```

Smooth weight `ρ = <y>^{2w}`:

```text
div(y ρ) = (d + 2w) <y>^{2w} - 2w <y>^{2w-2}
```

The density of `Q` is

```text
κ <y>^{2w} + (μ w) <y>^{2w-2}
  = <y>^{2w-2} [ κ |y|^2 + (c_0 - μ d/2) ]
```

with the same `κ`. At the origin the coefficient collapses to `c_0 - μ d/2`, which does not depend on `w`. The leading far-field coefficient is the singular one.

For the natural Navier-Stokes clock `μ = 1/(2α)` and `c_0 = p = 1 - μ`, one has `κ = -λ`, where `λ(w) = -p + μ (d/2 + w)` is the `L^2` similarity growth rate. Exterior drift decay is `κ > 0`, that is `w < 2α - (d+2)/2`.

When `μ = 1/2`, the quadratic-form coefficient is `κ = c_0 - (d+2w)/4`, and `2κ = 2 c_0 - (d+2w)/2`.

Conjugation `g = <y>^w f` turns the local Dirichlet integral into `∫|∇g|^2 - ∫ w^2 u/(1+u)^2 g^2` with `u = |y|^2`. The rational identity

```text
1/4 - u/(1+u)^2 = (1 - u)^2 / (4 (1+u)^2)
```

holds for every `u ≥ 0`, with equality at `u = 1`. The potential is at most `w^2/4`. The squared Hardy constants are `((2-2)/2)^2 = 0`, `((3-2)/2)^2 = 1/4`, and `((4-2)/2)^2 = 1`. In `d = 2` that constant is 0, so a nonzero power `|y|^{2w}` has no positive barrier. The bracket removes that origin catastrophe for `-Δ`. The drift density still takes the negative interior value `c_0 - μ d/2`.

Dilation walls, written as strict rational inequalities:

```text
dilExp(d, α) = (4α - d) / (4α)
E(d, α) = (d+2)/(2α) - 2
2 dilExp + E = 1/α
walls:  2α > 1,   4α > d,   4α < d + 2
```

`dilExp` is the homogeneous `H^1` margin. `λ(0) = E/2` is the unweighted `L^2` growth rate. They agree in sign pattern on some classical points and are different functions. For 3D Navier-Stokes, `dilExp(3,1) = 1/4` and `λ(0) = 1/4`. For 4D Navier-Stokes, `dilExp(4,1) = 0` while `λ(0) = 1/2`.

For `d ≥ 3` the strict polynomial window

```text
-(d-2)/2 < w < 2α - (d+2)/2
```

has length `2α - 2`. It is nonempty exactly when `α > 1`. At `α = 1` the endpoints meet at `w = -(d-2)/2`. In `d = 2` the singular Hardy constant is 0, so no nonzero power is bounded below.

## Classification

| equation | label | exact threshold |
| --- | --- | --- |
| 3D Navier-Stokes | TRANSFERABLE | walls hold; weight endpoint `w = -1/2`, `λ = 0` |
| 3D MHD | CONDITIONAL | `p_B = p_u = 1/2` |
| 3D Boussinesq | CONDITIONAL | `p_θ = 3/2`; scalar `λ_θ(-1/2) = -1`; even scalar blocked |
| 2D modified SQG, weight `<y>^{2w}` | CONDITIONAL | exterior abscissa `w < -5/4`; local form indefinite for every real `w` |
| 4D Navier-Stokes, `α = 1` | OBSTRUCTED | `dilExp_4(1) = 0`; no global polynomial margin |
| 3D Hall-MHD | OBSTRUCTED | no `μ > 0` balances viscosity, inertia, Lorentz, ideal induction, and Hall |
| `d`-dimensional fractional NS | CONDITIONAL | open 3-wall interval; polynomial window iff `α > 1` and `d ≥ 3` |

### 3D Navier-Stokes: TRANSFERABLE

`d = 3`, `α = 1`, `μ = 1/2`, `p = 1/2`. All three walls hold strictly and `dilExp = 1/4`. The polynomial window has length 0. The single endpoint is `w = -1/2`, where `λ = 0` and `w^2` equals the Hardy constant `1/4`. The machine that already lives at that endpoint is the one that transfers. A strict drift gap `λ < 0` together with a strict Hardy gap `w^2 < 1/4` is empty.

### 3D MHD: CONDITIONAL

Lorentz and inertia share the Navier-Stokes clock exactly when `p_B = p_u = 1/2` and `μ = 1/2`. Then `λ_B(w) = λ_u(w)`, so `λ(-1/2) = 0` for both. The Lorentz force is quadratic in `B`, so its linearisation at `B = 0` vanishes. There is no linear critical magnetic Prandtl number in that back-reaction. A kinematic dynamo eigenvalue is a separate bifurcation, not an algebraic wall of this scaling.

Under the orientation-preserving glide `R* = diag(1, -1, -1)`, `det R* = +1`, the magnetic field transforms as the velocity. An improper mirror is a different parity.

### 3D Boussinesq: CONDITIONAL

Buoyancy `θ e_3` forces `p_θ = 3/2` once `p_u = 1/2` and `μ = 1/2`. The scalar abscissa is

```text
λ_θ(w) = -3/4 + w/2
```

At the Navier-Stokes weight `w = -1/2` this equals `-1`, so the pure scalar drift is strictly damping. `R* e_3 = -e_3`, so a temperature that is even under the glide is blocked. The scalar in the machine is odd.

A pure dilation that gave the temperature the velocity weight would make the buoyancy a lower order term. Whether advection by a profile can still produce an unstable eigenvalue is left open by the scaling.

### 2D modified SQG: CONDITIONAL

This boundary uses the modified system `(β, α) = (3/2, 5/8)`. Velocity `u = R^⊥ Λ^{β-1} θ`, dissipation `(-Δ)^α θ`, `d = 2`.

Checked values:

```text
μ = 1/(2α) = 4/5
p_u = 1 - μ = 1/5
p_θ = c_0 = 1 - β μ = -1/5
r_u = p_u / μ = 1/4 = 2α - 1
r_θ = -1/4
dilExp_2(5/8) = 1/5
λ(w) = 1 + (4/5) w
λ(0) = 1
λ(-5/4) = 0
λ(-3/2) = -1/5
interior level c_0 - μ d/2 = -1
```

All three walls hold. The threshold `w < -5/4` is exactly `λ(w) < 0`. It is also the `L^2` threshold of the homogeneous profile of degree `r_θ = -1/4`.

Replacing `|y|^{2w}` by `<y>^{2w}` keeps the same far-field coefficient `κ = -(1 + 4w/5)` and replaces the singular origin by a potential at most `w^2/4`. The interior level stays `-1` for every `w`. Whenever `κ > 0`, the drift density `<y>^{2w-2} (κ |y|^2 - 1)` is negative on the ball `|y|^2 < 1/κ`.

The combined local form (Dirichlet plus drift, after the bracket conjugation) is indefinite for every real `w`.

- For `w ≤ -5/4`, the profile `h(s) = (1 - s/8)^2` on `0 ≤ s ≤ 8` lies in `H^1`. Its Rayleigh quotient is a quadratic in `w` opening downward, with axis above `-5/4` on a `ln(9)` enclosure of width `< 10^{-9}`.

- On that half-line the quotient is at most the value at `w = -5/4`. The certified upper bound is `-420837/100000000`.

- For `w > -5/4`, `κ < 0`. A Gaussian `exp(-a |y|^2 / 2)` with `a = 1/n^2` has Rayleigh quotient affine in `J(a)`. The split at `s = n` gives `J(1/n^2) ≤ 2n`. The majorant tends to `κ`. The script records an `n < 4000` for each `w ∈ {-1, -6/5, 0, 1}`.

The same majorant is negative for every fixed `w > -5/4` once `n` is large enough relative to that `w`. This is a no-go for the local operator `-Δ`.

The integral kernel of `(-Δ)^{5/8}` on the plane is homogeneous of degree `-(d + 2α) = -13/4`. Let `m = <y>^w`, `ρ = m^2`, and `K(z) = |z|^{-13/4}`. The kernel forms are

```text
D(g) = (1/2) ∬ |g(x) - g(y)|^2 K(x-y) dx dy
Q(θ) = (1/2) ∬ [ρ(x)θ(x)^2 + ρ(y)θ(y)^2 - θ(x)θ(y)(ρ(x)+ρ(y))] K dx dy
```

Rational samples check the pointwise identity `|m(x)θ(x) - m(y)θ(y)|^2 = weighted piece + θ(x)θ(y)|m(x)-m(y)|^2`. It is the identity

```text
D(mθ) - Q(θ) = (1/2) ∬ θ(x)θ(y) |m(x)-m(y)|^2 |x-y|^{-13/4} dx dy
```

For `w ≤ 0` one has `0 < m ≤ 1` and `|∇m|^2 ≤ w^2/4`. The gradient comparison is `u/(1+u)^2 ≤ 1/4` together with `(1+u)^{-w} ≥ 1`. At `w = -p/q` the second factor is the integer inequality `(1+u)^p ≥ 1`.

Inside the unit ball the error kernel is at most `(w^2/4) |z|^{-5/4}`. Outside it is at most `|z|^{-13/4}`. The radial integrals equal `4/3` and `4/5`. Both converge. The one-derivative majorant `|z|^{-9/4}` fails the local integral test, because `9/4 > 2`.

Schur's test on the positive kernel gives `|D - Q| ≤ π (w^2/3 + 4/5) ||θ||_2^2`. At `w = -5/4` the rational factor is `317/240`. Since `D ≥ 0`, the kernel form satisfies `Q ≥ -π (317/240) ||θ||_2^2` at that weight.

The Fourier-normalized dissipation is the positive multiple `C_{2,5/8} Q`, with

```text
C_{d,α} = 2^{2α} Γ((d+2α)/2) / (π^{d/2} |Γ(-α)|)
```

The checked inputs are `2α = 5/4` and `(d+2α)/2 = 13/8`. The Gamma values are not evaluated. The product `θ(x)θ(y)` takes both signs, so the estimate is a finite defect. It supplies no positive margin. The sign of the fractional energy remains open.

Every finite `w` leaves a finite abscissa, so `λ(w) < 0` still leaves the dilation semigroup with positive essential spectral radius.

No Hopf pre-screen input was available for this boundary. An angular symmetry reduction does not change `dilExp`.

### 4D Navier-Stokes: OBSTRUCTED

`d = 4`, `α = 1` sits on the wall `4α = d`. Checked: `dilExp_4(1) = 0`, `μ = 1/2`, `p = 1/2`, `λ(w) = (1+w)/2`, Hardy radius `(d-2)/2 = 1`. The squared constant is `((4-2)/2)^2 = 1`. The 2D square is `((2-2)/2)^2 = 0`. The point is outside the open 3-wall set.

Global polynomial no-go. The two strict conditions `w < -1` (drift) and `w^2 < 1` (Hardy) do not meet. They touch at `w = -1`, where `κ = 0` and `w^2` equals the 4D Hardy square `1`. The positive 4D constant is saturated on that wall. The scaling `g_λ(y) = λ^{-2} g(y/λ)` multiplies `∫|∇g|^2` and `∫ g^2/|y|^2` by `λ^{-2}` and preserves `∫ g^2`. Therefore:

- `|w| > 1`: a Hardy deficit can be concentrated (`λ → 0`) and the Rayleigh quotient goes to `-∞`.
- `w > -1`: `κ < 0`, and spreading (`λ → ∞`) drives the quotient to `κ`.
- `w = -1`: the quotient is nonnegative by Hardy and its infimum is 0.

No real `w` gives a uniform `δ > 0`. The script checks the thresholds, the touch, and the emptiness of the strict window. The scaling and the sharp Hardy inequality turn that emptiness into the no-go. Supercritical dissipation opens the window: at `α = 5/4` one has `w ∈ (-1, -1/2)` and `(d, α) = (4, 5/4)` lies in the open 3-wall set.

Smooth weight, proved complement. Write the conjugated potential as `W(s)`, `s = |y|^2`,

```text
W(s) = κ + (w/2)/(1+s) - w^2 s/(1+s)^2
κ = -(1+w)/2
```

- Wide Gaussians have Rayleigh quotient tending to `κ`. A negative rational upper bound is recorded for each `w ∈ {-1/2, -4/5, -1/100, 0, 1/2, 3, 10}`, so every `w > -1` fails.

- At `w = -1` one has `κ = 0`, and the same family drops below `1/20`. There is no uniform `δ > 0`.

- For `w ≤ -16/5`, the Gaussian at `a = 1/2` is negative on the whole `J(1/2)` enclosure. Its axis `-I_1/(4 I_2)` lies to the right of `-16/5`, so every more negative weight is smaller. The certified upper bound at the cut is `-3638869/50000000`.

The open interval `(-16/5, -1)` is not a coercivity theorem. A piecewise-linear Rayleigh-Ritz sample on `t = log|y| ∈ [-6, 9]` with 360 elements, checked against a 180-element mesh on `[-5, 8]`, gives

```text
w = -2.0 :  0.29492043
w = -1.5 :  positive, above 0.1
w = -2.5 :  positive, above 0.1
w = -4.0 : -0.89037750
w = -3.2 : -0.12958689
w = -1.0 :  0.00589401
```

Refinement drift is under `0.03` at `w = -2` and under `0.05` at `w = -4`. A positive Ritz value does not prove a gap. A negative value is consistent with the Gaussian no-go already proved for `w ≤ -16/5`. The sample at `w = -1` shows no definite gap, in line with `κ = 0`.

Exterior margin, separate from the global no-go. Any radial weight with `r (log ρ)' < -2` for large `r` has positive exterior drift density, because that density over `ρ` equals `-1/2 - (1/4) r (log ρ)'`. On functions supported in `|y| ≥ R` the singular factor `1/|y|^2` is bounded. Two checked examples at `w = -2`, where `κ = 1/2`:

- Power weight `|y|^{-4}` on `|y| ≥ 4`: the form is at least `(1/2 - 4/16) ‖g‖^2 = (1/4) ‖g‖^2`.
- Bracket weight on `|y|^2 ≥ 20`: `W(s) - 1/4 = (s^2 - 18s - 3)/(4(1+s)^2) > 0`, so the form is at least `(1/4) ‖g‖^2`.

A far-field margin does not put `(d, α) = (4, 1)` into the open 3-wall set, and it does not give a global coercive estimate.

### 3D Hall-MHD: OBSTRUCTED

The Hall term is `d_i curl(J × B)` with `d_i ≠ 0` fixed. It carries one more derivative than ideal induction. Under the similarity `u ~ τ^{-p_u}`, `B ~ τ^{-p_B}`, `x ~ τ^{μ}`, the exponents of `τ^{-E}` (larger `E` means more singular) are

```text
∂t u          p_u + 1
inertia       2 p_u + μ
viscosity     p_u + 2μ
Lorentz       2 p_B + μ
∂t B          p_B + 1
ideal         p_u + p_B + μ
resistivity   p_B + 2μ
Hall          2 p_B + 2μ
```

Viscosity equals inertia at `μ = 1/2`. Ideal induction equals `∂t B` at `p_u = 1 - μ`. Hall equals `∂t B` at `p_B = 1 - 2μ`. These three conditions give `(p_u, p_B, μ) = (1/2, 0, 1/2)`.

At that point the Lorentz exponent is `1/2` and the inertia exponent is `3/2`, a deficit of `+1`. The Lorentz force is smaller than inertia by `(T* - t)^{+1}` and drops out of the blow-up balance. This is a kinematic Hall regime. The Lorentz coupling is absent from it.

On the classical clock `(p_u, p_B, μ) = (1/2, 1/2, 1/2)` every ideal and Navier-Stokes term has exponent `3/2`, and the Hall exponent is `2`. Hall exceeds the ideal term by `1/2`, that is a factor `(T* - t)^{-1/2}`. With `d_i` fixed, Hall is a singular perturbation as `τ → 0`.

The grouped balance is impossible over the reals. The exponent differences reduce as

```text
viscosity - inertia = μ - p_u
Lorentz - viscosity = 2 p_B - p_u - μ
∂t B - ideal       = 1 - p_u - μ
Hall - ∂t B        = p_B + 2μ - 1
Hall - ideal       = p_B + μ - p_u
resistivity - ∂t B = 2μ - 1
```

`Hall - ideal` is the gap between `curl((curl B) × B)` and `curl(u × B)`. When `p_B = p_u` the gap equals `μ`, the similarity weight of one derivative. On the classical clock it equals `1/2`.

Setting the first two to zero forces `p_u = p_B = μ`. Setting the third to zero forces `1 = 2μ`, hence `μ = 1/2` and `p_u = p_B = 1/2`. Resistivity then matches `∂t B`, and the Hall excess is `1/2`. The script checks these reductions on an affine grid and checks that pinned excess.

A second search, over rationals with denominator at most 12, amplitudes in `[-1, 3]`, and `μ ∈ (0, 3]`, finds no solution of the grouped balance either.

Inviscid bookkeeping gives the same obstruction. `p_u = 1 - μ` and `p_B = 1 - 2μ` make the inertia exponent `2 - μ` and the Lorentz exponent `2 - 3μ`. They agree only at `μ = 0`, which is a static scaling.

No homogeneous DSS scaling with `μ > 0` makes viscosity, advection, and Lorentz share an exponent while `∂t B`, ideal induction, and Hall share an exponent, as long as `d_i` stays a fixed length.

### Fractional Navier-Stokes: CONDITIONAL

The open set `2α > 1`, `4α > d`, `4α < d+2` is nonempty for every integer `d ≥ 1`.

| `d` | open `α` interval | length |
| --- | --- | --- |
| 1 | `(1/2, 3/4)` | `1/4` |
| `d ≥ 2` | `(max(1/2, d/4), (d+2)/4)` | `1/2` |

For `d ≥ 2` the left and right edges each increase by `1/4` when `d` increases by 1, and adjacent intervals overlap on a set of length `1/4`. Endpoints are excluded: `three_walls` is false at both ends. In particular `(3, 5/4)` is the Lions energy edge `E = 0`, `(2, 1/2)` has `dilExp = 0`, and `(2, 1)` is the upper wall.

Classical samples: `(3, 1)` interior, `dilExp = 1/4`; `(4, 1)` on `4α = d`, excluded; `(2, 5/8)` interior, `dilExp = 1/5`.

The polynomial weight window is a further cut, available for `d ≥ 3` exactly when `α > 1`. Inside the 3-wall set that happens on:

- `d = 1`: never (`α < 3/4`)
- `d = 2`: never, and the singular Hardy constant is already 0
- `d = 3`: `α ∈ (1, 5/4)`
- `d = 4`: `α ∈ (1, 3/2)`, for example `α = 5/4` gives `w ∈ (-1, -1/2)`
- `d ≥ 5`: the whole 3-wall interval, since `d/4 > 1`

Exterior weighted drift coercivity is the same upper bound `w < 2α - (d+2)/2`. Together with `2α > 1`, `4α > d`, and `4α < d+2`, that is the feasible set used here. It puts the nonlocal forcing in a space with negative similarity abscissa.

No finite `w` makes the dilation monodromy compact.

## What stays open

- The sign of the fractional modified-SQG energy. For `w ≤ 0` the kernel form `Q` is at least `-π (w^2/3 + 4/5) ||θ||_2^2`. The cross term takes both signs, and `C_{2,5/8}` is outside the rational certificate.

- Whether the 4D bracket form is coercive for any `w` in `(-16/5, -1)`. The spectral samples are evidence on that interval. A positive sample is not a proof.

- A non-polynomial weight can make the exterior coercive at `(d, α) = (4, 1)`, as the two examples show.

- Whether some radial weight makes the global form coercive at critical dissipation is open. The polynomial family cannot.

- `dilExp_4(1)` remains 0 under angular reductions. No separate Hopf pre-screen was available.
