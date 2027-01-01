# MHD, Boussinesq, and modified SQG under the Buckmaster scaling

This note records the scaling identities, the parity of the mirror rotation, the glide character on azimuthal mode 19, and the spectra computed by `mhd_glide_dynamo_probe.py`. Viscosity is normalized to 1, so the magnetic Prandtl number is `Pm = 1/η`.

The Buckmaster profile itself is not an input. Nothing below is a spectral computation of that profile. The period printed in the anatomy as a decimal near 0.36 is not used.

## 1. Similarity coordinates

Let `τ = T* - t > 0` and `s = -log τ`, so `τ = e^{-s}` and `s → +∞` as `t → T*`. Set `y = x τ^{-μ}`.

For a field `f(x,t) = τ^{-p} F(y,s)`,

```
∂_τ F-composition = τ^{-p-1} (-p F - ∂_s F - μ y·∇F),
```

because `∂s/∂τ = -1/τ` and `∂y/∂τ = -μ τ^{-1} y`. Since `∂_t = -∂_τ`,

```
∂_t f = τ^{-p-1} (∂_s F + p F + μ y·∇F).
```

Navier–Stokes balance at dissipation order 1 forces `μ = 1/2` and `p_u = 1/2`. The time derivative scales as `τ^{-p_u-1}`. The inertial term `(u·∇)u` scales as `τ^{-2 p_u - μ}`. Equating exponents gives `p_u = 1 - μ`. The viscous term `ν Δu` scales as `τ^{-p_u - 2μ}`, which matches the time derivative when `2μ = 1`. Thus `μ = 1/2` and `p_u = 1/2`, which is the `(T* - t)^{-1/2}` velocity scaling. Multiplying the momentum equation by `τ^{3/2}` produces

```
∂_s U + (1/2) U + (1/2) y·∇U + (U·∇)U + ∇P = ν ΔU + τ^{3/2} (B·∇_x) B.
```

`Breakdown/Frac/StRealize.lean:15` defines `dilExponent α = 1 - 3/(4α)`. The three-wall extension used here is `dilExp_d(α) = 1 - d/(4α)`. The probe checks

| d | α | dilExp |
|---|---|---|
| 3 | 1 | 1/4 |
| 4 | 1 | 0 |
| 3 | 3/4 | 0 |
| 2 | 5/8 | 1/5 |
| 3 | 5/8 | -1/5 |

The identity `2 dilExp_3(α) + (5 - 4α)/(2α) = 1/α` holds at `α = 1, 5/8, 3/4, 5/4` by direct rational arithmetic in the probe.

## 2. Parity under `R*`

`R* = diag(1, -1, -1)` is rotation by `π` about the first axis. Its determinant equals 1, and `R* R* = I`. A proper rotation acts on polar vectors and on axial vectors by the same rule: `(R·v)(y) = R v(R^{-1} y)`.

The mirror `S = diag(1, 1, -1)` has determinant `-1`. On that mirror the axial image is `det(S)` times the polar image. For the test vector `(3, -2, 5)` the probe records

- polar image under `R*`: `(3, 2, -5)`, equal to the axial image;
- polar image under `S`: `(3, -2, -5)`;
- axial image under `S`: `(-3, 2, 5)`.

The Lie-algebra relation `Ad_{R*}(Ω ∂_φ) = -Ω ∂_φ` is the same fact on the rigid rotation `U(y) = (-y_2, y_1, 0)`. The probe checks `(R* · U)(y) = -U(y)` at `y = (2, -3, 4)`.

An extra minus on `B` under this `R*` would be the wrong parity. `B` and `u` transform the same way under `R*`. The axial minus appears on an improper mirror.

## 3. Magnetic weight

Write `B = τ^{-p_B} b(y,s)`. In the induction equation every term has the same `τ` power for every `p_B`:

- `∂_t B` scales as `τ^{-p_B-1}`;
- `(u·∇)B` and `(B·∇)u` scale as `τ^{-p_u-μ-p_B} = τ^{-p_B-1}`;
- `η ΔB` scales as `τ^{-p_B-2μ} = τ^{-p_B-1}`.

The induction equation does not select `p_B`. The Lorentz force does. `(B·∇_x)B` scales as `τ^{-2 p_B - μ} = τ^{-2 p_B - 1/2}`. The momentum residual scales as `τ^{-3/2}`. These agree when `2 p_B + 1/2 = 3/2`, so `p_B = 1/2`. If `p_B < 1/2`, the Lorentz force is smaller than the leading residual and drops out of the profile equation.

At `B = 0` the map `B ↦ (B·∇)B` is quadratic, so its derivative is zero. The linearization of the velocity equation about `(Ū, 0)` does not contain `B`. A linear critical Prandtl number for back-reaction does not exist. A nonlinear bootstrap is open.

Multiplying the induction equation by `τ^{p_B+1}` at `p_B = μ = 1/2` gives

```
∂_s b = -(1/2) b - (1/2) y·∇b - (U·∇)b + (b·∇)U + η Δb,
```

up to the divergence-free projection.

### Weighted spectrum of the dilation piece

On `L2(R^d)` the Euler operator `y·∇` has spectrum `-d/2 + iR`. The unitary map `(Uf)(t, ω) = e^{d t / 2} f(e^t ω)`, with `t = log|y|`, sends `r ∂_r` to `∂_t - d/2`, and `∂_t` on `L2(R)` has spectrum `iR`.

Therefore `-p - μ y·∇` has real part `-p + μ d/2` on that line. Passing to `L2(|y|^{2w} dy)` conjugates `y·∇` to `y·∇ - w`, because

```
y·∇(|y|^{-w} g) = |y|^{-w} (y·∇g - w g).
```

The real part becomes `-p + μ(d/2 + w)`.

For the coupled magnetic weight `p = 1/2`, `μ = 1/2`, `d = 3`,

```
λ(w) = 1/4 + w/2 = (1/2)(w + 1/2).
```

This is negative when `w < -1/2`, zero at `w = -1/2`, and finite for every finite `w`. A field with size `|y|^{-1}` lies in the weighted `L2` only for `w < -1/2`: the radial integrand behaves as `r^{2w} dr` at infinity, which converges when `2w < -1`.

In three dimensions the Hardy constant is `((3-2)/2)^2 = 1/4`. At `|w| = 1/2` that constant equals `w^2`, so the formal remainder `1 - w^2/(1/4)` is 0. The two-dimensional argument that sends the Dirichlet form to `-∞` does not apply on this line. The dilation formula above is unchanged.

The line `λ(w) + i (1/2) ξ`, `ξ ∈ R`, is mapped by the semigroup to the circle of radius `e^{s λ(w)}`. That circle is a single point only in the limit `λ → -∞`. No finite polynomial weight produces that limit. On unweighted `L2` one has `λ(0) = 1/4`. That growth of the similarity norm holds the physical `L2` norm fixed, because `∫ |B|^2 dx = τ^{1/2} ∫ |b|^2 dy` and `e^{s/4} = τ^{-1/4}`. It is not, by itself, a dynamo eigenvalue to the right of the physical-energy line.

## 4. Glide character on mode 19

The half-glide is rotation by `π/19` about the third axis, advanced by half a period. On the Fourier mode `e^{i m φ}` the rotation by `π/19` multiplies by `e^{i m π / 19}`. For `m = 19` the exponent equals `iπ`, and the character equals `-1`. The square of that character is `+1`, which is the character of a full turn `2π`.

On the real plane of `(Re b, Im b)` the algebraic factor is `-I`. Its determinant equals 1 and its square is the identity. The probe checks both.

The half-period monodromy is this factor composed with the propagator `exp(L S/2)`. The character has modulus 1, so it does not decide growth. The anatomy decimal for `S` is not a certified rational, and the probe does not use it. Whenever the real part `α` of the generator is negative, `|μ| = exp(α S/2) < 1` for every `S > 0`.

For a pure rigid rotation away from a shear layer, the real rate on a helical mode of wave-numbers `(κ, ℓ) = (19, 1)` is the scalar

```
α(η) = -1/2 - η(19^2 + 1) = -1/2 - 362 η.
```

The Doppler shift from the rotation is imaginary and does not enter `α`. At `η = 0` one has `α = -1/2`. For every `η > 0` one has `α < -1/2`. The set of finite `Pm` on which this mode grows is empty. The probe records `Pm_c = inf` and `eta_c = 0`.

## 5. The linear jet is not equivariant

The Fourier shear used in section 6 is the mode coupling of a field whose linear jet is `U(y) = (0, y_1, 2 y_1)`. On the first axis, `y = (1, 0, 0)` is fixed by `R*`, but

```
R* U(y) = (0, -1, -2) ≠ U(y).
```

Polar equivariance fails. Section 6 is a screened Fourier model of that shear. It is not a glide-symmetric flow. The glide datum sits in section 4, as the character `-1`. The abscissa in section 6 belongs to this comparison model alone.

## 6. Band-1 shear sheet

The model velocity couples Fourier modes in the first coordinate through the multipliers of `sin y_1` and `sin 2 y_1`, with azimuthal wave-number `m` and axial wave-number `ℓ`. Band 1 keeps `n ∈ {-1, 0, 1}`. Each mode is reduced to two divergence-free polarizations. The resulting real `6×6` generator is what the probe calls the sheet. The dilation `y·∇` is not a Fourier multiplier and is absent from this matrix. Section 3 carries that term.

### Block form

Order the basis as `(n, pol)` with `n = -1, 0, 1` and `pol = 0, 1`. The two polarizations decouple in one direction: the block from polarization 0 into polarization 1 is zero, and the two diagonal `3×3` blocks are equal. For every triple in the sweep below, that common block equals

```
G = [ -1/2 - η k_1 ,   m/2 ,   ℓ/2 ]
    [ -m/2           , -1/2 - η k_0 ,  m/2 ]
    [ -ℓ/2           , -m/2         , -1/2 - η k_1 ]
```

with `k_0 = m^2 + ℓ^2` and `k_1 = k_0 + 1`. The symmetric part is the diagonal `diag(-1/2-η k_1, -1/2-η k_0, -1/2-η k_1)`. Its largest entry is

```
α_upper(η) = -1/2 - η(m^2 + ℓ^2).
```

The cofactor expansion

```
det(zI - G) = (z+a)^2 (z+b) + (m^2/2)(z+a) + (ℓ^2/4)(z+b),
```

where `a = 1/2 + η k_1` and `b = 1/2 + η k_0`, matches the Bareiss characteristic polynomial of `G`. The characteristic polynomial of the `6×6` equals the square of that cubic, so the spectra agree, including multiplicity.

### Abscissa

For a real matrix and a unit eigenvector in `C^n`, `Re λ = v* ((M+M^T)/2) v`, which is at most the largest eigenvalue of the symmetric part. Applied to `G`, every eigenvalue satisfies `Re λ ≤ α_upper(η)`.

At `η = 0` the cubic factors as `(z + 1/2) ((z + 1/2)^2 + σ)` with

```
σ = (2 m^2 + ℓ^2)/4.
```

Thus `-1/2` is an eigenvalue, and the abscissa equals `-1/2`. For `η > 0` the same bound is strictly less than `-1/2`, because `m^2 + ℓ^2 ≥ 1` on the sheets considered. There is no crossing at a positive resistivity. A bisection in `η` is not used, and no printed threshold depends on a step count.

For `(m, ℓ) = (19, 1)`,

| η | α_upper |
|---|---|
| 0 | -1/2 |
| 1/362 | -3/2 |
| 1 | -725/2 |

Here `σ = 723/4`. The sweep covers `m ∈ {1,...,12,19}`, `ℓ ∈ {1,2,3,4}`, and `η ∈ {0, 1/2, 1}`: 156 triples, 0 mismatches. The printed rows add `(1,1,1/4)`, `(2,3,1/5)`, and `(5,4,0)`.

### Jordan form at `η = 0`, mode 19

On the shifted matrix `G_6 + (1/2) I`:

- eigenvalue `0` (the generator eigenvalue `-1/2`) has algebraic multiplicity 2 and geometric multiplicity 1;
- `S^2 + (723/4) I` has nullity 2, and its square has nullity 4, so the oscillatory factor `z^2 + 723/4` is a non-semisimple block of algebraic size 4.

The ideal evolution is `O(s) e^{-s/2}` times a bounded oscillation. With `s = log(1/τ)` and the prefactor `τ^{-1/2}`,

```
τ^{-1/2} · s · e^{-s/2} = s = log(1/τ),
```

because `e^{-s/2} = τ^{1/2}`. Ideal `B` grows at most logarithmically. It does not track the velocity blow-up `τ^{-1/2}`.

For `η > 0`, `α ≤ -1/2 - η k_0 < -1/2`, so the similarity factor contributes at least `τ^{1/2 + η k_0}` against the prefactor `τ^{-1/2}`. Physical `B` tends to 0. At `η = 1` and `(m, ℓ) = (19, 1)` the series for `exp(-725/2)` contracts in 363 terms, and the enclosure gives `exp(-725/2) ≤ 2^{-521}`.

The sheet threshold is `η_c = 0`, recorded as `Pm_c = inf`.

## 7. Symmetric two-mode contrast

The `2×2` matrix with diagonal `-1/2 - 2η` and off-diagonal `1` has eigenvalues `-1/2 - 2η ± 1`. At `η = 0` the larger one equals `+1/2`. It crosses 0 at `η = 1/4`, so `Pm_c = 4` for this matrix. The characteristic polynomial matches `(z - d - 1)(z - d + 1)` with `d = -1/2 - 2η`.

This growth is not the sheet abscissa. The sheet abscissa at `η = 0` equals `-1/2`. The two numbers are printed on separate lines.

## 8. Uniform linear strain

A linear field has vanishing second derivatives. The probe checks the second finite difference of three rational linear forms at `y = (3, -2, 5)` and gets 0. Resistivity, which hits `B` through `Δ`, is absent on this sector.

A strain that preserves rotations about the third axis has symmetric part `diag(a, a, -2a)`. Its eigenvalues are `a, a, -2a`. Relative to the coupled weight `-1/2`, the growth rates are `a - 1/2` and `-2a - 1/2`. The larger one is zero at `a = 1/2` and at `a = -1/4`, equals `1/2` at `a = 1`, and equals `3/2` at `a = -1`. No magnetic Prandtl number enters. A critical `Pm` is not defined for this sector.

## 9. Boussinesq at `α = 1`

The buoyancy term is `θ e_3`. If `θ = τ^{-p_θ} Θ`, the force scales as `τ^{-p_θ}`. It sits in the leading momentum balance when `p_θ = 3/2`. The temperature equation has the same scaling freedom as the induction equation: advection by a velocity of weight `1/2` and diffusion of order 1 both scale as `τ^{-p_θ-1}`. The scalar equation does not select `p_θ`. The value `3/2` is the coupled choice.

`R* e_3 = -e_3`. The force `Θ e_3` transforms as a polar vector if and only if `Θ(R* y) = -Θ(y)`. The probe evaluates both sides at `y = (1, 2, 3)` and at `R* y`:

- `Θ(y) = y_3` agrees on both points;
- `Θ(y) = 1` disagrees on both points.

An even temperature is obstructed inside the `R*` symmetry class. The odd sector is invariant.

Without advection, the dilation piece `-3/2 - (1/2) y·∇` on `L2(R^3)` has real part `-3/4`. Indeed `y·∇ = S - 3/2` with `S` skew-adjoint, so

```
-3/2 - (1/2) y·∇ = -3/4 - (1/2) S.
```

Diffusion `κ Δ` is non-positive on Schwartz fields, so the numerical range stays in `Re ≤ -3/4`. A solution in `L2` decays at least as `e^{-(3/4) s} = τ^{3/4}`. The physical exponent falls from `3/2` to

```
p_eff = 3/2 + (-3/4) = 3/4.
```

The force then scales as `τ^{-3/4}`, while the momentum residual scales as `τ^{-3/2}`. The ratio is `τ^{3/4}` and tends to 0. At the level of this dilation bound, the coupled weight decouples.

Advection by a profile `U` is not in the bound. Whether that transport produces a discrete unstable eigenvalue is open. No coupled Boussinesq profile is constructed here.

## 10. Modified SQG at `(β, α) = (3/2, 5/8)`

The structural assumptions are `u ∼ Λ^{β-1} θ` and dissipation `(−Δ)^α` in dimension 2. With `y = x τ^{-μ}`, `θ = τ^{-p_θ} Θ`, and `u = τ^{-p_u} U`, the symbol `|ξ|^{β-1}` contributes `μ(β - 1)` to the velocity exponent, so `p_u = p_θ + μ(β - 1)`. Balancing the time derivative with dissipation gives `μ = 1/(2α)`. Balancing it with advection gives `p_u = 1 - μ`. Therefore

```
μ = 4/5,  p_u = 1/5,  p_θ = 1 - β μ = -1/5,
r_u = p_u/μ = 1/4,  r_θ = p_θ/μ = -1/4.
```

The identity `r_u = 2α - 1` shows that `β` cancels from the velocity degree. The physical scalar is `τ^{-p_θ} = τ^{1/5}`, which tends to 0. The gradient scales as `τ^{-(p_θ+μ)} = τ^{-3/5}`, which blows up. The similarity profile of a homogeneous solution of `p_θ Θ + μ y·∇Θ = 0` grows as `|y|^{1/4}`.

On `L2(|y|^{2w} dy)` in dimension 2 the dilation generator `∂_s = -p_θ - μ y·∇` has real part

```
λ(w) = -p_θ + μ(1 + w) = (4/5)(w + 5/4).
```

The two expressions agree as rational polynomials in `w`: both equal `1 + (4/5) w`. Hence `λ(w) < 0` if and only if `w < -5/4`, and `λ(-5/4) = 0`. At `w = -3/2`, `λ = -1/5`. At `w = -10^6`, `λ = -799999`, which is finite.

The same threshold is the integrability threshold of `|y|^{1/4}`. The radial integrand has exponent `2·(1/4) + 2w + 1 = 2w + 3/2`, which is less than `-1` if and only if `w < -5/4`.

### No-go for compact monodromy

The Mellin picture realizes the generator as multiplication by `λ(w) + i μ ξ` on `L2(R_ξ)`. The exponential of `s` times that symbol has modulus `e^{s λ(w)}` for every real frequency `ξ`. The spectrum of the semigroup therefore contains the circle of that radius.

A circle of radius `e^{s λ}` is `{0}` only if `λ = -∞`. Every finite weight, including every weight that puts `|y|^{1/4}` into the space, gives a finite `λ`. The monodromy is not compact on any polynomially weighted `L2` space, nor on `H^k_w` for finite `k`: on a homogeneous summand of degree `n` the Euler operator acts by multiplication by `n`, and `n - w` remains finite. Sobolev regularity shifts the real part by a finite amount and leaves the line in the Mellin dual variable.

Consequences, by the sign of `λ`:

| weight | profile in `L2_w` | essential circle |
|---|---|---|
| `w > -5/4` | no | radius `e^{s λ}` with `λ > 0` |
| `w = -5/4` | logarithmic divergence | unit circle |
| `w < -5/4` | yes | radius `e^{s λ}` with `λ < 0` |

For `w < -5/4` the essential spectrum is stable and still a circle. At `w = -3/2` the log-radius per unit similarity time equals `-1/5`. The probe encloses `exp(-1/5)` between two positive rationals strictly less than 1. Essential stability is not compactness.

The same no-go applies to the magnetic dilation of section 3, with the threshold `w = -1/2` and `λ(w) = (1/2)(w + 1/2)` in place of `w = -5/4`.

### The singular weight is not a 2D energy space

Set `g = |y|^w f`. In every dimension,

```
∫ (-Δf) |y|^{2w} f = ∫ |∇g|^2 - w^2 ∫ |y|^{-2} g^2.
```

The dimension terms cancel. The probe checks the cancellation for `d = 2` and `d = 3`. In two dimensions the best constant in `∫ |∇g|^2 ≥ C ∫ |g|^2/|y|^2` is `C = 0`.

A radial log-plateau makes that constant visible. In the coordinate `t = log r`, the function rises from 0 to 1 on an interval of length 1, stays at 1 for length `2N - 2`, and falls back to 0 on an interval of length 1. Then `∫ (∂_t g)^2 dt = 2` and `∫ g^2 dt = 2N - 4/3`.

The factor `2π` cancels, so the Rayleigh quotient is `2/(2N - 4/3)` and tends to 0. At `w = -5/4` and `N = 2` the form equals `2π` times `-13/6`. A unit ramp, a plateau of length 10, and a unit ramp, with coefficient `w^2 = 1`, give

```
∫ |∇g|^2 - ∫ g^2/|y|^2 = -52π/3.
```

For every `w ≠ 0` a longer plateau sends the form to `-∞`, so `-Δ` is not bounded below on `L2(|y|^{2w} dy)`. The sign `λ(w) < 0` does not repair that form.

### Smooth weight

The weight that stays smooth at the origin is `<y>^{2w} = (1 + |y|^2)^w`, with `g = <y>^w f`. Conjugation gives

```
∫ (-Δf) <y>^{2w} f = ∫ |∇g|^2 - ∫ w^2 |y|^2 / (1 + |y|^2)^2  g^2.
```

With `u = |y|^2`, the potential factor is `u/(1+u)^2`, and

```
1/4 - u/(1+u)^2 = (1 - u)^2 / (4 (1+u)^2) ≥ 0.
```

The potential is at most `w^2/4`. The local Dirichlet form is bounded below by `-(w^2/4) ||g||^2` for every real `w`. On the unit disk, `w = -2` and `g = (1 - r^2)^2` give both sides equal to `π (403/3 - 192 log 2)`.

At infinity `<y>` and `|y|` are equivalent, so the dilation abscissa is still `λ(w) = 1 + (4/5) w`. It is negative exactly for `w < -5/4`. At `w = -3/2`, `λ = -1/5`. On `|y| ≥ 6` one has `u ≥ 36`, so the potential is at most `(9/4)/36 = 1/16`, and `1/16 < 1/5`. The dilation gap absorbs that tail. At `w = -5/4` the gap is 0.

The critical profile `|y|^{1/4}` is still not square-integrable against `<y>^{-5/2}`. On each annulus `N ≤ |y|^2 ≤ 2N` with `N ≥ 3`, the smooth density is at least half the critical singular density: `(3/4)^5 ≥ 1/16`, hence `(3/4)^{5/4} ≥ 1/2`, and `u/(1+u)` is at least `3/4` on that annulus. For `w < -5/4` the smooth weight is at most `|y|^{2w}` and the singular tail converges, so the smooth tail converges.

The dissipation in the modified SQG equation is `(-Δ)^{5/8}`, not `-Δ`. The commutator `[<y>^w, (-Δ)^{5/8}]` is open. The bound for the local Laplacian does not close that term. For every finite `w` the dilation monodromy is still the circle of radius `e^{s λ(w)}`.

## 11. Probe certificate

`mhd_glide_dynamo_probe.py`, version 4.

- file sha256 `bc804a6a5e75e5581707c0853b12239ae5a9768f114a8873bdfc6d36817f85ee`
- stdout sha256 `d96c7be5786a8ff7246ceea620265f75a6c5ffb3983ec0396a29fdae5d69e540`
- modes `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, identical stdout, exit 0
- AST count of bare `assert` is 0
- the script imports `fractions` and `sys` only
- mode 19 squares a 30-term series for `-725/1024` nine times. The 363-term series overlaps it. The upper bound is at most `2^{-522}`
- no iteration count enters `η_c` or `Pm_c`

Selected enclosures from that stdout, 30 terms:

| name | argument | lower bound | upper bound |
|---|---|---|---|
| ideal unit time | -1/2 | `8686799230236728904467545008226959360000000/14322110665192794727131366639059455956649921` | `431534984115088370813092151427072000000/711480907361788113618051000450047489153` |
| SQG at `w=-3/2` | -1/5 | `7608708070791777787728515625000000000000000000000000000/9293297023700622141707386685049849495038478533737370551` | `823453254414694565771484375000000000000000000000000/1005768076158075989362271286260806222406761746075473` |
| Boussinesq `L2` | -3/4 | `101796776708503553837517056736829112320000000/215503777983018757238949907909874661077033899` | `228351683289441265987346408264433664000000/483420517317279384597408294012705851136859` |

## 12. Boundaries

- The discrete magnetic spectrum of the certified profile is not computed.
- The sheet omits `y·∇`. Its abscissa and the weighted essential line of section 3 are different operators. The sheet is a comparison model. Its abscissa is a bound for that model alone.
- The sheet velocity fails `R*` equivariance. The glide datum used here is the character `-1` on mode 19.
- `Pm_c = inf` for the sheet and for the pure-rotation mode means the set of growing finite Prandtl numbers is empty. The contrast value `Pm_c = 4` belongs to the symmetric `2×2` only.
- Ideal sheet growth is logarithmic. Resistive sheet decay is the bound `α ≤ -1/2 - η(m^2+ℓ^2)`, which is an upper bound on the real part.
- Lorentz back-reaction is quadratic at `B = 0`. A nonlinear instability remains open.
- Boussinesq transport by the profile remains open. The even scalar is obstructed. The dilation bound gives `p_eff = 3/4`.
- The singular weight `|y|^{2w}` makes `-Δ` unbounded below in two dimensions for every `w ≠ 0`. The plateau of length 10 gives `-52π/3` at `w^2 = 1`. The local energy identity is proved on the smooth weight `<y>^{2w}`.
- The three-dimensional Hardy constant on the magnetic line is `1/4`. That line is not the two-dimensional unbounded form.
- The commutator of `<y>^w` with `(-Δ)^{5/8}` is open. A bound for `-Δ` does not close the modified SQG dissipation.
- Polynomial weights do not make the dilation monodromy compact for the modified SQG scalar or for the coupled magnetic weight. Every finite weight leaves a circle of finite radius.
