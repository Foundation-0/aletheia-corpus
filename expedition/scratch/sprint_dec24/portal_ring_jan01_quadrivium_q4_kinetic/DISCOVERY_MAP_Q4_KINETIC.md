# DISCOVERY_MAP_Q4_KINETIC

Phase-1 only (`LPI-479`). Adversarial falsification, independent Python, this map. No Lean, no R4 engine, no PR, no apros. Scripts under `skeptic/` do not import peer labs. Exact claims use `Fraction`. Float clocks use stdlib `math` (NumPy is not installed in this interpreter). Peer code was read only to identify the protocol being attacked.

Sign convention, fixed once: deferent radius 1, perigee on `+x`, observer at `(+α e, 0)`, equant at `(−β e, 0)`. `M = arg(e^{iψ} + β e)`, `θ = arg(e^{iψ} − α e)`. Residuals below say which angle is subtracted. The `1276′` print is excluded from every Mars figure.

## Verdicts

| Item | Verdict |
|---|---|
| α=5/4 cancels the Kepler `e²` term; `e³` is a sharp two-harmonic wall | `ESCALATE_TO_PROVER` |
| Equant / Möbius / loxodrome clock beats YaRN on long uniform index | `HOLD_NO_PR` |
| Caustic-burst top-1 as evidence of that long-context gain | `N0` (phenomenon real, inference false) |
| Takebe `3.527e8×` on `∫_0^1 √(1−x²) dx` as a quadrature breakthrough | `N0` |
| Geometric Taylor majorant of `u√(2−u²)` vs the degree-0 polar cell | `ESCALATE_TO_PROVER` |
| Literal `x=1−u²` as a dynamic mesh for a moving caustic or a shock | `HOLD_NO_PR` |
| Arcsinh Radon–Nikodym chart, and Burgers in the characteristic coordinate, under those names | `RE_ENTER_PORTAL` |
| `r_4(5^k)=2(5^{k+1}−1)` as a new shell theorem | `N0` |
| Hurwitz-shell snap as an `SO(3)` integrator | `HOLD_NO_PR` |
| One-step Cayley `R(u)∈SO(3,ℚ)` with `RᵀR=I`, `det=1`, no angular floor | `ESCALATE_TO_PROVER` (pair it with the `O(T)` bit bound) |
| One kinetic operator in `PSL(2)` covering equant, Tupu, and Cayley | `N0` |

## V1 — Equant series

Engine: `skeptic/v1_equant_series.py`, re-read this session. Family `β=2−α`.

Through `O(e²)`, exact:

`θ − M = 2 e sin M + α e² sin 2M + O(e³)`.

`α=5/4` is the unique value that copies Kepler’s `e²` coefficient `5/4`. Ptolemy `α=β=1` leaves the `e²` gap `(1/4) e² sin 2M`.

`e³` residual `θ − ν`, from the same engine, family `β=2−α`, fit on `α=0,1/4,…,2` and exact on that grid:

- `sin M`: `(5/4) − 3α + (5/4) α²`
- `sin 3M`: `−17/12 + α + (1/4) α²`

At `α=5/4` this is `(−35/64) sin M + (43/192) sin 3M`. Equivalently `ν − θ` carries `+35/64` and `−43/192`. Neon’s `e^5` `sin M` polynomial at `α=5/4` equals the engine coefficient `4563/8192`.

Each quadratic has positive discriminant (`11/4` and `29/12`) and the roots differ (`(6±√11)/5` against `(−6±√87)/3`). No single `α` kills both `e³` harmonics. `ESCALATE_TO_PROVER` is this identity plus the no-common-root statement, not a claim that the equant equals Kepler through `e³`.

Numeric geometry, `e=0.0934`, 1440-point grid:

| Clock | max `|ν−θ|` |
|---|---|
| `α=1` | `8.9608′` at `M=0.7832` |
| `α=5/4` | `2.1522′` at `M=4.8367` |
| bare `(1/4)e²` | `7.497′` |

At `e=0.09282`, `max|4 e sin M| = 1276.37′`. That is the apogee/perihelion sign clash. It is not a Martian residual.

SOP-27. T1: the `8.96′` slogan mixes three different numbers (`7.497′`, `8.9608′`, `2.1522′`); the series separates them. T2: Kepler `E→ν` is the Möbius map `tan(ν/2)=√((1+e)/(1−e)) tan(E/2)`; the circular equant `M→θ` is not that map. T3: nothing left to quotient — the one-parameter family is already the classical vicarious line `α+β=2`. T4: two independent Fourier channels at `e³`, one free parameter.

## V1 — Clocks against YaRN / NTK

Burst protocol (reimplemented, not imported): 160 older events at spacing 6, gap 40, 32 recent events at spacing 0.04, query = last event, phase noise `0.05` rad/channel, dim 128, base 10000, calibration length 512, `e=0.55`. YaRN/NTK scored at scale 4. Noise law here is `random.Random.gauss` with seeds `9155+i`, forty seeds, one angle field shared across clocks. It is not bit-identical to NumPy `Generator`. Noiseless margins are deterministic and match the published JSON to 6 figures.

Noiseless older margin: RoPE `0.264583`, NTK-s4 `0.229437`, YaRN-s4 `0.239426`, loxo `0.185830`, Möbius `0.148579`, bisected `0.119938`, equant `0.112634`.

Boundary stretch `g′(0)` on the lag: RoPE, NTK-s4, and YaRN-s4 are `1` exactly. Loxo `2.485`, Möbius `1.724`, bisected `2.764`, equant `3.690`.

Forty-seed recent top-1, this RNG: equant `1.000` (std `0`), bisected `0.973`, loxo `0.946`, Möbius `0.830`, RoPE `0.580`, YaRN-s4 `0.580`, NTK-s4 `0.558`. Published NumPy means (`0.9969`, `0.9656`, `0.9437`, `0.8367`, `0.5969`, `0.5828`, `0.5563`) sit inside this sampling noise. Older spacing 6 is top-1 `1` on every monotone clock in the noiseless table.

Controls that are not Kepler clocks: pure dilation `g = L0 atan(λ ℓ/L0)/atan(λ)`. `λ=8` stretch `5.531`, recent top-1 `1.000`, older noiseless margin `0.0674`. `λ=20` stretch `13.15`, recent top-1 `1.000`, older margin `0.0370`. The burst score is monotone in `g′(0)`. `α=5/4` is a mild member of that family. YaRN does not change the fastest channel’s lag derivative, so it ties RoPE on a sub-radian burst.

T1: the burst piles the query on top of events spaced `0.04` under a fastest frequency of 1 rad per unit time. Any head-compressing reparametrization wins it. T2: uniform-index retrieval is a different metric; the equant bench itself ranks YaRN above the equant there (content-hit at `16×`, dim 128: YaRN `0.654`, NTK `0.525`, equant `0.271`, RoPE `0.137`). T3: retargeting the equant at the test length does not create YaRN’s per-frequency ramp. T4: an endpoint-matched scalar warp preserves `ω_min (ψ_L − ψ_0)`, so the lowest channel still accumulates phase proportional to the length ratio. YaRN’s low-frequency rescale is the degree of freedom that warp does not have.

`HOLD_NO_PR` on replacing YaRN. `N0` on reading the burst as that replacement.

## V2 — Static Tupu, then the polar cell

Quarter-circle `∫_0^1 √(1−x²) dx = π/4`, trapezoid `N=4,8,16,32,64`, Takebe `4^k` corner (`skeptic/v2_tupu_dynamic.py`, rerun this session):

| Chart | absolute error |
|---|---|
| uniform | `1.899182e-4` |
| `x=1−u²`, weight `2 u² √(2−u²)` | `5.384582e-13` |
| `x=cos θ`, integrand `sin²θ` | `1.110223e-16` |

Ratio uniform/Tupu `3.527074e8`. Cosine/Tupu `2.062e-4`: the cosine chart is about `4.85×10³` tighter than Tupu. One-sided `x=1−u²` on the full semicircle, `u∈[0,√2]`, stalls at `1.525e-3` against `π/2`. The `3.53×10⁸` factor is the gap from a uniform trapezoid to one smoothed chart. It is `N0` as a discovery of a new rate. The weighted integrand is analytic on `[0,1]`; that part is true.

Polar cell, the production comparison that is actually degree 0 against a Taylor tail. Constant enclosure radius of `√(1−x²)` on `[1−10^{-4}, 1]` is `√(2h−h²)/2 = 7.070891e-3`. Pullback `Q(u)=u√(2−u²)`, `u∈[0,10^{-2}]`. All omitted binomial terms for `k≥1` have one sign, so the tail is majorized by `|C(1/2, K+1)| t^{K+1}/(1−t)` times `δ √2` with an 80-bit rational upper square root (`skeptic/v4_open_claims.py`):

| Bound | value | against the constant radius |
|---|---|---|
| deg 3, `order_k=1` | `4.419638e-12` | `1.600×10⁹` |
| deg 7, `order_k=3` | `3.452842e-21` | `2.048×10¹⁸` |
| deg 11 on `u∈[0,1/4]` | `6.970481e-12` | — |

Sharp first omitted term at the endpoint is `4.419417e-12`, `3.452670e-21`, `6.752654e-12`. The printed `4.420e-12`, `3.453e-21`, `6.970e-12` are the geometric majorants, and they match. A float64 grid cannot see `10^{-21}`; the deg-7 float residual `3.5e-18` is rounding, not the tail.

Degree-matched attack in the original `x` coordinate, Chebyshev–Lobatto on the same cell: deg 3 error `1.376e-3`, deg 7 error `6.005e-4`. The branch point at `x=1` keeps a polynomial in `x` algebraic. The chart gain survives that swap. `ESCALATE_TO_PROVER` is the rational majorant and the enclosure comparison. It is a static bound. It does not license a CFL claim.

Cross-ratio, exact, points `(0, 1/4, 1/2, 1)`: `CR(u)=3/2`, `CR(1−u²)=5/4`, defect `−1/4`. Schwarzian `S[1−u²]=−3/(2u²)` (checked at `u=1/7`, value `−147/2`). `Φ′(0)=0`, so the chart leaves `Diff`. `S[tan]=2` by direct differentiation. `D(v)=(1−v²)²+v⁴ = 2(v²−1/2)²+1/2 ≥ 1/2`.

## V2 — Dynamic charts

Three kills from the caustic bench, rerun independently.

Takebe on the arcsinh pullback of `√((x−0.6)²+ε²)` over `[-1,1]`:

| `ε` | uniform | arcsinh + Takebe | dynamic quadratic |
|---|---|---|---|
| `0.1` | `7.701e-7` | `5.894e-10` | `7.721e-8` |
| `10^{-2}` | `1.063e-4` | `1.517e-7` | `5.123e-8` |
| `10^{-6}` | `1.529e-4` | `4.670e-4` | `6.118e-12` |

Takebe on arcsinh gets worse as the layer thins (`β−α` from `5.56` to `28.57`). The same arcsinh chart, Chebyshev–Lobatto degree 64, stays at `~10^{-14}` for `ε∈{10^{-1}, 10^{-3}, 10^{-6}}` (`x*=0.25`). The `4^k` finisher is the wrong tool once derivatives scale like `λ^k` with `λ~log(1/ε)`.

Quadratic diffusion reversal, degree 64 on `[-1,1]`, panels of degree 32, `x*=0.25`. Lobatto image gaps: uniform `Δx=1.2045e-3`, quadratic `Δx=4.3475e-6`, ratio squared `7.6764×10⁴`. Diffusive figure `(error ratio) / (Δx ratio)²`:

| `ε` | uniform `L∞` | quadratic `L∞` | arcsinh `L∞` | `κ(Φ′)` | diffusive figure |
|---|---|---|---|---|---|
| `0.1` | `7.675e-6` | `1.107e-9` | `1.14e-14` | `12.53` | `0.090` |
| `10^{-3}` | `7.039e-3` | `2.315e-6` | `1.09e-14` | `1.242×10³` | `0.040` |
| `10^{-6}` | `7.076e-3` | `1.734e-7` | `1.04e-14` | `1.210×10^6` | `0.532` |
| `0` (branch `√|x−x*|`) | `8.438e-2` | `2.96e-14` | — | `Φ′(x*)=0` | `~3.7×10^7` |

For every tested `ε>0` the spacing penalty eats the quadratic snapshot gain. The true square-root branch is the case where quadratic grading pays for itself, and there the chart is not a diffeomorphism.

Burgers `u_t+u u_x=0`, `u_0=−sin x`, characteristic `x=ξ−t sin ξ`, `ũ=−sin ξ`. Sampled on `2×10⁴` nodes:

| `t` | `max|u_x|` | `1/(1−t)` | `cond(Φ′)=(1+t)/(1−t)` | `∂_t ũ` |
|---|---|---|---|---|
| `0.9` | `10` | `10` | `19` | `0` |
| `0.999` | `1000` | `1000` | `1999` | `0` |

`cond(Φ′)=1999` is real and is not `max|u_x|`. The chain rule gives `max|u_x|=1/(1−t)`. On the characteristic chart the computational velocity is identically zero, so that march pays no CFL. A non-characteristic arcsinh width does pay a residual `v_ξ`. Calling the characteristic chart “Tupu `x=1−u²`” is the mislabel. `RE_ENTER_PORTAL` for arcsinh-on-a-tracked-smooth-cusp and for Lagrangian Burgers, with those names on the label. `HOLD_NO_PR` for dynamic quadratic Tupu.

Algebraic line, Chebyshev `L∞` on `[0,1]`, independent DCT. Analytic targets match the published table. Fractional target `(1+r²)^{−1/4}`:

| `N` | grid | `M`: `r/(r+1)` | `T`: `tan` | `MT`: `1−t=v²` | `TT`: `1−ζ=v²` |
|---|---|---|---|---|---|
| 16 | 4001 | NS `1.973e-7`, CLM `7.428e-7` | NS `2.776e-15`, CLM `1.277e-15` | quarter `2.759e-6` | quarter `3.701e-11` |
| 64 | 257 | quarter `1.420e-3` | quarter `1.780e-3` | `4.55e-15` | `4.22e-15` |
| 64 | 4001 | quarter `3.535e-3` | quarter `4.431e-3` | `4.66e-15` | `4.44e-15` |

The 257-grid reproduces the published fractional stalls `1.420e-3` and `1.780e-3`. A 4001-grid, which resolves the endpoint branch, raises those stalls. `MT` and `TT` stay at roundoff on both grids. Bare quadratic compactification of `(1+r²)^{−1/2}` is the chart that puts the branch back; `tan` removes it. For the quarter power, the second square root has to be composed at infinity. T2: the winning static chart is not a single formula named Tupu.

## V3 — Shell, snap, rational Cayley

`r_4(5^k)=2(5^{k+1}−1)`, Jacobi’s four-square count (divisors of `5^k` are never divisible by 4). Brute force match, `k=0..5`: `(N, r_4) = (1,8), (5,48), (25,248), (125,1248), (625,6248), (3125,31248)`. `N0`. Hemisphere sizes `r_4/2` at `k=1,2,3` are `24, 124, 624`.

Haar snap angle to that hemisphere, 400 samples, seed `20270101`:

| `k` | mean | median | max | min sample | angle to id | min pair |
|---|---|---|---|---|---|---|
| 1 | `0.796` | `0.799` | `1.552` | `0.108` | `0.927` | `1.287` |
| 2 | `0.432` | `0.436` | `0.763` | `0.039` | `0` | `0.568` |
| 3 | `0.267` | `0.271` | `0.533` | `0.044` | `0.360` | `0.253` |

Sphere pendulum `V=−s_z`, `h=0.02`, kick-drift-kick, `s_0=(1,0,0)`, `p_0` projected from `(0, 0.4, 0.15)`. Snapping position onto the `k=3` orbit of `e_z` (250 images) for 500 steps: `ΔE=+10.23`, max snap angle `0.276` rad.

Float integrators, geodesic axis `s×p`, Cayley parameter `−tan(θ/2)`:

| steps | method | `ΔE` | energy range | max `||s|−1|` |
|---|---|---|---|---|
| 2000 | f64 Rodrigues and f64 Cayley | `−5.149e-7` | `8.290e-5` | `2.22e-16` |
| 2000 | f32 Rodrigues, renorm | `−3.807e-6` | `8.79e-5` | `4.80e-8` |
| 2000 | f32 Cayley, renorm | `−3.281e-6` | `8.59e-5` | `4.83e-8` |
| 10000 | f64 Rodrigues and f64 Cayley | `−4.973e-5` | `8.290e-5` | `2.22e-16` |
| 10000 | f32 Rodrigues, bare | `−5.502e-5` | `8.88e-5` | `1.90e-6` |
| 10000 | f32 Cayley, bare | `−3.836e-5` | `9.55e-5` | `1.46e-6` |

Cayley in float64 reproduces Rodrigues. It does not explode once the half-angle parameter and the axis are right. The shell snap is an angular floor of tenths of a radian at practical `k`, and it dumps `O(10)` into the energy. `HOLD_NO_PR` on shell integration.

Exact Cayley `R(u)=((1−‖u‖²)I + 2uuᵀ + 2[u]_×)/(1+‖u‖²)` at `u=(1/5,1/7,1/11)`: `RᵀR−I = 0` and `det R = 1` in `Fraction`. At `u=(h/2, 0, 0)` with `h=1/1000`, `cos θ = 3999999/4000001`, so the rotation angle is the step `h`. There is no angular quantization floor. Denominator bits of a fixed rational step `w=(1/5,1/7,1/11)` under unreduced composition: `T=1,2,4,8,16 → 16, 31, 62, 123, 245`. Quaternion product by `(2,1,0,0)` (norm 5): component bits at `T=1,2,5,10,20,40` are `2, 3, 6, 12, 24, 47`. Both are linear in `T`. Cayley pole: `w=(2,0,0)` gives `1+‖w‖²=5`, so an RNS channel that includes the modulus 5 cannot host that step.

T1: float32 norm error `~10^{-6}` over `10^4` steps is not the shell error. T2: stereographic poles and Cayley poles are different charts of the same rotation; a modulus that divides a Cayley denominator is a chart accident. T3: `q∼−q` already halves `r_4`, and the count is still Jacobi’s. T4: unreduced rational iteration spends `O(T)` bits; snapping spends an angle `Θ(5^{−k/3})`. `ESCALATE_TO_PROVER` the one-step rational identity and the bit recurrence. Do not escalate a snap integrator.

## Cross-vector operator

Tested claim: equant clock, Tupu transport, and stereographic Cayley are one `PSL(2)` action.

What is Möbius:

- Kepler `E→ν` in the tan-half coordinate, cross-ratio defect 0, ratio `√((1+e)/(1−e))`.
- The scalar dilation `2 arctan(λ tan(t/2))`, which is the lag clock behind the burst, and which is not the circular equant `M→θ`.
- Cayley / stereographic `PSU(2)` on the Riemann sphere. One rational step stays in `SO(3,ℚ)`.

What is not Möbius:

- Circular equant `M→θ`. It matches the Kepler jet through `e²` at `α=5/4` and fails at `e³`.
- `Φ(u)=1−u²`. Exact defect `−1/4` on `(0,1/4,1/2,1)`, Schwarzian pole `−3/(2u²)`, critical point at `u=0`.

`x=1−u²` is a degree-2 ramified cover. Arcsinh uniformizes `w²=(x−x*)²+ε²` and stays inside `Diff` (`κ` finite: `12.5` at `ε=0.1`, `10⁶` at `ε=10^{-6}`). Those are different groupoids. A sentence that calls every reparametrization a Möbius map after a chart change is true of every local diffeomorphism and predicts none of the rates above. `N0` on the single operator.

The useful split, which the measurements already separate:

1. Projective lag warp (`PSL(2,ℝ)` dilation): buys boundary resolution, spends tail margin, loses uniform-index retrieval to a per-frequency NTK ramp.
2. Critical quadratic cover: buys a static branch-point enclosure and a true kink; loses explicit diffusion on every smoothed layer tested, because `Φ′=0` forces `Δx ~ 1/N⁴`.
3. Compact Cayley step (`PSU(2)`): exact at one rational step; unreduced iteration is a bit-growth problem; shell quantization is a different, coarser problem.

## Minimal counterexamples

- `e=0.09282`, `max|4e sin M|=1276.37′`, against Mars `8.9608′`.
- `α=5/4` leaves `(43/192) e³ sin 3M` in `θ−ν`.
- Zoom `λ=20` matches equant burst top-1 and cuts the older margin from `0.113` to `0.037`.
- Cosine substitution beats Tupu quadrature `4.85×10³` to 1 on the same integral.
- `Φ(u)=1−u²` on `(0,1/4,1/2,1)` moves cross-ratio by `−1/4`.
- `ε=10^{-6}`, arcsinh+Takebe error `4.670e-4` against spectral arcsinh `~10^{-14}`.
- `ε=0.1`, diffusive figure `0.090`: uniform Chebyshev is cheaper than quadratic grading.
- `t=0.999`: `cond(Φ′)=1999`, `max|u_x|=1000`, Lagrangian residual `0`.
- `k=3` snap, 500 steps, `ΔE=+10.2` against float64 Cayley `ΔE=−5×10^{-7}` at 2000 steps.
- `w=(2,0,0)` Cayley denominator `5`.

## Scripts

- `skeptic/v1_equant_series.py` — series, Mars grid, Möbius controls.
- `skeptic/v1_rope_attack.py` — quartile kernel against YaRN (earlier pass of this map; margins in that script are clipped and are not cited).
- `skeptic/v2_tupu_dynamic.py` — Takebe baseline, cosine swap, Burgers γ-sweep.
- `skeptic/v3_so3_shell.py` — `r_4`, snap, pendulum, bit growth.
- `skeptic/v4_open_claims.py` — cross-ratio, geometric majorant, charts, cusp, Cayley identity, `e³` polynomials.
- `skeptic/v4_burst_stdlib.py` — burst top-1 and the zoom controls.

Phase-1 wall held.
