# Finite-thickness limits for cracked LLZO and LPSCl separators

## Verdicts

| Question from the audit | Verdict | Result |
|:--|:--|:--|
| Thickness penalty | **VERIFIED** | Φ tabulated for a/h from 0.005 to 0.5; matches published strip factors to 2.4 × 10⁻⁵ |
| Every depth, not sampled depths | **VERIFIED** in the model | 40 designs hold K ≤ 0.9 K_Ic at every depth from 0 to 20 µm |
| 10 mA/cm² at 0.1 mm, skins on both faces | **OBSTRUCTION** for bare LLZO and both LPSCl cases | Ceilings 8.36, 1.31 and 4.61 mA/cm² |
| Best current at 50 µm, skins on both faces | **PARTIAL** | Large gap between design and ceiling, for example 2.69 to 4.35 for bare LLZO |
| When a pulse beats DC | **VERIFIED** for the stated limits, **PARTIAL** for real cells | Exact sign condition, closed small-signal rule, critical periods |
| Stripping overshoot | **PARTIAL** | One empirical factor explains both points; its cause is not identified |

VERIFIED means verified as mathematics for the stated model. Material constants, the flaw population and the residual stresses are assumptions, and nothing here was measured.

## 1. Thickness penalty

The kernel solves the edge-crack integral equation in a strip of thickness h. `Free` means both faces are traction free and the plate may bend. `Flat` means the far face is pressed flat without friction.

| a/h | Free, uniform load | Flat, uniform load | Free, LLZO load | Free, LPSCl load |
|--:|--:|--:|--:|--:|
| 0.005 | 1.0002 | 1.0000 | 1.0002 | 1.0002 |
| 0.05 | 1.0164 | 0.9986 | 1.0152 | 1.0162 |
| 0.10 | 1.0603 | 0.9958 | 1.0532 | 1.0594 |
| 0.20 | 1.2192 | 0.9913 | 1.1797 | 1.2124 |
| 0.30 | 1.4800 | 0.9942 | 1.3743 | 1.4582 |
| 0.40 | 1.8826 | 1.0094 | 1.6618 | 1.8300 |
| 0.50 | 2.5185 | 1.0426 | 2.1017 | 2.4068 |

The load columns use the pressure profile at 5 mA/cm², 20 °C, bare surface and h = 0.1 mm. A 20 µm flaw sits at a/h = 0.4, 0.2 and 0.1 for h = 50, 100 and 200 µm, so the uniform-load penalty is +88.3%, +21.9% and +6.0%. The middle value reproduces the audit.

Without any skin, a 20 µm flaw reaches full toughness at these currents (mA/cm²):

| Bare surface | 50 µm | 100 µm | 200 µm | Half-plane |
|:--|--:|--:|--:|--:|
| LLZO, free / flat | 1.34 / 2.40 | 2.02 / 2.44 | 2.30 / 2.43 | 2.42 |
| LPSCl, free / flat | 0.200 / 0.397 | 0.324 / 0.405 | 0.377 / 0.403 | 0.401 |

Checks: the a/h → 0 limit gives 1.1215. Tension and bending factors at a/h = 0.25, 0.35, 0.4 and 0.5 agree with Table C.2 of Joseph and Erdogan, NASA CR-178328 (1987). Expansions of degree 14, 18 and 20 in the same code differ by at most 2 × 10⁻⁶. The weight function comes from the derivative of the crack opening; its load integrals agree with direct solutions to 1.7 × 10⁻⁶.

## 2. Skins certified at every depth

Loads use a pressure at the crack mouth and a linear gradient along the crack, plus the stack pressure that stripping needs. The verifier encloses K on adaptive depth intervals with a mean-value bound in rational arithmetic. Loads are enlarged and shielding reduced by 3 × 10⁻⁴ for kernel error.

The core-tension cap keeps a centred or off-centre buried crack at or below 0.9 K_Ic. The crack is 20 µm long, or 10 µm in the 50 µm plate, where the core is only that thick. At h = 0.1 mm the cap is 150.7 MPa in LLZO and 34.7 MPa in LPSCl. This replaces the audited 1.5 µm crack that sat at 0.22938 against 0.23 MPa√m.

Certified current, then ceiling, in mA/cm²:

| Skin layout | h | LLZO bare | LLZO contact | LPSCl bare | LPSCl contact |
|:--|--:|--:|--:|--:|--:|
| Both faces | 50 µm | 2.69 / 4.35 | 3.57 / 5.78 | 0.40 / 0.66 | 1.25 / 2.18 |
| Both faces | 100 µm | 8.19 / 8.36 | 10.78 / 10.99 | 1.27 / 1.31 | 4.49 / 4.61 |
| Both faces | 200 µm | 19.76 / 19.97 | 25.26 / 25.51 | 3.07 / 3.11 | 11.28 / 11.40 |
| Both faces, held flat | 100 µm | 8.77 / 8.89 | 11.52 / 11.68 | 1.37 / 1.39 | 4.85 / 4.91 |
| One face, held flat | 50 µm | 6.71 / 6.82 | 8.82 / 8.98 | 1.04 / 1.06 | 3.62 / 3.67 |
| One face, held flat | 100 µm | 13.82 / 13.97 | 17.96 / 18.15 | 2.16 / 2.18 | 7.86 / 7.94 |
| One face, held flat | 200 µm | 29.75 / 30.06 | 36.93 / 37.29 | 4.56 / 4.61 | 16.76 / 16.92 |

Designs are rounded down and ceilings up. `Contact` is 1 Ω cm² at 25 °C.

### Why 10 mA/cm² is out of reach

Take any depth-dependent stress profile that balances across the half-plate and nowhere pulls harder than the cap T. Weight the crack depths by μ(a) ≥ 0 so that the weighted kernel is at most S at every position. Then

`∫ μ(a) K_load(a) da ≤ 0.9 K_Ic ∫ μ da + S·T·h/2`

must hold if every depth is safe. The left side grows with current. At the ceiling it exceeds the right side, so some flaw of at most 20 µm fails, whatever the profile. The verifier checks S at every position and both sides with outward rounding.

For skins on both faces, dropping the 10% margin and all stack pressure still leaves bare LLZO at 9.85, bare LPSCl at 1.67 and LPSCl with the contact at 6.39. In the one-sided LPSCl contact case that relaxation gives 10.31, so 10 is excluded only with the margin and stack pressure included.

### What these designs do not provide

- **Depth reserve.** In the abrupt 0.1 mm designs a flaw 5 to 20 nm deeper than 20 µm exceeds full toughness. A 5 µm fade gives 0.7 to 1.1 µm of reserve. Both-face currents then drop to 6.45, 8.37, 1.04 and 3.56.
- **Easy manufacture.** Peak compression at 0.1 mm is 446 to 797 MPa in LLZO and 70 to 136 MPa in LPSCl. No process was assessed.
- **Free edges.** One-sided skins need the stack to hold the plate flat. Within roughly 50 to 400 µm of an edge it cannot. In the 50 µm bare LLZO case the pull on the far face is 16.4 MPa against a 16.5 MPa stack.
- **Proof of the kernel allowance.** The 3 × 10⁻⁴ figure rests on comparisons, not a proven discretisation bound. The buried-crack factors are also numerical.

## 3. Pulse or DC

**Linear kinetics.** In a one-mode crack whose influx is affine in current, the periodic peak is never below the DC level, for any period and any increasing drain law. The field solver returns a ratio of 1 in all 24 linear runs.

**Exact sign.** In the fast limit the pressure settles below its DC level Y if and only if

`mean of influx(x_i, Y) < influx(mean x, Y)`.

This is a Jensen gap in the applied current. The creep law drops out of the sign.

**Small-signal boundary.** For duty D, off/mean current ratio r and ohmic-to-kinetic ratio ζ, a blocked crack gains when

`((1+ζ)³-1)(1-r)(1-2D)/D < 3`, or `ζ < (1 + 3D/((1-r)(1-2D)))^(1/3) - 1` for D < 1/2.

At D = 0.1 and r = -0.5 the boundary is ζ = 0.077. A 10 µm LPSCl flaw has ζ = 0.049 and gains. LLZO has ζ = 0.609 and loses. That is why the audit saw a gain in one material and losses in the other. The rule gives the right sign in 24 of 24 field calculations, though the derivation covers only small currents and blocked cracks.

**Period.** Storage lets pressure rise during the on-phase, which sets a longest useful period. For a one-mode crack at 0.9 of its blocked pressure, with period in relaxation times:

| Wave | n = 1 | n = 3 | n = 6.6 | n = 10 |
|:--|--:|--:|--:|--:|
| D = 0.1, r = -0.5 | 0.0511 | 0.0433 | 0.0345 | 0.0292 |
| D = 0.1, r = 0 | 0.0378 | 0.0318 | 0.0249 | 0.0207 |
| D = 0.5, r = -1 | 0.0169 | 0.0142 | 0.0110 | 0.0091 |
| D = 0.9, r = -5 | 0.0277 | 0.0232 | 0.0180 | 0.0149 |

The verifier encloses both phase times of these orbits; the worst mismatch is 1.8 × 10⁻⁴. The whole-crack LPSCl solver puts the first boundary at 0.212 s. Its four boundaries correspond to relaxation times of 4.6 to 6.1 s, so one mode is only a rough guide to a real crack.

**Size of the gain.** At D = 0.1 and r = -0.5, LPSCl at 0.75 mA/cm² gains 3.7% in K in the fast limit and 5.7% in current. At 0.1 s the gain is 2.0% on the coarse grid and 1.6% on the finer one, against 1.54% in the audit. The best LLZO wave tested, D = 0.95 and r = -10, gains 9.2% in K and 12.7% in current while moving twice the stored charge.

With no ohmic drop, no waveform can lower the blocked pressure by more than `1 - atanh(x/(1+ρx))/asinh(x)`. Here x is the mean current over twice the exchange current and ρ the charge moved over charge stored. For LPSCl at 0.75 mA/cm² this is 6.6% at ρ = 1 and 12.5% at ρ = 2.

Fatigue, voids formed in the reverse phase and mass transport in the electrodes are absent. The period results are floating-point calculations with visible grid dependence.

## 4. Stripping overshoot

| Stack | Calculated | Measured | Overshoot | Factor needed |
|--:|--:|--:|--:|--:|
| 3 MPa | 0.303 | 0.2 | +51.4% | 0.660 |
| 7 MPa | 1.462 | 1.0 | +46.2% | 0.684 |

- **It is a scale error.** The pressure exponent is 1.858 in the model and 1.899 in the data. A factor fitted at 3 MPa predicts 0.965 at 7 MPa. Rounding in the data alone allows any common factor from 0.650 to 0.718.
- **Creep is not the lever.** Creep closure supplies 0.12% and 2.4% of the calculated current. Diffusion to dislocation sinks supplies the rest.
- **Contact loss fits only if it is constant.** A contact fraction near 0.67 works. Contact area growing in proportion to pressure would raise the exponent to 2.86.
- **A fixed series resistance does not fit.** It would have to limit at 0.59 mA/cm² at 3 MPa and 3.17 at 7 MPa.
- **More bulk diffusion makes it worse.** Adding the second lithium diffusion term lowers the factors to 0.511 and 0.532.

A lower diffusivity, a larger dislocation coefficient and a constant contact fraction all rescale the current almost identically, so two points cannot separate them. The factor 0.660 is **empirical**. The designs include it, which raises the stack for 5 mA/cm² from 13.5 to 15.2 MPa and for 10 mA/cm² from 16.4 to 18.1 MPa. Those values extrapolate well beyond the 7 MPa data.

## 5. Evidence

| Item | Result |
|:--|:--|
| Exact verifier | 40 designs, 7,342 depth intervals, 15 upper-bound weights, 19 critical orbits |
| Tampered inputs | 18 of 18 rejected, each by the intended check |
| Interpreter modes | `-I -B`, `-I -O -B` and `-I -B -W error` exit 0 with identical receipts |
| Lean | 14 theorems; replay status in `lean_replay.txt` |

Lean covers the abstract statements: monotonicity in the kernel, the mean-value envelope, the weighted ceiling as a finite sum, and the pulse split. It does not cover the tables, the fracture model or the continuous integral form of the ceiling.

**Correction made while checking.** The first certificate file allowed too little for kernel error in the 200 µm designs, and the verifier rejected them. The solver now scales that allowance with the actual load. Thirteen of 40 currents fell, by at most 0.06%. The ceilings and all other results are unchanged.
