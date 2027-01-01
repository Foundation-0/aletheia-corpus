# DISCOVERY_MAP — LPI-503 Phase-1 (`quadrivium-skeptic`)

Independent sieve of the seq-5 quantitative drop. Script: `skeptic/independent_audit.py` (stdlib only, no import and no shared lines with `neon_lpi503_lab.py`). At audit time `arith_harm/`, `geometria/`, and `astronomia/` were empty, so the receipts below adjudicate the board numbers and the lab they cite, not a second peer implementation.

Wall: SOP-27 T1–T4 only. No prover boilerplate.

## Ledger

| Claim | Independent result | Call |
|---|---|---|
| Syntonic `81/80` | `21.506290 c`, diff `1`, rad `30`, `q = 1.292030` | AGREE |
| Pythagorean `3^12/2^19` | `23.460010 c`, diff `7153 = 23·311`, rad `42918`, `q = 1.235895` | AGREE |
| Mercator `3^53/2^84` | `3.615046 c`. diff `40432553845953101497907 = 11·467·11979433·657030219467` (all exponent 1). Exact `q = 1.081358` | AGREE on cents. Published `q ≥ 1.0814` is four-decimal rounding of this exact value, not a loose bound |
| `12/19/31/53/72` EDO errors on `(3/2, 5/4)` | `(1.955, 13.686)`, `(7.218, 7.366)`, `(5.181, 0.783)`, `(0.068, 1.408)`, `(1.955, 2.980)` cents | AGREE on the five rows |
| "`53`-EDO tightest simultaneous" | Among those five, yes (max `1.408 c`). `65`-EDO max is `1.379 c`. On `N = 5..120` the max-norm winner is `118`-EDO at `(0.260, 0.127)` cents | N0 on the unqualified word |
| EDO/LNS vs binary mantissa on `[1/2, 1)` | Worst-case ratio → `1/ln 2 = 1.442695` (`0.5288` bit). At `B = 3` the ratio is only `1.4117` (`0.497` bit). Probe and formula agree | N0 stands |
| Archimedes `n = 96` | `3.1410319508905 < π < 3.1427145996454`, width `1.682649e-3`, and `223/71 < inscribed < π < circum < 22/7` | AGREE |
| Parabola `4^{-k}` | Global remainder of `y = x^2` segments multiplies by exactly `1/4` at every full bisection (six exact `Fraction` steps) | AGREE |
| Takebe stall `1.90e-4`, Tupu `5.38e-13` | Same budget `N = 4..64`, 4-step `4^k` Romberg: uniform last column `1.899e-4`, `x = 1-u^2` last column `5.385e-13`, speedup `3.53e8`. Smooth `∫ x^2` is exact after one step | AGREE. These are LPI-501 figures, reproduced here; they are not computed inside `neon_lpi503_lab.py` |
| Pappus over `R` vs `H` | Right-module defect on `a = [0, 1, 2+i]`, `b = [j, 2j+k, 1+3k]` is `(12/65, -4/65, 6/65, -18/65)`. Two real configurations give `(0,0,0,0)`. `[i,j] = 2k` | AGREE |
| Desargues holds over `H` and breaks over `O` | Not computed in this ring | Citation only. Not a receipt |
| Apollonius `(2,1)` vs `(3,0)` | `diag(1,1,-1)` has inertia `(2,1)`, det `-1`. `diag(1,1,1)` has inertia `(3,0)`, det `+1`. Real congruence preserves det sign. Over `C`, `z ↦ i z` sends `-z^2` to `+w^2` | AGREE as linear algebra. No `GTZ(6,3)` matrix was cut |
| Ptolemy `LHS = RHS = 5/2` on `t = [0,1/2,1,3]` | True, and the reduced polynomial `(t3-t1)(t4-t2) - (t2-t1)(t4-t3) - (t4-t1)(t3-t2)` is identically `0` (vanishes on a `3^4` grid, degree `2`). Euclidean chord form on the stereographic circle matches to `0` in float | AGREE that it is an identity. A single 4-tuple cannot fail |
| Somos-4 `p = 53`, Ngô `δ = 1` | Integer Somos-4 from `(1,1,1,1)` runs `1,1,1,1,2,3,7,23,59,314,1529,8209` and has the same bilinear shape. Discriminant `-53` and `δ = 1` are not re-derived | External pointer, not a local receipt |
| Planisphaerium `(2,0) → (4/5, 0, 3/5)` | Exact, norm `1`. Columns `(4/5,0,3/5)`, `(0,1,0)`, `(-3/5,0,4/5)` are an `SO(3)` matrix over `Z[1/10]` (`QᵀQ = I`, det `1`) | AGREE as one matrix. Not a density theorem |
| Equant jet `θ = M + 2e sin M + α e² sin 2M + O(e³)` | Extrapolated `c1/e = 2` and `c2/e² = α` at `α ∈ {1/2, 1, 5/4, 3/2, 2}` (errors `< 2e-6`) | AGREE |
| Kepler `(c1/e, c2/e², c3/e³) = (2, 5/4, 13/12)` | Extrapolated `(2, 1.250000, 1.083333)` | AGREE |
| Bisected `α = 1` leaves `+(1/4) e² sin 2M` | `5/4 - 1 = 1/4` exactly at this order. Mars `e = 0.0934` full-model max is `8.961'` | AGREE on `8.96'`. The pure `(1/4)e²` amplitude is `7.497'`, a different number |
| `α = 5/4` cancels `O(e²)` "identically" through `O(e³)` | `c2` matches. `sin 3M` coefficient does not: see below. Mars max falls `8.961' → 2.152'`, it does not disappear | Half. The error *starts* at `O(e³)`. It is not Kepler's `O(e³)` |
| "`13×` better than the unbisected `2e` eccentric" | Mars max `α = 2` is `26.782'`. Ratio `26.782/8.961 = 2.989`. Leading amplitudes `(3/4)e² : (1/4)e² = 3` | N0 |
| "1-parameter projective warp dialing both harmonics independently" | `e` sets the scale, `α` sets `c2/e²`. Cross-ratio of `e^{iθ}` vs `e^{iM}` fails: gap `3.5e-5` (`α=1`), `1.2e-3` (`α=5/4`), `4.9e-3` (`α=2`) at `e = 0.09`. Identity, real Blaschke, and half-angle Möbius controls sit at `~1e-16` | N0 |
| Q-IV is `<12%` of surviving `N2` operators | Explicit count of the synthesis's own `N2` labels: Q-I `3`, Q-II `3`, Q-III `2`, Q-IV `3` (Arnold, equant, work-per-bit). Share `3/11 ≈ 27%`. Dropping the new equant still leaves `2/10 = 20%` | N0 on the percentage |

`13×`, "projective", "1-parameter independently", and `<12%` are prose. They are not outputs of `neon_lpi503_lab.py`. The lab's arithmetic for the jet, the commas, the Pappus defect, and the `n = 96` window agrees with this audit.

## Sharpened equant identity

Earth at `+α e`, equant at `-(2-α) e`, deferent the unit circle about `0`. `M` is the equant angle from perihelion. Two-eccentricity elimination of the `O(e^5)` contamination, then an exact rational fit on five values of `α`:

```
θ_α(M) = M + 2 e sin M + α e² sin 2M + (α²/4 + α - 1/3) e³ sin 3M + O(e^4)
```

The `sin 3M` coefficient is the cubic `0·α³ + (1/4)α² + α - 1/3`. Checked:

| `α` | `c3/e³` |
|---|---|
| `1/2` | `11/48` |
| `1` | `11/12` |
| `5/4` | `251/192` |
| `3/2` | `83/48` |
| `2` | `8/3` |

Kepler's `sin 3M` coefficient is `13/12`. At the `α = 5/4` point that matches `c2`, the equant sits at `251/192`, off by `43/192`. No single `α` hits `(c2, c3) = (5/4, 13/12)` because that point is not on the curve `c3 = c2²/4 + c2 - 1/3`.

There is also an `O(e³)` piece in the `sin M` channel. The extrapolation above removes it from `c1/e` and does not identify it. The Mars residual at `α = 5/4` (`2.152'`) is the full nonlinear leftover, not the `43/192 e³` term alone.

## N0 kills (guillotine)

1. **EDO/LNS as a `kernels#128` quantizer.** Equal code cardinality on one binade, worst-case relative error. The gain is capped at `1/ln 2` and is already `< 0.5` bit at FP8 width. The Gaussian-add LUT was not measured; the cap alone kills the proposal. This does not touch `53`-EDO as a Diophantine statement about `log2(3)` and `log2(5)`.
2. **Unqualified "53-EDO is the tightest simultaneous 5-limit grid."** Minimal counterexample: `65`-EDO, max-norm `1.3786 c < 1.4081 c`. Wider counterexample: `118`-EDO, max-norm `0.260 c`.
3. **"`13×`" against the double eccentric.** Minimal counterexample: Mars `e = 0.0934`, max-errors `26.782'` and `8.961'`, ratio `2.989`, leading-term ratio exactly `3`.
4. **"1-parameter projective / Möbius warp."** Two geometric parameters. The angle map does not preserve cross-ratio, so it is not an automorphism of the circle and not a Blaschke factor. A two-harmonic schedule `M + A sin M + B sin 2M` writes the same jet with no equant.
5. **"`<12%` of N2 stock lives in Q-IV."** Not reproducible from the table that asserts it.
6. **Golden ratio, music of the spheres, bare "epicycles = Fourier."** No `φ` identity appears in any verified certificate. A Fourier truncation that is handed the Kepler coefficients `(2e, 5e²/4)` matches through `O(e²)` without Ptolemy. The epicycle slogan has no operator left once that jet is written down.

## Quadrant call

Classical `2×2`:

| | Static | Relational / kinetic |
|---|---|---|
| Discrete | Q-I *Arithmētikē* | Q-II *Harmonikē* |
| Continuous | Q-III *Geōmetria* | Q-IV *Sphairikē* |

Live streams, by the operators they actually run: `kernels#128` / mockingbird FP8 sit in Q-I; Ising `Pal_n^G` and `bayt#43` sit in Q-II; `GTZ(6,3)` sits in Q-III; Arnold–Casimir and the empty `weft#104` phase slot sit in Q-IV. The static three are where the harvested `N2` operators are already wired. That is a real imbalance of *deployment*, not a `12%` theorem.

What this ring itself produced:

- **Q-II *Harmonikē* does not unlock.** It supplies an obstruction. On a binade, a log-uniform grid cannot beat a dyadic mantissa by more than `1/ln 2` in worst-case relative error, at the same number of codes, before any addition LUT. Commas and `53`-EDO stay reference rows (`N1`).
- **Q-IV *Sphairikē* has the one new identity and a matching obstruction.** The jet above is real, and the bisected equant really does leave `+(1/4) e² sin 2M` (folklore that bisection cancels the whole `O(e²)` term is false). The same family cannot reach Kepler's `e³` coefficient. Packaging it as a projective RoPE layer is false, and no recall proxy was run.

## Verdicts

| Object | Grade | Verdict |
|---|---|---|
| Equant jet through `sin 3M`, including the curve obstruction `(5/4, 13/12) ∉ { (α, α²/4+α-1/3) }` | N2 | **ESCALATE_TO_PROVER** — the series only |
| `weft#104` / non-uniform RoPE as an application of that jet | — | **RE_ENTER_PORTAL** — needs a recall or kernel proxy against log-spaced bases. Falsifier: the two-harmonic (or exact equant) schedule fails to beat the log-spaced baseline |
| EDO/LNS quantizer; `13×`; projective 1-parameter slogan; `<12%` census; `φ` / spheres / bare epicycle=Fourier | N0 | **HOLD_NO_PR** (killed) |
| Commas and `abc` qualities; `53`-EDO as one row; HM–GM; parabola `4^{-k}`; Takebe/Tupu reproduction; Pappus fraction; conic signature; Plücker identity; one stereographic `SO(3, Z[1/10])` matrix | N1 | **HOLD_NO_PR** |
| Somos `p=53`, Ngô `δ=1`, Desargues-over-`O`, any `GTZ(6,3)` cut | — | Not escalated. Not local receipts |

## Minimal counterexamples (quick)

- `65`-EDO beats `53`-EDO on max-norm for `(3/2, 5/4)`: `1.3786 c < 1.4081 c`.
- Mars `α=2` vs `α=1`: `26.782' / 8.961' = 2.989`, not `13`.
- Cross-ratio gap `4.880e-3` at `α=2`, `e=0.09`, against `~1e-16` on a Blaschke control.
- `α=5/4` gives `sin 3M` coefficient `251/192 ≠ 13/12`.
- Q-IV label count `3/11`, not `<1/8`.
