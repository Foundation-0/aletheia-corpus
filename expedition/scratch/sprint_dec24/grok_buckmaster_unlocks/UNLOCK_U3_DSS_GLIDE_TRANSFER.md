# U-3 DSS glide transfer

Exact checks: `verify_dss_monodromy_u3.py` (`python3 -I -B`, `int` / `Fraction` only, `ALL_DSS_MONODROMY_U3_CHECKS_PASS`).

Sources read for the identities below: `NEON_BUCKMASTER_MONUMENTAL_PEEL.md`; `paper/finite-time-blow-up-navier-stokes.pdf` Appendices B and C (pdftotext); `lean/FractionalChallenge.lean:63-80`; `lean/Solution.lean:26-32`, `:287-289`, `:301-305`, `:319-322`; `Breakdown/Frac/SpaceExports.lean:209-211`; `Breakdown/Frac/TorusBlowupExports.lean:362-364`; `Breakdown/Frac/StRealize.lean:15`; `Breakdown/FracCert/Main.lean:476-478`; `Breakdown/FracCell/FinalChain.lean:1702-1706`; `nsorbit/weights/functions.py:73`, `weights/tail.py:110` and `:284`; `LIMITS.md` row 45 (`l_* = 78`, `m = 19`); `papers/cc_unforced_euler.pdf` §§1.1–1.6 and (1.14); `DeGregorioSpectralIndex` / `NEON_GCLM_SQG_DEEP.md`.

## Verdict

The glide is forced by `Ad_{R_*} J_3 = -J_3`. The beat set is the diamond. The integer `78` equals `4*19+2`, and that integer is the certificate's reduced level `l_*`, not a physical wavenumber and not a law for every `κ`.

Three scaling gates sit side by side. Velocity decay is `r_u = 2α - 1 > 0`, which is `α > 1/2`, and it does not depend on the Biot–Savart order. The `Ḣ^1` rate is `dilExp_d(α) = 1 - d/(4α)`, positive exactly when `α > d/4`. The Lions ceiling is `α < (d+2)/4`, which is the sign of the energy exponent `E`. Standard 2D SQG with `α ≤ 1/2` fails the velocity gate. Modified SQG `(β, α) = (3/2, 5/8)` passes that gate (`r_u = 1/4`) and has scalar cusp `p_θ = -1/5`, amplitude exponent `1/5`, gradient exponent `3/5`. The similarity scalar scales as `|y|^{1/4}` because `r_θ = -1/4`. No profile and no weighted scalar space were computed. The explicit spectrum below is the `D_1` glide Galerkin of that symbol, plus the De Gregorio glide count at the `math0#636` cutoff. The verifier's compact bit is the velocity predicate `r_u > 0`.

Unforced 3D Euler uses Craik–Criminale waves because `α = 0` supplies no heat kernel and the dissipation-time balance `2α q = 1` has no solution. Unforced 3D NS uses the DSS glide because the `R_*` glue reverses the swirl and the heat kernel makes the monodromy a contraction plus a compact operator. Neither hybrid is a theorem on the printed estimates.

## 1. Why the mirror forces a glide

`R_*` is the half-turn about `y_1`, the integer matrix `diag(1, -1, -1)`. On the axial generator

```text
J_3 = [[0, -1, 0], [1, 0, 0], [0, 0, 0]]
```

the verifier checks `R_* J_3 R_* = -J_3`. A single angular velocity `Ω ∂_φ` is invariant under this conjugation only if `Ω = 0`. The odd swirl that stretches the vortex is anti-invariant, so no element of `so(3)` co-rotates with `+Ω e_3` in `y_3 > 0` and with `-Ω e_3` in `y_3 < 0`.

The replacement is the glide `(R_{π/κ}, 1/2)`. Its order is exactly `2κ`: the first return to the identity on angle and on `θ` mod `1` is at `2κ` half-steps. For `κ = 19` that is `38` half-steps, angle `2π`, log-time advance `19 S̄`. Paper C.1 writes the half-step as

```text
W̄(s + S̄/2, y) = R_{π/19} W̄(s, R_{π/19}^{-1} y).
```

`FractionalChallenge.lean:63-72` is the other regime. `RotatingFractionalProfileExists` asks for one angular speed `a` and decay `(1+|y|)^(-(2α-1+j))`. The sorry tokens at lines 75 and 79 are still in that file. `Solution.lean:26-32` is a second pair of theorems, with the same hypotheses and the same conclusions, for every `1 < α < 5/4`. It calls `fracBreakdownOnSpace` (`Breakdown/Frac/SpaceExports.lean:209-211`) and `fracBreakdownOnTorus` (`Breakdown/Frac/TorusBlowupExports.lean:362-364`). Those calls leave the challenge tokens where they are. The profile hypothesis stays an input. `Solution.lean:287-289` obtains that profile from `FracCertificateHypothesis` through `fracCertificate_profile_proved` (`Breakdown/FracCert/Main.lean:476-478`). `Solution.lean:301-305` chains the hypothesis to both breakdowns on the same interval. `Solution.lean:319-322` specializes both conclusions to `501/500` under `CellSystemCondition`, through `fractional_breakdown_of_cell_system_proved` (`Breakdown/FracCell/FinalChain.lean:1702-1706`). The challenge copies at `FractionalCertificateChallenge.lean:335-337` and `FractionalCellSystemChallenge.lean:4445-4449` are still `sorry`. The steady rotating profile is the hyperdissipative route. It is the `1 < α < 5/4` statement, and it is separate from the `α = 1` glide certificate. The profile itself is not constructed in this workspace.

## 2. Lattice, diamond, and the integer 78

A scalar harmonic `exp(i(2π j_θ θ + j_φ φ))` is invariant under the half-step if and only if `κ` divides `j_φ` and `j_θ ≡ j_φ/κ (mod 2)`. The coordinates of paper (B.2) are then

```text
ι_1 = j_φ/κ,    ι_2 = (j_θ + ι_1)/2,    E_ι = exp(i[2π(2ι_2 - ι_1)θ + κ ι_1 φ]).
```

The half-step multiplies `E_ι` by `exp(2π i ι_2) = 1`. The code's pair `(n, l)` is `(ι_1, ι_2)`: the flip in `tail.py` is `(n, l) ↦ (-n, l-n)`, which is `ι ↦ ι^[`.

In the frame of the `+Ω` pattern the integer frequency, in units of `2π/S̄`, is `2 ι_2`. In the `-Ω` frame it is `-2(ι_1 - ι_2)`. Paper C.4's `4π ι_2/S̄` is that first integer times `2π/S̄`. The diamond radius is

```text
rad(ι) = max(|ι_2|, |ι_1 - ι_2|),
```

and `max(|f_+|, |f_-|) = 2 rad`. Outside `D_{j*}` this exceeds `4π j*/S̄`. The skew weights of (B.14) are supported on that complement. `R_*` preserves the radius.

`+` ray: `ι_2 = 0`. `-` ray: `ι_1 = ι_2`. Their product is `(ι_1^+ + ι_1^-, ι_1^-)`, whose radius is `max(|ι_1^+|, |ι_1^-|)`. The fundamentals `(1, 0)` and `(1, 1)` multiply to `(2, 1)`, still radius `1`. Every other harmonic in C.1 is such a product. That is why the unresolved set is a diamond and not a strip.

`LIMITS.md` row 45 and `leaf_setup.py` set `l_* = 78`. `4*19+2 = 78`, and `|D_78| = 157^2 = 24649`. The PDF does not print the formula `j* = 4κ+2`. The checker compares the **reduced** index to `78` (`tail.py:110`: `|l| ≤ levels[0]` and `|l-n| ≤ levels[0]`).

The same integer has a second, different meaning. The fourth azimuthal harmonic of a `κ`-fold wave has physical order `4κ = 76`. The charge test in `admissible_charge.py:125-127` uses `(k-1)^2` and `(k-2)^2`, the spin-1 and spin-2 shifts, and `76+2 = 78`. That `78` is a physical order. The reduced label `n = 78` has physical order `κ n = 1482`. Modes with physical order at most `78` have reduced `|n| ≤ 4`, and `|D_4| = 81`. Equating the two readings would replace `24649` modes by `81`. The verifier keeps both counts and does not identify them.

`functions.py:73` still requires `J == 1`. `tail.py:284` can read `top_block = levels[zone-1]`, and `admissible_charge.py:55-57` forces every cell to `top_block = levels[0]`. A forcing mode outside `D_{levels[0]}` keeps the full pairing in (B.20); the next sentence, which drops `M_skew`, does not apply.

## 3. Compact-monodromy / coercivity threshold

Balance `∂_t` against `(−Δ)^α` and against `u·∇`. Lengths scale by `(T-t)^q` with `q = 1/(2α)`, and the velocity amplitude scales by `(T-t)^{-p_u}` with `p_u = 1-q`. The profile that stays bounded at fixed `x ≠ 0` decays as `|U| ~ |y|^{-r_u}` with

```text
r_u = p_u/q = 2α - 1.
```

The Biot–Savart order cancels, so the same `r_u` holds for NS, MHD, Boussinesq, and `β`-SQG. `FractionalChallenge.lean:70` writes the same exponent `-(2α-1+j)`.

`d`-dimensional energy scales by `(T-t)^{E}`, `E = d q - 2 p_u`, and `E > 0` iff `α < (d+2)/4`. On `Ḣ^s` the free dilation has rate `(s - s_c)/(2α)`, `s_c = d/2 - r_u`. At `s = 1` that rate is `dilExp_d(α) = 1 - d/(4α)`, and it is positive iff `α > d/4`. Lean's `dilExponent` at `Breakdown/Frac/StRealize.lean:15` is the `d = 3` case, `1 - 3/(4α)`. For `d = 3` the identity `2 dilExp_3(α) + E = 1/α` is checked exactly. The three strict gates are `α > 1/2`, `α > d/4`, and `α < (d+2)/4`.

| Target | `(α, β)` | `r_u` | `E` or scalar | Gates |
|---|---|---|---|---|
| 3D NS, MHD, Boussinesq | `(1, —)` | `1` | `E = 1/2`, `dilExp_3 = 1/4` | all three strict |
| 3D hyper NS | `501/500` | `251/250` | `E = 248/501`, `dilExp_3 = 42/167` | all three strict; profile remains a hypothesis |
| Lions edge | `5/4` | `3/2` | `E = 0`, `dilExp_3 = 2/5` | energy exponent vanishes |
| Velocity edge | `1/2` | `0` | `dilExp_3 = -1/2` | velocity gate fails |
| 3D `Ḣ^1` edge | `3/4` | `1/2` | `dilExp_3 = 0` | enstrophy rate vanishes |
| 4D NS | `(1, —)` | `1` | `E = 1`, `s_c = 1`, `dilExp_4 = 0`, `γ(Ḣ^{3/2}) = 1/4` | velocity and Lions pass; `Ḣ^1` rate is `0` |
| 2D SQG | `(1/2, 1)` | `0` | — | velocity gate fails |
| 2D SQG | `(1/4, 1)` | `-1/2` | velocity grows | velocity gate fails |
| 2D modified SQG | `(5/8, 3/2)` | `1/4` | `p_θ = -1/5`, `r_θ = -1/4`, amplitude exponent `1/5`, `∇` exponent `3/5`, formal scalar `L^2` exponent `2`, `q = 4/5`, `dilExp_2 = 1/5` | velocity gate passes; scalar grows as `\|y\|^{1/4}` |
| 3D Euler | `α = 0` | balance `2α q = 1` empty | no heat kernel | not a DSS monodromy |
| 1D De Gregorio `a = 1` | inviscid | the `r_u` balance is not the mechanism | `H^{3/2}` index `n-1` | finite rank from the tail, and the factor `e^{-S/4}` is absent |

The NS weight at `α = 1` is `|y|^{-1}` because `r_u = 1`. Lemma 7.7 (7.50) uses that decay together with `(1+|y|)^{-2}`, and `3·2 > 3` puts the second factor in `L^3(R^3)`. `FractionalChallenge.lean:70` writes the same family `(1+|y|)^(-(2α-1+j))`.

For modified SQG the pure powers are `|Θ| ~ |y|^{-r_θ} = |y|^{1/4}` and `|U| ~ |y|^{-r_u} = |y|^{-1/4}`. A power `|y|^{-r}` lies in the decay class of exponent `σ` when `r ≥ σ`.

| Comparison | Gap |
|---|---|
| scalar against `σ = 0` | `1/4` |
| scalar against the velocity class `σ = r_u = 1/4` | `1/2` |
| scalar against Lemma 7.7's `σ = 1` | `5/4` |
| velocity against Lemma 7.7's `σ = 1` | `3/4` |
| velocity against its own class `σ = r_u` | `0`, and `r_u > 0` |

On `R^2`, `|y|^{-r}` squared has radial integrand `r^{-2r+1}`. The integral from `1` to infinity converges when that exponent is `< -1`, which is `r > 1`. Both profiles miss it: the scalar exponent is `3/2` (excess `5/2`) and the velocity exponent is `1/2` (excess `3/2`). The weighted norm `‖(1+|y|)^μ f‖_{L^2}` converges at infinity only for `μ < r - 1`. That upper bound is `-5/4` for the scalar and `-3/4` for the velocity. Every weight `μ ≥ 0` sits above both bounds. The scalar gradient power is `r_θ+1 = 3/4`, and `2·(3/4) = 3/2 < 2`, so it enters `L^p(R^2)` only for `p > 8/3`. The velocity gradient power is `5/4`, and `2·(5/4) = 5/2 > 2`, so that factor lies in `L^2(R^2)` and in `L^p` for `p > 8/5`.

The predicate `compact = (r_u > 0)` is the vanishing of the exterior factor `(1+r)^{-r_u} = (1+r)^{-1/4}`. It is silent on these four failures: the scalar decay class, both unweighted `L^2` profiles, the scalar-gradient multiplier, and the import of the `α = 1` weight `(1+|y|)^{-1}`. No weighted scalar space was constructed.

`k = 48` is the count in this NS certificate. It is not the unstable dimension of MHD, Boussinesq, or modified SQG.

## 4. Spectrum that was actually computed

Two objects. Neither is a Newton profile of modified SQG, and neither reuses `k = 48`.

### 4.1 Modified SQG, `D_1` glide Galerkin

Dimensionless fundamental frequency `1`, beat frequency `2`, viscosity `1`, excess regularity `1` above `s_c^θ = 5/4`. The free rates are the comparison symbol `γ_dil + ν |η|^{2α}`, not eigenvalues of the PDE.

`γ_dil = 4/5`, so the layer rate is `a = 9/5`. The beat/layer dissipation ratio is `2^{5/4}`. Integer fourth powers give

```text
19/16 < 2^{1/4} < 6/5,    19/8 < 2^{5/4} < 12/5,
```

so the beat rate `b` lies in `(127/40, 16/5)` and the coercivity threshold `a b` lies in

```text
(1143/200, 144/25).
```

The enclosure has width `9/200`. Its midpoint is `2295/400`, and each end stands `9/400` away, so a sample at the midpoint meets neither closed comparison. `R_*` splits the Galerkin into an even `2×2` and an odd `2×2`.

- Even generator `[[-a, σ], [σ, -b]]`. Open right half-plane count is `1` when `σ^2 > a b`, and `0` when `σ^2 < a b`. The roots are real.
- Odd generator `[[-a, σ], [-σ, -b]]`. Discriminant `(a-b)^2 - 4σ^2 < 0` on the samples below, real part `-(a+b)/2 < 0`, count `0` for every real `σ`.

Samples, both ends of the enclosure, degree-4 Routh array of the product polynomial:

| `σ^2` | even | odd | total |
|---|---:|---:|---:|
| `6` (clears `144/25` by `6/25`) | `1` | `0` | `1` |
| `5` (under `1143/200` by `143/200`) | `0` | `0` | `0` |

At `σ^2 = 6` the even constant term is `144/25 - 6 = -6/25` on the upper end and `1143/200 - 6 = -57/200` on the lower end. The degree-4 constant term is `(ab)^2 - σ^4`, equal to `-1764/625` at `b = 16/5` and to `-133551/40000` at `b = 127/40`. Adding `6/25` to the upper threshold `144/25` produces `6` and sends that constant to `0`. An aligned residue product whose shifted-out bits are all `0` returns these numerators with the sign unchanged. A tail whose radius is `6/25` reaches `0`.

A rational witness with the same shape, `a = b = 1`, `σ^2 = 4`, has even roots `1` and `-3`. The positive root leaves the unit disk for every period `S > 0`; the negative root does not. Full-period multipliers are squares of half-period multipliers, so the two periods have the same unstable count. At the critical coupling `a = 1`, `b = 4`, `σ^2 = 4` the even polynomial is `λ^2 + 5λ`, a simple root at `0`.

This is a threshold for the Galerkin. It becomes a PDE unstable-mode count only after a profile produces a `σ^2` outside `(1143/200, 144/25)`. That profile is not in this workspace.

The port reciprocal `1/(2a)` is formed after a rational form gap `a > 0` is known. At `a = 3/10` it equals `5/3`. On the open enclosure the comparison that would supply such a gap is undecided, so the reciprocal is not formed there. The width `9/200` is the length of the enclosure. The separations `6 - 144/25 = 6/25` and `1143/200 - 5 = 143/200` are distances from the samples `σ^2 = 6` and `σ^2 = 5` to the enclosure ends. A cross coefficient that is identically zero leaves the constant term `a b > 0` and Routh count `0`. The modes `(1,0)`, `(1,1)`, `(2,1)` lie in `D_1` and in `D_78`. The mode `(0, 79)` lies outside `D_78`.

### 4.2 De Gregorio with a half-shift

The cutoff input is the `math0#636` enclosure

```text
222056183900900592/10^18 < θ_* < 222056183900900593/10^18.
```

The arithmetic checked here is the published index: `H^{3/2}` dimension `n-1`, and `H^2` dimension `n-1-2 floor(n θ_*)`, agreeing with the class count and with the table `n = 2..9` → `H^2` dimensions `1, 2, 3, 2, 3, 4, 5, 6`. The reduction "one growing mode per nonzero residue, and `H^2` precisely on `θ_* < r/n < 1-θ_*`" is assumed from that study, not re-proved.

`sin(n(x+1/2))` equals `-sin(nx)` iff `n ≡ 2 (mod 4)`, and equals `sin(nx)` iff `n ≡ 0 (mod 4)`. For odd `n` the shift takes sine to cosine. Coupling by `±n` preserves parity iff `n` is even, so the odd-frequency subspace is invariant only then.

Equivariant sector = the parity of the base state. For `n = 18` (`≡ 2 mod 4`): full `H^{3/2}` index `17`, full `H^2` index `11`, glide-odd `H^2` index `5`. For `n = 19`: no half-shift symmetry; full indices `18` and `10` only.

The base state `-sin(nx)` is an unforced equilibrium of De Gregorio iff `a = 1`. The forced gCLM residual at general `a` is `((1-a)/2) sin(2 n x)`. At `a = 3/2` that coefficient is `-1/4`, a single even harmonic. It does not meet the odd sector.

## 5. Mode support of the forcing on the computed candidate

The modified-SQG Galerkin couples three reduced modes, `(1,0)`, `(1,1)`, and their product `(2,1)`. Each has diamond radius `1`, so the support is contained in `D_1` and in `D_78`. `tail.py:110` accepts them for `levels[0] = 78`. It rejects `(0, 79)`. The Laplacian-only reading of (B.20) is available for these three modes because their support was kept inside the diamond, not because a multi-zone weight was proved.

The De Gregorio candidate at `a = 1` has empty forcing support. Empty support satisfies the gate and does not exercise it. The unstable modes are eigenmodes, not forcing harmonics `b_i`.

Neither support is the support of the NS certificate's `b_i`. Those fields are whatever the block Lanczos of C.4 kept, and the gate only says they lie in `D_78`. This note does not shrink that diamond.

## 6. DSS against Craik–Criminale

`cc_unforced_euler.pdf` Theorem 1.1 is odd smooth data on `T^3`. Each step is a localized Craik–Criminale wave: `k' = -D^T k`, `a' = -D a + p_w k`, with `(w·∇)w = 0` because `a·k = 0`. The successor is started when the shear frame reaches the next `(ν, η)`. Frequencies follow (1.14): `K(s) = 320 b (s+1)`, so the smallest `K(1)` at `b = 1` is `640`, and `λ_j = λ_{j-1}^{K_j}`, with logarithmic gain `L_j = 4 log λ_{j+1}`. The force is removed by the Jacobi endpoint condition `ξ(0) = ξ(T) = 0`, not by a period in log-time. Section 1.6 records that the force-removal was developed for hypodissipative NS and then used for inviscid Euler.

The DSS black box needs a free monodromy that is a contraction plus a compact operator. At `α = 1` the contraction on `Ḣ^1` is `e^{-S/4}`. At `α = 0` there is no such factor. Viscosity is the source of the contraction in NS and is absent in the Euler construction. That is the split.

Two hybrids, each stopped at the printed bound:

- Craik–Criminale plus viscosity. The paper bounds the step duration above by a power of `log λ`. An upper bound does not show that `ν ∫ |k|^{2α} dt` loses to `L_j`. Under the extra hypothesis that the step lasts time `≥ 1` at frequency `≥ 2^{16}` and `α = 1`, the viscous exponent is `2^{32}`, larger than `K = 640`. That hypothesis is not the paper's. The hypodissipative program is the one the authors describe; `α = 1` is not included.
- DSS plus a Craik–Criminale burst in the collar. At `α = 1` the essential spectral radius stays `e^{-S/4} < 1`, so a high-frequency burst is either inside the finite unstable bundle or contracted. It does not open an infinite cascade. At `α = 0` the same sentence is false, and the cascade is the whole construction.

## 7. Not claimed

No modified-SQG profile, no weighted scalar space for `r_θ = -1/4`, no axisymmetric Boussinesq or MHD profile, and no transfer of the NS port archive onto `D_1`. The Gram product at `holds/enclosures.py:741`, with `J ≤ 432000`, is the holds-stage product. The `D_1` count compares `Fraction` constants and does not call it. `r_u = 2α - 1` is independent of that product. On the sample `σ^2 = 6` those constants are `-6/25`, `-57/200`, and `-1764/625`. An absolute error of `6/25` in `a b` reaches `0` at the upper end. The sign used here is the `Fraction` sign of those numerators. The verifier never forms that product in binary64.

## Receipt

```text
python3 -I -B verify_dss_monodromy_u3.py
ALL_DSS_MONODROMY_U3_CHECKS_PASS
```
