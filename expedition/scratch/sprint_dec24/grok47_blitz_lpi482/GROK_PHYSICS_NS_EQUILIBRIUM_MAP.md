# LPI-482 — Physics × NS × Equilibrium map

Phase-1 harvest of `telescope_results.json` (script asserts passed before the JSON was written). Models are finite and fully specified. No Lean, no PR.

Generators under test:

- Retracing: `U=I+s E_12`, `D=diag(e^{-νa},e^{-νb})`, `R=U^{-1}DU`, two-pass `M=RD`.
- Semigroup generator `L=[[-νa, σ],[0, -νb]]` with `(a,b,σ)=(1,4,3)` unless noted.
- Dyadic shear on `Z/2^m Z`. Apparent entropy is image-bit count of the hidden `2^r`-subgroup.
- Shell balance in `σ=log k`: pure flux `Π` plus diagonal dissipation.

Tags: `[SURVIVED]` `[FALSIFIED]` `[PARTIAL/FRAGILE]`.
Dispositions: `ESCALATE_TO_PROVER`, `RE_ENTER_PORTAL_<X>`, `HOLD_NO_PR`.

## 1. Scoreboard

| Claim | Tag | Killing or locking number | Disposition |
|---|---|---|---|
| Exact threshold, not raw non-normality | `[SURVIVED]` | `Q_R=45/4`, `Q_M=3825/16` | `ESCALATE_TO_PROVER` |
| Savant sentence "`s=15` gives `‖R‖≤1` because `s^2=3825/16`" | `[FALSIFIED]` | `45/4` is the `R` threshold; `s=15` expands `R` | `ESCALATE_TO_PROVER` (repair) |
| "`[D,UU^T]≠0` forces `‖R‖>1`" | `[FALSIFIED]` | `s=3`, same `D=diag(1/2,1/4)`, `R` contracts | `ESCALATE_TO_PROVER` |
| Dissipation destroys the `ν=0` cancellation `R=I` | `[SURVIVED]` | `(a,b)=(9,1)`: `Q_R→0.5625`; `‖R‖=1.0001403222413083` at `ν=1e-4` | `ESCALATE_TO_PROVER` |
| Spectrum stays stable while transients grow | `[SURVIVED]` | `α_spec=-ν<0`; `ω(L)>0` iff `ν<0.75` | `ESCALATE_TO_PROVER` |
| `ν·off_*=` const, `ν·K_entry=` const | `[SURVIVED]` | `0.4724703937105774`, `1/3` | `ESCALATE_TO_PROVER` |
| `ε`-pseudospectrum enters `Re z>0` while spectrum does not | `[SURVIVED]` on the sign; `[PARTIAL/FRAGILE]` on the third digit | `ν=0.05`: spectrum `≤-0.05`, `α_{ε=0.02}≥0.1320991115960382` | `ESCALATE_TO_PROVER` (sign) |
| Planar two-pass band `k=4..17`; reversal safe | `[SURVIVED]` | `planar_gain_ks=[4..17]`, `reversal_safe=true` | `ESCALATE_TO_PROVER` |
| 3-mode gain `{2}∪{8..13}`; dwell cross at 32 | `[SURVIVED]` float witness | `4‖M‖^2`: dwell 31 `1.026565965883707`, dwell 32 `0.9220648346491582` | `HOLD_NO_PR` until rationalized |
| `s_crit^2(α)` and energy toll `4α/(5-4α)` are one law | `[FALSIFIED]` | at `α=5/4`: `s_crit^2=1.04339725383246`, `γ_E=0`, `toll=null` | `ESCALATE_TO_PROVER` |
| `α=501/500` Shard-1 markers | `[SURVIVED]` | `γ_E=248/501`, `toll=501/124` | `ESCALATE_TO_PROVER` |
| Apparent entropy tracks Kreiss / shear size `Γ` | `[FALSIFIED]` | `H(s=1,r=4)=8`, `H(s=128,r=4)=1`, `H(s=129,r=4)=8`, mismatches `0` | `ESCALATE_TO_PROVER` |
| Dyadic horizon `∼ B/Γ` | `[FALSIFIED]` | horizon is `0` steps or infinite: `r ≥ m-v_2(s)` | `ESCALATE_TO_PROVER` |
| Instrument bin-escape cliff, constant in front of `Γ 2^{-B}` is `1` | `[SURVIVED]` | `Γ=9.449407874211548`, `log2 Γ=3.2402239289418517`, switch `B=3→4` | `ESCALATE_TO_PROVER` (this ball) |
| `T_enter ∼ 2^B/σ` uniformly up to the cliff | `[PARTIAL/FRAGILE]` | `B=1` two-term rel `0.010650241145061776`; `B=3` rel `0.2437364478222332`; `B≥4` empty | `HOLD_NO_PR` |
| Herbert `∇_μ J^μ=0` survives viscosity in `σ=log k` | `[FALSIFIED]` | identity has a source; `source_free_iff = ν=0` | `ESCALATE_TO_PROVER` (obstruction) |
| One operator identifies Buckmaster × continuum × Herbert | `[FALSIFIED]` | three readouts, see §4 | `HOLD_NO_PR` |
| Paper-V ball radius `∝ ν` | `[PARTIAL/FRAGILE]` | symbol `ρ/ν=2.1165347359575994` constant; not the PDE | `RE_ENTER_PORTAL_openai_math_Family388` |
| Profile continues in `α` up to `5/4` | untested | no profile was solved | `RE_ENTER_PORTAL_buckmaster_ns_certificate` |

Closed-form hygiene: max relative `Q` error `4.111603404205065e-14`. Series gap of `δ^2 Q_R/(4ab) = 1+(a+b)^2 ν^2/12` at `ν=1e-3` is `1.1111112030448567e-12`.

## 2. Why-peel (T1–T4) on the load-bearing sentences

### P1. "Dissipation destroys stability"

- **T1.** Adding `ν(-Δ)^α` to a non-normal shear makes a neutrally stable step expand.
- **T2.** At `ν=0`, `D=I` and `R=U^{-1}IU=I`, so `‖R‖=1` for every `s`. Unequal rates `e^{-νa}≠e^{-νb}` produce an off-diagonal `s(e^{-νa}-e^{-νb})`.
- **T3.** `‖R‖>1` iff `s^2>Q_R`, with `Q_R→4ab/(b-a)^2`. For `(9,1)` the limit is `0.5625`. Just above it, `‖R‖=1.0001403222413083` at `ν=1e-4`.
- **T4 bedrock that survives.** The `ν=0` identity is the whole stability. It dies at arbitrarily small `ν` once `s^2>4ab/(b-a)^2`.
- **T4 bedrock that is false.** "The spectrum becomes unstable." Every row has `spectral_abscissa=-ν<0`. Growth is the numerical abscissa and the transient peak. Immediate growth iff `σ^2>4αβ` iff `ν<σ/(2√(ab))=0.75`.

| `ν` | `α_spec` | `ω(L)` | `off_*` | `‖G(t_*)‖` | `t_*` | `ν·off_*` |
|---:|---:|---:|---:|---:|---:|---:|
| 0.5 | -0.5 | 0.42705098312484235 | 0.9449407874211548 | 1.143256582072058 | 0.9241962407465937 | 0.4724703937105774 |
| 0.2 | -0.2 | 1.0297058540778354 | 2.362351968552887 | 2.449636687830814 | 2.310490601866484 | 0.4724703937105774 |
| 0.1 | -0.1 | 1.2574813431681335 | 4.724703937105774 | 4.769072018674949 | 4.620981203732968 | 0.4724703937105774 |
| 0.05 | -0.05 | 1.376873829587559 | 9.449407874211548 | 9.4716869067466 | 9.241962407465936 | 0.4724703937105774 |
| 0.02 | -0.02 | 1.4502999700059984 | 23.623519685528873 | 23.632442068320525 | 23.104906018664845 | 0.4724703937105775 |
| 0.01 | -0.01 | 1.475074998125094 | 47.247039371057745 | 47.25150133409621 | 46.20981203732969 | 0.4724703937105775 |

The last two `ν·off_*` entries differ by one ulp. The locked value is `0.4724703937105774 = (σ/b)(a/b)^{a/(b-a)} = (3/4)·4^{-1/3}`.

Entrywise Kreiss: `ν K_entry = 1/3` at every tested `ν`.

| `ν` | `z=√(αβ)` | `K_entry` | `ν K` |
|---:|---:|---:|---:|
| 0.2 | 0.4 | 1.666666666666666 | 0.33333333333333326 |
| 0.05 | 0.1 | 6.666666666666664 | 0.33333333333333326 |
| 0.02 | 0.04 | 16.666666666666668 | 0.33333333333333337 |
| 0.01 | 0.02 | 33.333333333333336 | 0.33333333333333337 |

Pseudospectrum of `L` at `ν=0.05` (grid lower bounds; script: one `y`-step can sit low). Every sample returned `y=0`.

| `ε` | `α_ε ≥` |
|---:|---:|
| 0.02 | 0.1320991115960382 |
| 0.05 | 0.2728848865674003 |
| 0.1 | 0.4371385646951007 |
| 0.2 | 0.67897421092656 |
| 0.5 | 1.200706916926797 |
| 1.0 | 1.8773417937941785 |

`ε=0.02` already clears the imaginary axis. The spectrum does not.

### P2. "Non-normality forces growth" (C5 falsifier sentence)

- **T1.** Any `D∈(0,I)` with `[D,UU^T]≠0` has `‖U^{-1}DU‖>1`. The printed witness is `s=15`, `D=diag(1/2,1/4)`, threshold `s^2=3825/16`.
- **T2.** Gram defect `det(I-R^T R)=(1-r^2)(1-t^2)-s^2(r-t)^2`. Sign is the comparison of `s^2` with `Q_R=(1-r^2)(1-t^2)/(r-t)^2`.
- **T3.** For this `D`, `Q_R=45/4` and `Q_M=3825/16`. `s=15` gives `s^2=225>45/4`, so `R` expands, and `225<3825/16`, so `M` contracts. `s=3` gives `s^2=9<45/4`, so `R` contracts, while `s(r-t)=3/4≠0`.
- **T4.** The sentence quotes the two-pass threshold for a one-pass claim. The phenomenon "non-normality is not sufficient" survives, with witnesses `M` at `s=15` and `R` at `s=3`. The C5 singular-value witness is intact and separate: `(r,t,s)=(13/15,5/12,4/3)` has `R^TR` eigenvalue `169/144` on `(16,13)` and other eigenvalue `1/9`.

Steelman kept: selective damping really does invert stability, and only past an exact threshold. The band confirms orientation. Planar `(a,b,v,s)=(9,1,99/100,4/3)` gains exactly on `k=4..17`. Swapping to `(1,9)` with the same `|s|=4/3` is safe on `k=1..24` (`reversal_safe=true`). Triple `exp((7/3)N)`, rates `(11,4,1)`, `v_0=32/33`, gains on `{2,8,9,10,11,12,13}`. Weight-4 norm crosses 1 between dwell 31 and 32.

### P3. "Local entropy is zoomed-out equilibrium, and the zoom is the Kreiss cliff"

Steelman of continuum `#101/#102/#104` first. On a deterministic invertible map, a finite observer can see positive apparent entropy that is identically zero at full resolution. That part survives, and it is not a Kreiss law.

- **T1.** `Ṡ_app` jumps when `Γ 2^{-B}∼1`, and `H` increases with shear.
- **T2 (instrument, survives).** Round-to-nearest ball of radius `ρ=2^{-(B+1)}`, centered in a unit bin, stretched by `off_*`. It meets more than one bin iff `Γ 2^{-B}>1`. Here `Γ=off_*(ν=0.05)=9.449407874211548`. Half-width form `½ Γ 2^{-B}=½` is the same point. The constant in front of `Γ 2^{-B}` is `1`.
- **T2 (dyadic, different law).** Enumerated image bits equal `(m-r-v_2(C))_+` on `m=10`, six shears, every `r`, steps `1` and `3`. Mismatches: `0`.
- **T3.** Euclidean shear size is the odd part of `s`. It is absent from `H`.
- **T4.** `H(s=128=2^7)=1 < H(s=1)=8 = H(s=129)` at `m=12`, `r=4`. Larger non-normality produced smaller entropy. Tracking is perfect for every future step once `r≥m-v_2(s)`, and impossible for even one step otherwise. No `B/Γ` clock.

| `s` | `v_2` | `H(r=2,4,8)` on `m=12` |
|---:|---:|---|
| 1 | 0 | 10, 8, 4 |
| 17 | 0 | 10, 8, 4 |
| 128 | 7 | 3, 1, 0 |
| 129 | 0 | 10, 8, 4 |
| 1024 | 10 | 0, 0, 0 |
| 1025 | 0 | 10, 8, 4 |

Instrument cliff (`escaped` iff more than one unit bin):

| `B` | `Γ 2^{-B}` | `½ Γ 2^{-B}` | bins | escaped |
|---:|---:|---:|---:|---|
| 0 | 9.449407874211548 | 4.724703937105774 | 11 | true |
| 1 | 4.724703937105774 | 2.362351968552887 | 5 | true |
| 2 | 2.362351968552887 | 1.1811759842764435 | 3 | true |
| 3 | 1.1811759842764435 | 0.5905879921382218 | 3 | true |
| 4 | 0.5905879921382218 | 0.2952939960691109 | 1 | false |
| 5…15 | halves each step | halves each step | 1 | false |

`T_enter` is the first time `off(t)=2^B`. Empty when `off_*<2^B`.

| `B` | `T_enter` | `2^B/σ` | two-term | rel early | rel two-term |
|---:|---:|---:|---:|---:|---:|
| 1 | 0.7299968648682076 | 0.6666666666666666 | 0.7222222222222221 | 0.08675406874928769 | 0.010650241145061776 |
| 2 | 1.630737575631889 | 1.3333333333333333 | 1.5555555555555556 | 0.18237406603163328 | 0.046103077036905415 |
| 3 | 4.7014768136277825 | 2.6666666666666665 | 3.5555555555555554 | 0.4328023358666749 | 0.2437364478222332 |
| 4 | null | 5.333333333333333 | — | — | — |
| 6 | null | 21.333333333333332 | — | — | — |

Past `B=log2 Γ` the loss interval is empty: the peak itself stays in one bin. That is a hard horizon, not a slow `2^B/σ` leak. The one-term law is already `43%` off at `B=3`, still below the cliff.

### P4. "Herbert's `J^μ=ρ_t u^μ` is the Buckmaster flux in `σ=log k`"

- **T1.** `∇_μ J^μ=0` plus `σ=log k` is a source-free cutoff law for viscous shells.
- **T2.** Any boundary-zero flux telescopes: `Σ_j(Π_{j+1}-Π_j)=0`, and the resolved budget is `dE_res/dt=-Π(σ_B)-Diss_res`.
- **T3.** The tested identity, quoted from the JSON:

```
dE_resolved/dt = -Π(σ_B) - ∫_{σ<σ_B} 2ν e^{2α σ} ρ dσ
```

`source_free_iff` is the string `ν=0`. Script checked residual `<1e-12` at `(ν,α)∈{(0,1),(0.01,1),(0.01,0.5),(0.01,1.25)}`. Those residuals were not stored.

- **T4.** Log-coordinate change does not absorb `2ν e^{2ασ} ρ` into `Π` while keeping `Π` independent of `ν`. Viscous NS and source-free Herbert meet on the Euler shell `ν=0` and separate by that multiplication operator for every `ν>0`. Minimal repair is the sourced continuity equation above. ARP admissibility is not a substitute for the source.

### P5. "Continuation in `α` is one critical exponent" (U8 × energy toll)

`λ=2`, small-`ν` threshold `s_crit^2=4ab/(b-a)^2` with `b/a=λ^{2α}`. Energy weight `γ_E=(5-4α)/(2α)`, toll `4α/(5-4α)`.

| `α` | `b/a` | `s_crit^2` | `γ_E` | toll |
|---:|---:|---:|---:|---:|
| 0.25 | 1.4142135623730951 | 32.97056274847713 | 8.0 | 0.25 |
| 0.5 | 2.0 | 8.0 | 3.0 | 0.6666666666666666 |
| 1.0 | 4.0 | 1.7777777777777777 | 0.5 | 4.0 |
| 1.002 | 4.011105743604311 | 1.7695876883235524 | 0.49500998003992014 | 4.040322580645161 |
| 1.25 | 5.656854249492381 | 1.04339725383246 | 0.0 | null |
| 1.3 | 6.062866266041593 | 0.94611748458232 | -0.07692307692307698 | -25.99999999999998 |

`α=1`: `γ_E=1/2`, toll `4`. `α=501/500`: `γ_E=248/501`, toll `501/124`. At `α=1.3` the toll float is `-26` up to `2e-14`. `s_crit^2` falls as `α` rises (contrast between shell rates grows, so the shear threshold gets easier). `γ_E` changes sign at `5/4` and the toll diverges. A finite positive `L^2` margin at `α≥5/4` is impossible on this weight. Smooth `s_crit` does not cancel the toll. No self-similar profile was computed, so continuation of Buckmaster's rotating state is untouched.

Symbol ball: `ρ_*=1/off_*`, so `ρ_*/ν=2.1165347359575994` at `ν∈{0.2,0.1,0.05,0.02}` (the `ν=0.02` row is one ulp lower). Same exponent as `u ↦ (ν/ν_0) u(ν t/ν_0, x)`. Different proof, and not Paper V.

## 3. What the three portals actually share

Coordinate-free split. One flag plane, one nilpotent `N` along the flag, one positive flag-diagonal `A`:

`L_ν = -ν A + σ N`.

Readouts of this single `L`:

1. **Stability.** `ω(L)>0` iff `ν<σ/(2√(det-scale))`, here `ν<0.75`. Transient height scales as `1/ν` with locked product `ν·off_*=0.4724703937105774`. Kreiss entry scales as `1/ν` with locked product `1/3`.
2. **Instrument entropy.** Bin escape of the ulp ball at the peak iff `off_*(L)>2^B`.
3. **Cutoff current.** On shells, `∂_t ρ + div_σ Π = -2ν e^{2ασ} ρ`. The divergence piece is Herbert. The multiplication piece is viscosity.

Continuum image-entropy does not factor through `L`. It factors through the `2`-adic valuation of the undamped shear on `Z/2^m Z`. Buckmaster's `L^2` toll does not factor through `ω(L)`. It is the separate weight `(5-4α)/(2α)`.

So the honest common object is the sourced shell equation, plus the flag generator `L_ν` for the transient. Drop any one of `{ν=0}`, `{dyadic valuation}`, `{γ_E}` and a portal falls off.

## 4. Unseen question

**Conjecture (split wall).** On Buckmaster's steady rotating profile, the `ε`-pseudospectral abscissa of the linearization still satisfies `α_ε>0` for some `ε=O(ν)` as `α↑5/4`, while `γ_E(α)↓0` and the toll diverges. The `5/4` wall is an `L^2`-weight wall. It is not a pseudospectral wall. The `2×2` symbol already separates them: at `α=5/4`, `s_crit^2=1.04339725383246` remains finite and `γ_E=0`.

**Twin experiment, finite and exact.** On `Z/2^m Z`, replace the undamped shear by the retracing `R=U^{-1}DU` at the rational point that crosses `Q_R=45/4` (`D=diag(1/2,1/4)`, `s=3` contracts, `s=15` expands). Measure image-bit entropy and the Gram defect on the same map.

- If `H` stays `(m-r-v_2)_+` on both sides of `Q_R`, continuum `#101` entropy and the NS transient are independent observables. The dyadic kill is not an artifact of forgetting `D`.
- If `H` jumps exactly when `s^2` crosses `45/4`, the kill was undamped-only and the bridge reopens.

Nobody is asking the profile question. The telescope never built the profile. The dyadic twin is a one-page exact enumeration.

## 5. Dispositions

| Portal | Phase-1 order |
|---|---|
| C5 threshold repair, `ν·off_*`, `ν·K=1/3`, `ω>0` iff `ν<3/4`, dyadic valuation, shell source obstruction, two `α`-laws including `248/501` and `501/124` | `ESCALATE_TO_PROVER` |
| Bin cliff for this centered ulp ball | `ESCALATE_TO_PROVER` |
| Float dwell `31/32` and float pseudospectral digits | `HOLD_NO_PR` |
| Joint "one operator" paper across Buckmaster × continuum × Herbert | `HOLD_NO_PR` |
| Actual profile pseudospectrum through `α→5/4`, and `ν`-uniformity of the Paper-V ball | `RE_ENTER_PORTAL_buckmaster_ns_certificate`, `RE_ENTER_PORTAL_openai_math_Family388` |
| Damped dyadic test across `Q_R=45/4` | `RE_ENTER_PORTAL_continuum_101` |
| A source-free viscous `J^μ` | do not re-enter; the shell identity already obstructs it |

Two prover candidates, in order. (1) Rational repair: `Q_R=45/4` versus `Q_M=3825/16`, witnesses `s=3` and `s=15`, singular square `169/144` with other eigenvalue `1/9`, and the `ν↓0` limit `Q_R→4ab/(b-a)^2`. (2) Obstruction theorem: the shell continuity defect equals `∫ 2ν e^{2ασ} ρ dσ` and vanishes for all shells iff `ν=0`, together with the independence of `γ_E=(5-4α)/(2α)` from `s_crit^2(α)`.
