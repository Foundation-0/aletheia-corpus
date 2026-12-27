# Theorems, proofs and limits

Section 1 defines the model. Sections 2 to 6 prove the rules that the checker applies. Section 7 lists what the results do not cover.

## 1. Model

Each cell has one temperature `T` (K) and four reactants with consumed fractions `z_i` in `[0, 1]`.

```text
C T'   = P + sum_i H_i k_i(T) (1 - z_i) - hA (T - Ta) - s (T^4 - Ta^4) + sum_neighbours G (T_n - T)
z_i'   = k_i(T) (1 - z_i)
k_i(T) = A_i exp(-E_i / (R T))
```

`C` = 5400 J/K. `s` is the Stefan-Boltzmann constant times an effective emissive area of 0.002 m^2. Reactions are first order:

| Reaction | A (1/s) | E (J/mol) | H (J) |
| --- | --- | --- | --- |
| SEI decomposition | 1.667e15 | 135080 | 61000 |
| Anode with electrolyte | 2.5e13 | 135080 | 2030000 |
| Cathode | 2.667e12 | 139600 | 950000 |
| Electrolyte | 5.14e25 | 274000 | 163000 |

Fixed thresholds are SEI onset at 363.15 K (90 C), runaway at 523.15 K (250 C) and the firewall limit at 358.15 K (85 C). The checker holds these and both physical constants in code, so a certificate cannot redefine them.

Each `z_i` starts at 0, never decreases and never exceeds 1. Below, "fresh" means `z = 0`.

## 2. Rational bounds for the exponential

For rational `u >= 0`, choose `m` with `v = u / 2^m <= 1/2`. Let `S` be the Taylor sum of `exp(v)` through `v^16/16!`. All terms are positive, so `S <= exp(v)`.

Each later term is at most `v/18` times the one before it. The tail is therefore at most `v^17/17! * 1/(1 - v/18) <= (1/2)^17/17! * 36/35`.

Squaring `m` times gives bounds on `exp(u)`. Every operation rounds outward to a multiple of `2^-104`. Reciprocals give `exp(-u)`. These steps use integers over a fixed denominator, which is exact rational arithmetic with directed rounding.

The generator uses another method: reduction by `ln 2` and an alternating series. Certificates list decimal brackets of selected rates from the generator, and the checker requires its own enclosures to lie inside them.

## 3. Validated tube

A tube is a list of steps `(h, B, X_next)`. The checker starts from the exact initial point and maintains a box `X` containing the state.

**Containment during a step.** Let `F(B)` enclose the vector field on `B`. The checker requires `X + [0, h] F(B)` to lie strictly inside `B`. If the solution left `B` at a first time before `h`, its value there would lie in `X + [0, h] F(B)`, strictly inside `B`, a contradiction. Two faces need no strictness: `z_i` cannot fall, and it cannot exceed 1.

**Endpoint.** By Taylor's theorem, `x(h) = x0 + h f(x0) + r`, with `r` in `(h^2/2) D(B)`, where `D(B)` encloses the second time derivative on `B`.

**Range of the Euler map.** `x + h f(x)` increases in the temperatures and decreases in `z` for a temperature component, provided `h (hA + deg G + 4 s T^3) <= C`. For a reactant component it increases in both `T` and `z_i`, provided `h k_i(T) <= 1`. The checker tests both conditions, then evaluates only two corners. Adding the remainder gives a box that must lie inside `X_next`.

Statements about all times in a step use `B`. Statements about nodes use `X`.

## 4. Theorem 1: the linearized model misses a runaway

**Scenario.** Cooling falls to 0.2 W/K with 11 W of abuse heat, starting at the ambient temperature of 308.15 K.

**Linear part.** Linearize at `T0` = 308.15 K with fresh reactants, keeping the Arrhenius slope. Then `C T' = q + J (T - T0)` with `J < 0`. The solution moves monotonically from `T0` to `T0 + q/(-J)`. Rational bounds on `q` and `J` give a peak of at most 359.817 K for all time. Tracking consumption can only remove heat from this model.

**Nonlinear part.** The tube takes the nonlinear state to about 380 K. An escape corridor finishes the proof.

**Escape corridor lemma.** Let `zeta_i(T)` be nondecreasing and piecewise linear, and let `S = {T >= T_start, z_i <= zeta_i(T)}`. On a cell `[Ta, Tb]` define the net heating bound

```text
N = P + sum_i H_i k_i(Ta) (1 - zeta_i(Tb)) - L (Tb - Tamb) - s (Tb^4 - Tamb^4).
```

If `N > 0` and `C k_i(Tb) (1 - zeta_i(Ta)) (Tb - Ta) <= (zeta_i(Tb) - zeta_i(Ta)) N` for every `i`, then a state in `S` stays in `S` until `T` reaches the last node. It gets there in at most `sum C (Tb - Ta) / N`.

*Proof.* Inside `S`, on this cell, `C T' >= N > 0`. On the face `z_i = zeta_i(T)`, the reactant speed is at most `k_i(Tb) (1 - zeta_i(Ta))`, which is at most `slope_i T'`. The vector field therefore points into `S` or along its boundary. The field is locally Lipschitz, so Nagumo's theorem gives invariance. When `zeta_i = 1` the face is never crossed because `z_i <= 1`. Integrating `T' >= N/C` gives the time.

The bound uses the largest loss `L`, so it holds for any cooling schedule between zero and `L`. The corridor uses the degraded cooling up to 430 K. Above 430 K it assumes no abuse heat and cooling restored to as much as 8 W/K, forty times the degraded value.

**Result.** `T` exceeds 363.15 K by 67,455 s and 523.15 K by 103,491 s. From 430 K on, `dT/dt >= 0.098 K/s`, and at least 138 K/s on arrival at 523.15 K.

## 5. Theorem 2: safe basin and critical outage

**Convexity lemma.** For `0 < T <= E/(2R)`, `exp(-E/(R T))` is convex in `T`. Replace `T^4` by its tangent line, which never exceeds it. The resulting upper bound on net heating is convex, so its maximum over an interval is at an endpoint.

**Safe basin.** Let ambient be in [288.15, 313.15] K, cooling in [6, 10] W/K, heat in [0, 200] W and the start in [288.15, 353.15] K. The first three may vary with time inside the box. At 353.15 K, the worst-case net heating is negative even with fresh reactants, so `T` cannot cross 353.15 K. This holds for all time and leaves 10 K to onset.

The lemma also gives negative net heating on [353.15, 393.15] K. A cell that starts anywhere in that range cools at 0.0072 K/s or faster and is back at 353.15 K within 5,556 s.

**Outage bracket.** Data are fixed: ambient 308.15 K, heat 60 W, cooling 8 W/K normally and 0.2 W/K in the outage, start at 315.65 K. One tube follows the outage.

*Every outage up to 7,440.5 s recovers.* Take any instant in this range and the box `B` of its step, with hottest temperature `Th` and least consumption `z_lo`. With cooling restored, consumption only increases, so heating is at most the bound using `z_lo`. The checker proves that bound negative on [323.15 K, `Th`]. `T` then falls to 323.15 K in finite time and stays there or below.

*Every outage from 7,445.5 s on runs away.* At 7,445.5 s the state lies in an escape corridor built with the full 8 W/K loss. The corridor holds whether cooling is on or off, so it covers every later restoration time. Runaway follows within 647 s of that point.

The critical duration lies in `[7440.5, 7445.5)` s, an interval of 5 s or 0.067%. Recoverable outages can peak as high as 420.86 K. Onset itself is first crossed between 4,741 s and 4,742 s.

## 6. Theorem 3: pack propagation and firewall

Four cells form a chain. Cell 1 fails and releases a total heat `Q`. The other cells carry the full reaction model.

**Baseline.** Gap conductance is 8 W/K. All other data sit at the mildest corner of the firewall box: ambient 293.15 K, cooling 2.2 W/K, no background heat and `Q` = 3.0 MJ, deposited at time zero in a cell with no reactants left. The tube tracks 16 states. Cell 2 passes 363.15 K by 115 s.

Every cell stays at or above ambient, so cell 2 loses at most `(hA + 2G)(T - Ta)` plus radiation. A corridor with that loss, entered at 460.1 K, proves runaway by 332 s.

**Firewall.** The box is ambient [293.15, 308.15] K, cooling [2.0, 2.2] W/K, background heat [0, 20] W, initial rise above ambient [0, 10] K and `Q` in [3.0, 3.6] MJ. This covers the 3.204 MJ reactant inventory. The release may follow any schedule with total at most 3.6 MJ. Ambient is constant in time. Cooling and conductance may vary.

*Proof.* Let `w = T - Ta >= 0`. Dropping radiation, taking the largest inflow and the smallest outflow gives `w' <= M w + b + release`, where `M` has nonnegative off-diagonal entries. Solutions of such systems preserve order. The vector `b` holds background heat and the reaction heat of fresh reactants at the claimed ceiling of each cell.

- A constant vector `s` with `M s + b <= 0` and `s` at least the initial rise bounds the background response.
- A piecewise linear `y(t)` with `y(0) >= (Q/C) e1` and `y' >= M y` bounds the response to an impulse of size `Q`. On each segment both sides are affine in time, so two endpoint checks suffice. The last node satisfies `M y <= 0`, which bounds all later times.
- By superposition, any release schedule gives `w <= s + max_t y(t)` in each component.

The checker verifies that `Ta_max + s_j + max y_j` is strictly below the claimed ceiling for each of cells 2 to 4. The reaction bound holds until a ceiling is first reached. The strict inequality shows that this never happens.

| Conductance (W/K) | Cell 2 ceiling | Cell 3 ceiling | Cell 4 ceiling | Margin to 358.15 K |
| --- | --- | --- | --- | --- |
| Design [0.15, 0.20] | 341.20 K | 320.14 K | 318.55 K | 16.95 K |
| Stress [0, 0.27] | 356.57 K | 325.16 K | 320.38 K | 1.58 K |

The stress case tolerates 35% more conductance than the design maximum. The checker also confirms that the baseline uses the same cell and lies inside the firewall box in everything except conductance.

## 7. Assumptions and limits

- **Parameters are illustrative.** They have the magnitude of published lumped abuse models but describe no product. No value was fitted to a test in this work.
- **Kinetics are simplified.** The anode law omits inhibition by SEI growth. The cathode law is first order instead of autocatalytic. Either change would move every threshold.
- **Cells are lumped.** Real large cells have internal gradients and local hot spots that can ignite earlier.
- **Venting, gas combustion, flame, ejecta, busbar conduction and electrical coupling are absent.** These can dominate propagation in real systems, so the firewall result covers conduction only.
- **The barrier is a constant-range conductance.** Phase change, aging, compression and barrier failure are outside the model unless they stay inside the conductance interval.
- **The outage bracket holds for exact data.** Its 5 s width measures proof precision, not predictive accuracy. Small parameter changes move the threshold by far more.
- **The baseline is one parameter point.** Propagation is not claimed over the whole firewall box, nor for cells 3 and 4.
- **The linear comparison is a tangent model at 308.15 K.** Other monitors may behave differently.

## 8. Open points for a second audit

1. Re-derive the monotonicity conditions in section 3, especially the use of the box `B` for the step limits.
2. Check the corridor lemma at its nodes, where the boundary slope jumps.
3. Confirm the strictness argument in the firewall proof, where the reaction bound depends on the claimed ceiling.
4. The gap between 0.27 W/K (certified safe) and 8 W/K (certified propagation) is not resolved. The two use opposite corners of the box.
5. The trust base is the checker, the pinned digests, and Python's `int`, `fractions` and `json`. A formally verified checker would shrink it.
