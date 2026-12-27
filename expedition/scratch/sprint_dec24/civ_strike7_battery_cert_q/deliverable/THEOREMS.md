# Theorems, proofs and limits

BatteryCert-Q checks five claims about a lumped cell model. The proofs below connect rational inequalities in the checker to continuous trajectories. Section 7 gives the limits of those claims. Section 8 describes the independent checks.

## 1. Model

Each cell has one temperature `T` (K) and four consumed fractions `z_i`. Write `Ta` for ambient temperature, `P` for heat input, `hA` for cooling conductance and `G` for conductance to a neighbour.

```text
C T' = P + sum_i H_i z_i' - hA (T - Ta) - s (T^4 - Ta^4) + sum_neighbours G (T_n - T)
z_i' = k_i(T) (1 - z_i)
k_i(T) = A_i exp(-theta_i/T),   theta_i = E_i/R
```

Take `C = 5400` J/K, `R = 8.314462618` J/(mol K) and `s = 0.002 * 5.670374419e-8` W/K^4. These decimals specify exact rationals for this study.

| Reaction | A (1/s) | E (J/mol) | H (J) |
| --- | --- | --- | --- |
| SEI decomposition | 1.667e15 | 135080 | 61000 |
| Anode with electrolyte | 2.5e13 | 135080 | 2030000 |
| Cathode | 2.667e12 | 139600 | 950000 |
| Electrolyte | 5.14e25 | 274000 | 163000 |

The thresholds are 363.15 K for onset, 523.15 K for runaway and 358.15 K for the firewall. Reactive cells start fresh, with all `z_i = 0`. A spent cell has no reaction source. The identity `1 - z_i(t) = (1 - z_i(0)) exp(-integral k_i(T) dt)` proves that consumption never falls and stays in [0, 1].

For measurable inputs, the equations hold almost everywhere and solutions satisfy the integral equations. On compact positive temperature ranges the state dependence is locally Lipschitz with uniform bounds for the allowed coefficients. An additive, locally integrable heat input leaves that Lipschitz bound unchanged. Local existence and uniqueness follow by iteration of the integral equations on short intervals.

The minimum of the initial and ambient lower bounds is a positive lower barrier. At a cell on that face all heat flows into it or vanish. The hottest cell above maximum ambient can gain at most background heat, bounded reaction power (each rate is at most its prefactor) and the imposed release. Integrating gives a finite bound on every finite interval, so solutions continue.

## 2. Rational bounds for the exponential

The checker calls `growth` only for `0 <= u <= 400`. Choose the least nonnegative integer `m` for which `v = u / 2^m <= 1/2`. Put `D = 2^104`. Integer division gives the floor. Negating the floor of the negative quotient gives its ceiling. The lower and upper snaps of `v` lie in [0, 1/2] because both endpoints are grid points.

At either snapped argument `w`, start at 1 and apply `p <- 1 + w p/k` for `k = 16, ..., 1`. Without rounding this gives the degree 16 Taylor sum. Each map increases weakly in both nonnegative inputs. Induction therefore puts the downward recurrence below the sum at the true argument and the upward recurrence above it.

The omitted terms are nonnegative. After the first omitted term, each ratio is at most `v/18 <= 1/36`. Thus

```text
0 <= exp(v) - S16(v) <= v^17 / (17! (1 - v/18)) <= 36 / (35 * 2^17 * 17!).
```

The checker adds the ceiling of this last bound in grid units only to the upper result. Squaring on the positive axis preserves order. Rounding down and up after each of the `m` squares therefore gives `0 < L <= exp(u) <= U`, including at zero and exact halving boundaries.

For negative arguments use `1/U <= exp(-u) <= 1/L`. The code reverses the side before division, multiplies by positive `A` and rounds outward on a second grid of spacing `2^-192`. No signed Taylor tail is needed. A zero lower snap at extreme underflow is safe. Published rate samples must have a strictly positive lower bound.

The generator independently sums `ln 2 = sum 1/(k 2^k)` through 96 terms on the grid of spacing `2^-88`. The floors lose less than 96 units and the remaining tail is below one unit. Its allowance of 104 units covers both. It chooses the quotient using the upper log bound. For the upper exponential it subtracts that multiple of the upper log from a lower argument, and reverses both choices for the lower exponential.

The reduced argument lies in [0, 1) by an explicit check. Successive absolute terms in the alternating series decrease, so the last term's upper magnitude bounds the omitted tail. The generator allows this on both sides before scaling by the prefactor and the exact power of two.

## 3. Enclosing continuous time

Each tube step proposes a duration `h > 0`, a box `B` for the step and a box `X_next` for the endpoint. The first node `X` is the exact starting point. Tube data are constant in time on each step.

**Containment.** Rates increase with temperature since `k' = k theta/T^2`. The least reaction heat uses cold temperatures and the largest consumption. The least heat flow uses the hottest local loss terms and coldest neighbours. Reverse these choices for the upper bound. This gives a vector field box `F(B)`.

The checker puts `X + [0,h] F(B)` strictly inside the temperature faces of `B`. At any first exit the integrated field would still put the state strictly inside. Consumption cannot leave through a lower face at or below its initial lower bound or through an upper face at 1. Every other upper face must be strict. This proves containment for the entire closed step, including `X`.

**Taylor remainder.** Write `v = x'`. Differentiating on the step gives

```text
z_i'' = k_i theta_i/T^2 v_T (1 - z_i) - k_i v_zi
C T'' = sum_i H_i z_i'' - (hA + 4 s T^3) v_T + sum_neighbours G (v_n - v_T).
```

Bound the reciprocal square using reversed positive endpoints. Products of intervals use all four endpoint products, including when a velocity changes sign. This gives `D(B)` containing the second derivative. Integrating twice encloses the endpoint in `x + h f(x) + (h^2/2) D(B)` for the actual initial state `x`.

**Euler map.** For each temperature the derivative of `x + h f(x)` in its own temperature is at least `1 - h (hA + degree G + 4 s T^3)/C`. Reaction derivatives add a nonnegative term. Neighbour derivatives are `h G/C` and consumption derivatives are `-h H_i k_i/C`. Each consumption component has derivatives `1 - h k_i` in its own fraction and `h k_i' (1 - z_i)` in temperature.

The checker requires both diagonal bounds to be nonnegative at the hottest face of `B`, using upper rates. This covers all of `X`. The lower temperature corner uses cold cells and high consumption. The lower consumption corner uses cold cells and low consumption. The upper corners reverse those choices. Adding the remainder and intersecting consumption with its physical bounds proves inclusion in `X_next`.

## 4. The linearized model misses a runaway

Cooling falls to 0.2 W/K with 11 W of abuse heat. The cell starts at ambient, 308.15 K. The fresh scalar tangent model is `C T' = q + J (T - T0)`. Here `q` is initial net heating and `J = sum H_i k_i'(T0) - hA - 4 s T0^3`. Upper rate bounds give `J < 0` and an all-time peak below 359.817 K from `T0 + max(q,0)/(-J)`.

**Escape corridor.** The nonlinear tube reaches a state near 380 K. The checker compares its final lower temperature and upper consumed fractions with the first node of a continuous, nondecreasing, piecewise linear boundary `zeta_i(T)`. At any higher entry temperature these fraction bounds still suffice.

On one segment [a, b], take a lower power `P_min` and an upper conductance `L`. The segment lies above ambient. Compute

```text
N = P_min + sum H_i k_i(a) (1 - zeta_i(b)) - L (b - Ta) - s (b^4 - Ta^4).
```

Inside `z_i <= zeta_i(T)`, the checker proves `C T' >= N > 0`. For every fraction it also proves

```text
C k_i(b) (1 - zeta_i(a)) (b - a) <= (zeta_i(b) - zeta_i(a)) N.
```

On the face this gives `z_i' <= slope_i T'`. For a direct invariance proof, clip each violating fraction down to its face at the same temperature. The clipped state heats at least as fast, and on any violated face its fraction speed is at least the original speed. The change in heating is bounded by a constant times the sum of the positive violations.

Hence that sum starts at zero and has derivative at most a constant times itself almost everywhere, so it stays zero. Positive heating prevents retreat through the lower temperature face. At each node the next segment starts with the same admissible fractions. Apply its own right slope and loss bound afresh. A jump in slope requires no differentiability at the node.

Each segment takes at most `C (b - a)/N`, even on partial entry. The checker rounds each duration up to a multiple of `2^-104` before adding. The tube stays below 430 K. The corridor uses degraded cooling and abuse heat until the 430 K node, then allows zero abuse heat and any measurable cooling from 0 to 8 W/K through 523.15 K.

**Result.** Onset is crossed by 67,455 s and runaway reached by 103,491 s. From 430 K to runaway the heating rate is at least 0.098 K/s. At the final face the heating bound is at least 138 K/s. With discontinuous controls these are bounds on the allowed vector fields and hence on the derivative almost everywhere. The escape claim depends on the remaining reactants along this trajectory.

## 5. Safe basin and outage duration

Since `k'' = k theta (theta - 2T)/T^4`, each rate is convex for `0 < 2T <= theta`. The checker tests this at the upper endpoint. Replacing `T^4` by its tangent there lowers radiation loss, giving a convex upper bound on net heating for fixed lower consumption. Its maximum is at an endpoint.

**Safe basin.** Ambient ranges from 288.15 to 313.15 K, cooling from 6 to 10 W/K, power from 0 to 200 W and starting temperature from 288.15 to 353.15 K. The first three may vary measurably. At and above 353.15 K the hottest ambient, weakest cooling, greatest power and fresh reactants give the largest heating.

The endpoint tests on [353.15, 393.15] K give cooling of at least 0.0072 K/s. A cell in that interval returns to 353.15 K within 5,556 s. No trajectory starting in the stated basin can climb through this interval. The onset margin is 10 K.

**Outage.** Ambient is 308.15 K, heat 60 W and start 315.65 K. Cooling drops from 8 to 0.2 W/K until restoration, then remains at 8 W/K. One tube covers uninterrupted loss of cooling capacity through 7,445.5 s. Every shorter outage follows the same trajectory until its own restoration.

For each step starting before 7,440.5 s, take its hottest temperature and its least consumption in each reaction. Both endpoints of the duration range are covered because the steps are closed. After restoration, consumption can only increase. The convexity test gives strictly negative heating from 323.15 K up to that step's hottest temperature whenever the latter is higher.

Thus the temperature decreases to 323.15 K in finite time if necessary. At 323.15 K the checker also tests negative heating with fresh reactants, so the temperature stays at or below it thereafter. The peak over these outages, including recovery, is below 420.86 K. This upper bound does not establish that any trajectory attains it.

Every step beginning before 4,741 s stays strictly below 363.15 K throughout, including any step that straddles the cutoff. The recovery argument prevents a later crossing after early restoration. The uninterrupted tube has a node strictly above onset by 4,742 s. This brackets the first crossing without assuming monotonicity of the whole tube.

At 7,445.5 s the lower temperature and upper consumption bounds enter the corridor at or above `107913/256` K. The corridor uses 60 W and the full 8 W/K cooling bound. It therefore covers every later restoration and continued outage. Runaway follows within 647 s of that node.

The two inclusive guarantees leave the open interval (7,440.5, 7,445.5) s unresolved. Its width is 5 s, about 0.067% of the lower endpoint. The proof needs no assumption of a unique critical duration.

## 6. Pack propagation and firewall

Four cells form a chain. Cell 1 is spent and receives a prescribed release. Cells 2 to 4 retain all four reactions.

**Baseline.** Ambient and starting temperature are 293.15 K, cooling is 2.2 W/K, background power is zero and gap conductance is 8 W/K. At time zero a 3 MJ deposit raises cell 1 by `3000000/C` K. The 16 state variables are four temperatures and twelve consumed fractions. Cell 2 passes onset by 115 s.

All cells stay at or above ambient. Each neighbour can therefore remove at most `G (T - Ta)` from cell 2. With `L = 2.2 + 2 * 8` W/K and radiation counted separately, the corridor starting at `29447/64` K proves runaway by 332 s.

**Firewall data.** Ambient is constant in [293.15, 308.15] K. Each initial rise lies in [0, 10] K. Cooling lies in [2, 2.2] W/K and background heat in [0, 20] W per cell. These coefficients and each gap conductance may vary measurably within their bounds. The comparison box uses [3, 3.6] MJ, which contains the 3.204 MJ reactant inventory. Only its upper endpoint enters the release bound.

Let `q(t)` be any nonnegative measurable power in cell 1 with integral over [0, infinity) at most `Q = 3600000` J. This includes unbounded integrable powers and zero release. Write `w_j = T_j - Ta`. All rises stay nonnegative by the lower barrier in section 1. Until the first contact with a ceiling, use fresh reaction power at that ceiling for each reactive cell.

Drop the nonnegative radiation loss. For each edge bound the incoming term by the largest conductance times the neighbour's rise and the outgoing term by the smallest conductance times the local rise. With `e1` the first coordinate vector, this gives

```text
w' <= M w + b + e1 q/C
C (M w)_j = G_max sum_neighbours w_i - (hA_min + degree_j G_min) w_j
C b_1 = P_max
C b_j = P_max + sum_i H_i k_i(ceiling_j)     for j = 2, 3, 4.
```

**Comparison.** The off-diagonal entries of the constant matrix `M` are nonnegative. Choose `a >= 0` large enough that `M + a I` is entrywise nonnegative. Its exponential has nonnegative entries by the power series, so `E(t) = exp(M t)` does too after scaling by `exp(-a t)` for `t >= 0`.

The checker proves that a constant vector `s0` dominates the initial rises and satisfies `M s0 + b <= 0`. For fixed `t`, integrate the derivative of `E(t-r) (w(r) - s0)` from 0 to `t`. Absolute continuity suffices. The initial term is nonpositive, hence

```text
w(t) <= s0 + integral_0^t E(t-r) e1 q(r)/C dr.
```

**Impulse response.** The proposed piecewise linear vector `y` starts above or at `(Q/C) e1` componentwise. The checker compares each constant segment slope with `M y` at both ends. The latter is affine, so `y' >= M y` throughout each open segment. At the last node `M y <= 0` permits a constant continuation forever. Integrating as above yields `y(t) >= E(t) e1 Q/C`.

For each component, put `p_j = max_nodes y_j`. Linear interpolation and the constant continuation ensure this maximum holds for all times. By nonnegativity,

```text
w_j(t) <= s0_j + integral_0^t y_j(t-r) q(r)/Q dr
       <= s0_j + p_j integral_0^t q(r)/Q dr
       <= s0_j + p_j.
```

Only the linear comparison system uses superposition. The integrand is bounded by a constant times an integrable function. No peak power, time partition or terminal release time enters the proof. A single deposit at time zero gives the same estimate by adding its temperature jump to the initial condition, as in the baseline.

**First contact.** The checker proves `Ta_max + s0_j + p_j < ceiling_j` for each reactive cell. This is strict initially. If any reactive cell first touched a ceiling at a finite time, the comparison would hold up to that time by continuity, giving a strict inequality there too. Thus the reaction bounds remain valid for all time.

| Conductance (W/K) | Cell 2 ceiling | Cell 3 ceiling | Cell 4 ceiling | Margin to 358.15 K |
| --- | --- | --- | --- | --- |
| Design [0.15, 0.20] | 341.20 K | 320.14 K | 318.55 K | 16.95 K |
| Stress [0, 0.27] | 356.57 K | 325.16 K | 320.38 K | 1.58 K |

The stress maximum exceeds the design maximum by 35%. The paired check verifies the same cell data throughout and places the baseline inside the firewall ranges except for conductance.

## 7. Assumptions and limits

- Parameters are illustrative. No product or test data were used to fit them.
- The anode law omits inhibition by SEI growth. The cathode law is first order. Different kinetics can move the thresholds.
- One temperature per cell omits internal gradients and hot spots.

- The model omits venting, gas combustion, flame, ejecta, busbars and electrical coupling. The firewall result covers thermal conduction within the stated bounds.
- Aging, compression, phase changes or barrier failure that take the conductance outside its range fall outside the proof.

- The outage interval measures precision at fixed inputs. It gives no prediction error for a physical cell. Temperature recovery says nothing about damage.
- The baseline shows propagation to cell 2 at one parameter point. The gap between 0.27 and 8 W/K remains unresolved.
- The linear comparison concerns one fresh scalar tangent model at 308.15 K.

## 8. Independent checks and trust

The checker verifies each step on its full box, tests the right segment at every corridor switch and checks strict ceiling margins after the impulse maximum. It shares no implementation with the generator. For each statement it checks the schema, the inequalities and the literal study data. Normal operation also requires a reviewed digest.

The separate arithmetic tests use exact alternating partial sums of orders 32 and 33 at `-u/1024`. Taking reciprocals and squaring ten times on a finer grid brackets positive growth. These bounds test both programs and supply rates for an independent interval replay of every tube step.

The proofs depend on the stated equations, the checker, its reviewed data and the Python runtime, including integer arithmetic, fractions, JSON decoding and hashing. Tests can expose implementation mistakes. The checker itself has no formal verification.
