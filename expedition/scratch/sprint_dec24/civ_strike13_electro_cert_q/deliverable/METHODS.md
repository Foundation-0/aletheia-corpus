# Methods

ElectroCert-Q checks bounds on the hydrogen fraction in a mixed anode volume. The generator proposes polynomials. An independent checker proves inequalities over each whole time interval and uses them to bound the continuous solution.

## Balance per cm² of membrane

Let `p` be absolute cathode pressure in bar, `T` stack temperature in K, `y` the anode hydrogen mole fraction and `j` current density in A/cm². The anode pressure `pa` is 1 bar. Its gas volume `V` is 1 cm³/cm². The model assumes a pure hydrogen cathode and prescribes its pressure response. It has no separate cathode inventory equation.

```text
tau_p p' = target - p
tau_T T' = Tc + a1 j + a2 j² - T
X(T)     = exp(-Ea/(R T))
N        = (m/d) [A X(T) (p - y pa) + K (p - pa)]
G        = N [(1 - eta)(1 - y) + eta y/2] - y [j/(4F) + purge]
y'       = 10 R T G / (pa V)
```

The factor 10 converts joules to bar cm³. The [SI definitions](https://physics.nist.gov/cuu/pdf/wallet_2022.pdf) give `F = e N_A` in C/mol and `R = k_B N_A` in J/(mol K). The model sets `A = 6.6e-8` and `K = 5e-12` in mol/(cm s bar), and `Ea = 21030` J/mol.

In the [Fick and Henry model](https://udspace.udel.edu/server/api/core/bitstreams/bb336711-3935-4476-b848-48f78985dea3/content#page=92), dissolved concentration is proportional to partial pressure. Diffusion depends on the concentration difference across thickness `d` in cm. We combine diffusivity and solubility in `A X(T)`. Only their product is bounded.

The Darcy term uses the total pressure difference. The multiplier `m` scales both terms of the crossover flux `N`. This is a model assumption. The checker evaluates both terms at the barriers, including the anode partial pressure `y pa`.

A recombiner consumes fraction `eta` of `N` and half as much oxygen. The oxygen source is `j/(4F)`. Net feed is `B = (1 - 3 eta/2) N + j/(4F) + purge`, where purge is nitrogen flux. The gas inventory is `n = pa V/(10 R T)`. Subtracting `y` times the total balance from the hydrogen balance gives `n y' = (1 - eta) N - y B = G`.

Outflow is `B + n T'/T`. For certificates 1 and 2 the checker bounds cooling and proves positive outflow on each interval and any claimed infinite tail. Certificates 3 and 4 take temperature as an arbitrary measurable input to the fraction equation. They prove positive feed. Physical use would also require that cooling cannot draw gas back into the anode.

## Proof over continuous time

For `y' = f(t,y)`, a continuous piecewise smooth curve `U` bounds the solution from above if it starts above it and `U' >= f(t,U)` almost everywhere. Reverse both inequalities for a lower bound. This scalar comparison uses measurability in time and a uniform Lipschitz bound in the state on the ranges used here. The right sides are smooth in the state on those ranges.

First bound pressure and temperature, then hydrogen. For `p >= pa` and `0 <= y <= 1/2`, `G` increases or stays constant with `p`, `X` and `m/d`, and decreases or stays constant with `eta`. At zero hydrogen the rate is nonnegative. Both temperature endpoints are tested in the multiplier of `G` because the sign of the balance can change.

The 12 stored tubes contain 906 time intervals. Each uses degree 6 polynomials in `s = (t - t_k)/h` with constant half-widths. The checker requires `h > 0`, continuity, the correct initial ranges and no step across a control change. It checks both differential inequalities after scaling the rate by `h`.

For a polynomial with coefficients `a_i` and degree `n`, Bernstein coefficient `k` is the sum of `a_i choose(k,i)/choose(n,i)` over `i <= k`. The checker clears positive denominators. Nonnegative coefficients imply a nonnegative polynomial throughout [0,1] because the basis functions are nonnegative and sum to one.

**Temperature dependence.** The Arrhenius factor increases with temperature and is convex where `Ea >= 2 R T`. Each thermal interval has an upper chord and a lower tangent. The checker verifies the temperature range, endpoint bounds and nonnegative tangent multiplier. It evaluates the chord at the upper temperature and the tangent at the lower one.

The generator bounds the positive exponential using Padé orders [10/10] and [11/11] at one eighth of the argument. For positive denominator and nonnegative input the error `Q exp(x) - P` has sign `(-1)^n` or is zero. Three outward-rounded squarings and a reciprocal give the negative exponential.

The checker uses integer Taylor bounds through degree 80 at scale 2^160. It rounds each term down and up. For `0 <= x <= 16` the ratio after degree 80 is at most 16/81, so the remaining sum is smaller than the last upper term for positive inputs. Taking reciprocals reverses the bounds.

**Crossings and tails.** The upper curve must stay strictly below the level through the left endpoint. The lower curve must reach the level by the right endpoint. With constant current and target, pressure and temperature stay between their final bounds and steady values. If `G <= 0` at the upper corner on the proposed ceiling, a solution below it cannot rise through it.

## 1. Ramp without shutdown

Certificates 1 and 2 start at full-load equilibrium. The checker brackets the root of `G = 0` within `y0 ± 2^-39` and requires the first interval to contain that entire bracket. Positive feed and nonincreasing crossover in `y` give a unique root. The thermal target is `Tc + 8j + j²`, with a lag of 1800 s.

For certificate 1 the target is `3 + 13.5j` bar, with a 600 s lag. The static test covers contiguous current intervals with endpoint ratio at most 1.02. It combines the largest pressure and temperature with the smallest current in each. It proves 0.85% from 0.1 to 2 and 2% from 0.05 to 2.

In the full-load linearization, pressure and temperature deviations are nonpositive and their gains are nonnegative. Let `lambda` be a positive lower bound on `-dG/dy` at equilibrium. Dropping these deviations bounds the fraction by `y_eq [1 + (j_high - j_low)/(4F lambda)]`. The checker uses the upper equilibrium endpoint and proves 0.81%.

The nonlinear tube covers 450 s. The value at 306 s proves the lower peak bound. The upper bound covers every interval and continued operation at 0.1. The exact time of the peak is unspecified.

## 2. Trip and purge

The pressure target is `2 + 3.5j` bar with a 120 s lag. Each surviving case stays below 2% through the ramp and the constant-current tail. For each breach the checker bounds pressure and temperature throughout the first trip window. It starts another tube from every possible state there with `y = 2%` and `j = 0`.

The post-trip target is 2 bar. The lower curve reaches 4% by 50 s after the trip. In a separate case with continuous purge, the checker tests `G <= 0` at 2% using the largest pressure and temperature in the trip window. Both targets are no higher than those bounds.

## 3. Pressure control and lower minimum load

The requested current `r` drives the pressure target. It is distinct from the applied current `j`. Let `w` be a pressure disturbance within ±0.5 bar and `p_m` a measurement within ±0.1 bar of actual pressure. The pressure lag is 30 s.

```text
P(r)   = min(30, max(4, 4 + 40 (r - 0.185)))
target = P(r) + w
J(p)   = -0.002029 + 0.020579 p
j      = max(r, 0.185, J(p_m + 0.1))
```

Pressure stays in [1,30.5] bar from that initial range. The measured floor is at least `J(p)` and at most `J(p + 0.2)`. The checker verifies the rated limit. For safety it uses the smaller guaranteed current `max(0.185, J(p))`.

At fixed `y` the balance is affine in each of `m`, `1/d`, `eta`, `X` and pressure on each linear piece. Relaxing `X` to [0, upper bound at 358.15 K] gives 16 vertices for the first four inputs. The checker evaluates both pressure endpoints and the point where the floor changes slope. Bernstein bounds cover every fraction from 1.9% to 4%.

The resulting inequality `y' <= -0.013616 (y - 0.019)` gives the 2% ceiling and the two entry times in `FINDINGS.md`. The checker uses 348.15 K for the slowest decay. At full pressure it proves that 0.594909 suffices. At 30.5 bar the worst corner has strictly positive `G` throughout [0,2%] at 0.594906 and every lower nonnegative current.

For absolutely continuous requests in [0.185,2] with rate bounded by 1/300 A/(cm² s), the pressure error satisfies `p - P(r) <= 4.5 + 26.5 exp(-t/30)`. Here 4.5 includes the disturbance and ramp lag. By 140 s the exponential term is at most 0.25 bar. Testing the request endpoints and 0.835 then proves `J(p + 0.2) <= r`.

After a step to a sustained 0.185, any excess pressure above 4.5 bar is at most `26 exp(-t/30)`. The measured floor at 4.5 bar requires no extra current. Integrating the excess gives at most `0.020579 × 26 × 30` C/cm², within the stated allowance of 16.37 C/cm².

## 4. Recombiner loss

The initial set is `1 <= p <= 5.5` bar and `0 <= y <= 1.05%`. The healthy balance points inward at this ceiling. The worst witness starts on the ceiling, which is an allowed initial state. The proof does not require or claim that it is a steady state.

At failure `eta` becomes zero and current stays at 0.2. The nominal pressure target falls from 5 to 1.2 bar when venting starts, with a 20 s lag. We clip the disturbed target at the anode pressure of 1 bar. The largest disturbance gives targets of 5.5 and 1.7 bar and dominates every other allowed pressure path.

The upper fraction barrier uses the thinnest membrane, largest multiplier and hottest permeability. Both temperature endpoints bound the inventory factor. The lower barrier applies to one admissible witness at constant maximum temperature with the largest disturbance. The same construction proves the two no-action crossing brackets.

Earlier venting lowers or preserves pressure and thus the fraction. A safe tube and its infinite tail cover every earlier start. A late tube gives a breach for that witness and every later start. Each critical delay is bracketed to 0.01 s.

## Independence and tests

The checker has its own statement data, arithmetic, gas balance and exponential bounds. It rejects duplicate keys and noncanonical numbers. Hash pins bind the original bytes. Without pins, alternative valid proofs can pass.

Each mutant must match one specified rejection code without pins and fail on the hash with pins. The suite rejects duplicate cases, build failures, crashes and unexpected codes. It changes the interior of each tube while preserving endpoint values and derivatives. It also rebuilds forged proofs after changing the generator, repeating the critical-value searches where needed.

The 31 controls include 28 certificate cases and three directory checks. Two internal guards have no certificate mutant reaching them. Fixed plant data and earlier range checks protect the plant domain and division denominators.
