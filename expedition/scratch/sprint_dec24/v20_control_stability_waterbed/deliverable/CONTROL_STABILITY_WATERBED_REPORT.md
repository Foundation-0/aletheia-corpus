# Exact limits of feedback control

A feedback loop measures a system and uses the measurement to steer it. Thermostats, cruise control and power supplies work this way. This report states what such a loop can guarantee and what it cannot, for models with exact numbers.

Every statement below names a theorem checked by the Lean 4 proof assistant. Locations such as `Kalman.lean:122` are file and line under `lean/ControlWaterbed/`. "Iff" means "if and only if".

## The model

The state `x` is a list of `n` numbers. In each step it moves by `x(k+1) = A x(k) + B u(k)`, where `u` is the input, and `y(k) = C x(k)` is what a sensor shows. All entries are fractions. No rounding occurs anywhere.

A system is stable if it returns to zero from every start when the input is zero. A quadratic form `P` gives each state the number `xᵀ P x`. The form is positive if this number is above zero for all `x` except zero, and then it serves as a measure of stored energy.

## 1. Reaching and seeing states

| Statement | Theorem |
|---|---|
| Inputs reach `x` from rest in `N` steps iff `x` is orthogonal to every vector that the input misses for `N` steps | `reachable_iff` (`Kalman.lean:230`) |
| Every state can be reached iff `[B, A B, ..., A^(n-1) B]` has full row rank. More than `n` steps reach nothing new | `controllable_iff` (`Kalman.lean:250`), `reach_stops` (`Kalman.lean:242`) |
| The outputs determine the start iff the matrix with the rows `C, C A, ..., C A^(n-1)` has full column rank | `observable_iff` (`Kalman.lean:285`) |
| Transposing the first matrix gives the second one for `Aᵀ` and `Bᵀ`. So one has full rank iff the other has (Kalman duality) | `duality_transpose` (`Kalman.lean:106`), `kalman_duality` (`Kalman.lean:122`), `controllable_iff_dual` (`Kalman.lean:303`) |
| If `vᵀ A = lam vᵀ`, `vᵀ B = 0` and `v` is not zero, then `vᵀ x(k) = lam^k vᵀ x(0)` for all inputs, and some states are out of reach (Hautus) | `hautus_invariant` (`Kalman.lean:324`), `hautus_uncontrollable` (`Kalman.lean:333`) |

The energy of an input is the sum of its squares. The Gramian `W` is the sum of `A^k B Bᵀ (Aᵀ)^k`. It turns the search for the cheapest input into one linear equation.

| Statement | Theorem |
|---|---|
| Among all inputs with the same endpoint the Gramian input has the least energy, and it is the only one with that energy | `least_energy` (`Energy.lean:80`) |
| It is orthogonal to every input that leads from rest back to rest. This is the reason for the previous line | `gramInput_orthogonal` (`Energy.lean:54`) |
| The least energy is `hᵀ (y - A^N x)`, where `h` solves the linear equation. A solution exists for each target that can be reached | `least_energy_value` (`Energy.lean:94`), `least_energy_exists` (`Energy.lean:139`) |
| Every state can be reached iff `W h = 0` only for `h = 0`, with `n` terms in `W` | `controllable_iff_gramian` (`Energy.lean:154`) |

Example: a double integrator has `A = [[1, 1], [0, 1]]` and `B = [0, 1]`. To move from rest at 0 to rest at 1 it needs the energy `2` in 2 steps and `1/10` in 5 steps (`good_energy_two_steps_verdict` (`Suite/Linear.lean:89`), `good_energy_five_steps_verdict` (`Suite/Linear.lean:96`)).

### A growing mode that the output does not show

Take a plant that doubles its state in each step, followed by a filter that cancels exactly this mode: `A = [[2, 0], [1, 1/2]]`, `B = [1, 0]`, `C = [1, -3/2]`. The impulse response is `(1/2)^k`, and bounded inputs give bounded outputs. After one unit input the state still grows beyond every bound (`bounded_output_hides_growth` (`Examples.lean:41`)).

With the filter in front of the plant the input no longer reaches the growing mode, and the output shows it: from the start `(1, 0)` the output is `2^k` (`order_of_cancellation` (`Examples.lean:95`)). The general statement behind both examples is `cancellation` (`Hidden.lean:113`).

## 2. Stability

| Statement | Theorem |
|---|---|
| If `P` and `Q` are positive and `Aᵀ P A - P = -Q`, the energy shrinks by a fixed factor `1 - a` with `0 < a <= 1` in every step | `stein_contracts` (`Lyapunov.lean:75`) |
| A system is stable iff such `P` and `Q` exist | `stable_iff_stein` (`Lyapunov.lean:160`) |
| It is enough that the energy loss is the square of an output that determines the state | `stable_of_observable` (`Lyapunov.lean:174`) |
| With 2 states: stable iff `abs (tr A) < 1 + det A` and `det A < 1` (Schur, Cohn) | `schur_cohn` (`Planar.lean:227`) |
| In continuous time with 2 states: `tr A < 0` and `det A > 0` iff positive `P` and `Q` with `Aᵀ P + P A = -Q` exist (Routh, Hurwitz) | `hurwitz_iff` (`Planar.lean:333`) |

### From continuous to discrete time

A computer replaces continuous motion by steps of length `h`. The Cayley step, also called Tustin or trapezoidal rule, is `D = (1 - h/2 A)⁻¹ (1 + h/2 A)`. The forward Euler step is `1 + h A`.

| Statement | Theorem |
|---|---|
| The Cayley step turns a continuous certificate `P`, `Q` into a discrete one with the same `P` | `cayley_certificate` (`Discretize.lean:51`) |
| For every `h > 0` the Cayley step is stable iff the continuous certificate exists, for any number of states | `cayley_equivalence` (`Discretize.lean:151`), `cayley_exists` (`Discretize.lean:125`) |
| Forward Euler with 2 states is stable iff `h det A < -tr A` and `0 < 4 + 2 h tr A + h h det A` | `euler_iff` (`Discretize.lean:191`) |
| With two complex eigenvalues: stable iff `h < -tr A / det A` | `euler_iff_complex` (`Discretize.lean:208`) |
| For `A = [[-a, -b], [b, -a]]` with `a > 0`, whose eigenvalues are `-a ± b i`, the limit is `2 a / (a a + b b)`. At this length the distance to zero stays the same, and above it every nonzero motion grows without bound | `euler_spiral_regimes` (`Discretize.lean:237`) |

Example: for `-1 ± 2 i` the Euler limit is `2/5`. The Cayley step is still stable at `h = 100` (`good_cayley_long_step_verdict` (`Suite/Stability.lean:112`)).

### Switching

| Statement | Theorem |
|---|---|
| If one positive form falls under each mode, every order of switching leads to zero | `arbitrary_switching` (`Switching.lean:52`) |
| If the product of two modes has an eigenvalue beyond 1 in size, the alternation grows without bound and no common form exists | `alternate_unbounded` (`Switching.lean:75`), `no_common_certificate` (`Switching.lean:82`) |
| Let each mode have its own form with factor `r`, and let any form be at most `mu` times any other. If `mu r^T < 1`, staying at least `T` steps in each mode is safe | `dwell_time` (`Switching.lean:104`) |

The two modes `[[1/2, 4/3], [0, 1/2]]` and its transpose are both stable, with the forms `[[81, 72], [72, 401]]` and `[[401, 72], [72, 81]]`. Their product multiplies `(3, 1)` by `9/4` (`switching_paradox` (`Examples.lean:177`)).

The shortest safe stay for this pair is exactly 4 steps. Stays of 3 steps leave some motion that does not tend to zero (`shortest_stay` (`Examples.lean:191`)).

## 3. What feedback cannot do

Let `L` be the response of the open loop at one frequency, a complex number. A disturbance reaches the output with the factor `S = 1 / (1 + L)`, and sensor noise with the factor `T = L / (1 + L)`.

| Statement | Theorem |
|---|---|
| `S + T = 1`, so bounds `s` on `abs S` and `t` on `abs T` satisfy `s + t >= 1` | `sensitivity_sum` (`Sensitivity.lean:15`), `sensitivity_tradeoff` (`Sensitivity.lean:26`) |
| Both factors below `e` at the same frequency is impossible for `e <= 1/2` and possible for every `e > 1/2` | `no_double_attenuation` (`Sensitivity.lean:34`), `half_is_sharp` (`Sensitivity.lean:49`) |

### The waterbed

If the loop reacts with a delay of at least one step, `S` is a series `1 + s1/z + s2/z² + ...` (`sensitivity_starts` (`Loop.lean:24`)). Take `N` frequencies spread evenly around the unit circle, and a series with at most `N` terms.

| Statement | Theorem |
|---|---|
| The mean of `S` over the grid is 1 | `grid_mean` (`Sensitivity.lean:131`) |
| The mean of `abs S` squared is the sum of the squared terms (Parseval), so it is above 1 for every nonzero feedback | `grid_parseval` (`Sensitivity.lean:146`), `waterbed_mean_square` (`Sensitivity.lean:241`) |
| If `abs S <= e < 1` on some grid points, then `abs S > 1` on another one | `waterbed` (`Sensitivity.lean:307`) |
| With `m` of the `N` points held at `e`, some other point has `abs S >= (N - m e) / (N - m)` | `waterbed_band` (`Sensitivity.lean:272`) |
| Without a grid, and for series of any length: a bound `g` on the energy gain from disturbance to error satisfies `g > 1`, unless the loop is zero | `loop_amplifies` (`Loop.lean:46`) |

Example: the loop `L = 1 / (z - 1)` has `S = 1 - 1/z`. On four frequencies `abs S` squared is `0, 2, 4, 2`, with the mean 2 (`integrator_waterbed` (`Examples.lean:290`)).

The bound with 4 points and `S = 0` at the first one is `4/3`. The series `1, -1/3, -1/3, -1/3` has `abs S = 4/3` at the three others, so the bound is attained (`waterbed_sharp` (`Examples.lean:313`)).

### Zeros and wrong moves

A zero of a system is a number `z` at which its transfer function vanishes. The step response is the output after the input jumps from 0 to 1.

| Statement | Theorem |
|---|---|
| If the impulse response is not zero everywhere and has a real zero `z > 1`, the step response takes negative and positive values | `zero_forces_both_signs` (`Undershoot.lean:24`) |
| So a stable system with such a zero and a positive final value has a negative step response at some time | `undershoot` (`Undershoot.lean:185`) |
| If the response is at least `c` from step `m` on, the dip is at least `c / (z^m - 1)`. Settling fast makes it deeper | `undershoot_size` (`Undershoot.lean:69`) |
| With finitely many zeros, all beyond 1, the first move has the wrong sign iff their number is odd | `first_move_sign` (`Undershoot.lean:257`) |

Example: `(2 - z) / (z - 1/2)` has the zero 2 and the final value 2. Its step response starts at `-1` (`wrong_way_first` (`Examples.lean:337`)). With the single zero `1/2` the response is `1`, then `1/2` forever, without a dip (`inner_zero_no_dip` (`Examples.lean:344`)).

## 4. Delay, gain, observers and actuator limits

### Delay

The loop is `x(k+1) = a x(k) - K x(k-d)`. The conditions below are exact for all rational `a` and `K`.

| Delay | Stable iff | Theorem |
|---|---|---|
| `d = 0` | `a - 1 < K < 1 + a` | `delay_zero_iff` (`Delay.lean:37`) |
| `d = 1` | `abs a < 1 + K` and `K < 1` | `delay_one_iff` (`Delay.lean:68`) |
| `d = 2` | `abs (a - K) < 1` and `K K + a K < 1` | `delay_two_iff` (`Delay.lean:420`) |

For the integrator `a = 1` this gives `0 < K < 2`, `0 < K < 1`, and `0 < K` with `K K + K < 1` (`integrator_ranges` (`Delay.lean:426`)). For `a > 0` the ranges are nested, and for `0 < a < 2` they shrink strictly with each step of delay (`delay_nested` (`Delay.lean:515`), `delay_strict` (`Delay.lean:535`)).

Some gain stabilizes the plant `a` for all `a` without delay, for `abs a < 2` with one step, and for `abs a < 3/2` with two (`delay_limits_plant` (`Delay.lean:557`)).

The limit for two steps is not a fraction, since `K K + K = 1` has no rational solution (`golden_irrational` (`Delay.lean:465`), `no_rational_ceiling` (`Delay.lean:492`)). It is the golden ratio minus one, about 0.618.

The fractions `144/233` and `89/144` lie on both sides: the first gain is stable, the second is not (`good_delay_two_below_verdict` (`Suite/Loops.lean:32`), `good_delay_two_above_verdict` (`Suite/Loops.lean:38`)).

### Small gain and passivity

The gain of a block bounds the size of its output by the size of its input. A block is passive if it never stores more energy than the input supplies.

| Statement | Theorem |
|---|---|
| Two blocks with gains `g1 g2 < 1` in a loop: the error is at most the disturbance divided by `1 - g1 g2`. The blocks may be nonlinear and have memory | `small_gain` (`Passivity.lean:43`) |
| Two maps that stretch distances by at most `a` and `b` with `a b < 1`: the loop pulls all motions together | `contraction_loop` (`Passivity.lean:68`) |
| Two passive blocks in a negative feedback loop: the sum of their stored energies shrinks in every step. No gain condition is needed | `passive_feedback` (`Passivity.lean:124`) |

A gain product below 1 is therefore enough, but not needed. The block `x' = x/2 + u`, `y = p (x + u)` is passive and has the gain `3 p` (`lag_gain` (`Passivity.lean:243`)). Two of them in a loop lose `3/4` of the stored energy in each step, for every `p > 0` (`passive_with_any_gain` (`Passivity.lean:275`)). With `p = 1000` the product of the gains is 9,000,000.

### Observers and saturation

An observer estimates the state from the output. The controller then uses the estimate `z` in place of the state: `u = -K z`.

| Statement | Theorem |
|---|---|
| State and estimate tend to zero from every start iff `A - B K` and `A - L C` are both stable | `separation` (`Observer.lean:59`) |
| In the coordinates `x` and `x - z` the loop has the blocks `A - B K` and `A - L C` on the diagonal and zero below | `loop_triangular` (`Observer.lean:275`) |
| The rational eigenvalues of the loop are those of the two parts, and the traces of all powers add up | `loop_eigenvalues` (`Observer.lean:117`), `loop_power_traces` (`Observer.lean:314`) |

The traces of all powers determine the complex eigenvalues with their multiplicity. This is a known fact and is not proved here.

Real actuators have a limit `M`. The estimation error does not notice it (`sat_error` (`Observer.lean:353`)), but the state does.

- **A growing plant can be lost.** With `x' = a x + u`, `a > 1` and `abs u <= M`, no input helps from a start with `(a - 1) x > M` (`bounded_input_runaway` (`Observer.lean:389`)). For `u = -a x` with saturation, exactly the starts with `(a - 1) abs x < M` return to zero (`saturated_basin` (`Observer.lean:412`)).

- **A stable plant can be trapped.** With `A = [[0, 1], [-9/10, 3/10]]`, `B = [0, 1]`, `C = [1, 0]`, `K = [0, 2]`, `L = [3/10, -81/100]` and `M = 1`, the plant, `A - B K` and `A - L C` are all stable. The state runs around `(2, -4)`, `(-4, -2)`, `(-2, 4)`, `(4, 2)` forever, even with a perfect estimate (`stable_parts_cycle` (`Examples.lean:390`)).

In the second example the loop is also stable for every constant fraction of the gain between 0 and 1. Checking each fraction on its own does not detect the cycle.

## 5. Common claims that fail

| Claim | Counterexample | Theorem |
|---|---|---|
| Bounded outputs mean a stable system | the hidden mode of section 1 | `bounded_output_hides_growth` (`Examples.lean:41`) |
| Cancelling before or after the plant is the same | before: out of reach; after: out of sight | `order_of_cancellation` (`Examples.lean:95`) |
| A system without an untouched rational eigenvector can be steered everywhere | a quarter turn beside a decaying mode; the missed eigenvectors are complex | `rational_eigenvectors_miss` (`Examples.lean:115`) |
| If every state can be brought to rest, every state can be reached | a delay line without input empties itself in 2 steps. The claim holds if `A x = 0` only for `x = 0` | `rest_is_not_reach` (`Examples.lean:144`), `controllable_of_null` (`Kalman.lean:357`) |
| A stable system comes closer to zero in every step | the first step from `(0, 1)` raises the squared length from 1 to `73/36` | `stable_but_longer` (`Examples.lean:162`) |
| Switching between stable modes is stable | growth by `9/4` in 2 steps | `switching_paradox` (`Examples.lean:177`) |
| Safe switching needs one common quadratic form | `[[3/4, 0], [3/4, 0]]` and `[[0, 3/4], [0, -3/4]]` are safe in every order and have no common form | `no_form_needed` (`Examples.lean:225`) |
| Forward Euler is safe for `h < -tr A / det A` | eigenvalues `-1`, `-10`: this reads `11/10`, and the exact limit is `1/5` | `euler_limit_needs_complex` (`Examples.lean:265`) |
| A zero beyond 1 makes the first move go the wrong way | zeros 2 and 3 give the response `1, -4, 2, 2, ...` | `two_zeros_start_right` (`Examples.lean:361`) |
| A dip shows a zero beyond 1 | zeros `9/10` and `9/10` give `1, -4/5, 1/100, 1/100, ...` | `inner_zeros_can_dip` (`Examples.lean:353`) |
| More delay is always worse | `a = -1/2`, `K = 3/4` is unstable with `d = 0` and stable with `d = 1` | `delay_can_help` (`Examples.lean:371`) |
| A stable loop needs a gain product below 1 | passive blocks with any gain | `passive_with_any_gain` (`Passivity.lean:275`) |
| Stable parts stay stable under saturation | the cycle through 4 points | `stable_parts_cycle` (`Examples.lean:390`) |

Two results differ from the original plan of this work. The plan had a sharp rational gain limit for two steps of delay, which does not exist. It also had a proof that a zero beyond 1 always turns the first move around. In general such a zero only forces a wrong sign at some time.

## 6. Certificates

A certificate holds the numbers that prove one claim about one example, such as a form `P` for a stability claim. The checker recomputes everything from these numbers and returns a list of faults. An empty list means that the claim is proved.

| Kind | What acceptance proves | Theorem |
|---|---|---|
| `reach` | every state can be reached, and the transposed system can be observed | `ReachCert.sound` (`Checker/Linear.lean:24`) |
| `untouched` | one direction follows `lam^k` under every input | `UntouchedCert.sound` (`Checker/Linear.lean:50`) |
| `cancelled` | bounded outputs with a hidden growing mode | `CancelledCert.sound` (`Checker/Linear.lean:93`) |
| `energy` | the least energy for a target, and that only one input attains it | `EnergyCert.sound` (`Checker/Linear.lean:126`) |
| `stein` | stability with a decay rate | `SteinCert.sound` (`Checker/Stability.lean:31`) |
| `schur`, `hurwitz` | the stability verdict for 2 states in discrete and in continuous time | `SchurCert.sound` (`Checker/Stability.lean:50`), `HurwitzCert.sound` (`Checker/Stability.lean:71`) |
| `cayley` | the discrete certificate that follows from the continuous one | `CayleyCert.sound` (`Checker/Stability.lean:102`) |
| `euler` | whether a forward Euler step decays, keeps its distance or grows | `EulerCert.sound` (`Checker/Stability.lean:142`) |
| `switching` | two stable modes whose alternation grows | `SwitchingCert.sound` (`Checker/Stability.lean:186`) |
| `common` | safety for every order of switching | `CommonCert.sound` (`Checker/Stability.lean:212`) |
| `dwell` | safety if each mode is kept long enough | `DwellCert.sound` (`Checker/Stability.lean:239`) |
| `tradeoff` | `S + T = 1` and the price for given bounds | `TradeoffCert.sound` (`Checker/Feedback.lean:67`) |
| `waterbed` | a peak on 4 frequencies, and the bound for every response with this quiet band | `WaterbedCert.sound` (`Checker/Feedback.lean:113`) |
| `undershoot` | a positive final value and a negative value on the way | `UndershootCert.sound` (`Checker/Feedback.lean:171`) |
| `firstMove` | the sign of the first move | `FirstMoveCert.sound` (`Checker/Feedback.lean:199`) |
| `delay` | the stability verdict for 0, 1 or 2 steps of delay | `DelayCert.sound` (`Checker/Loops.lean:30`) |
| `smallGain` | gains of two blocks, and a bounded error in the loop | `SmallGainCert.sound` (`Checker/Loops.lean:151`) |
| `passive` | a loop that loses energy although the gain product is above 1 | `PassiveCert.sound` (`Checker/Loops.lean:195`) |
| `observer` | stability of the loop with an observer | `ObserverCert.sound` (`Checker/Loops.lean:234`) |
| `saturation` | two stable parts and a cycle that never ends | `SaturationCert.sound` (`Checker/Loops.lean:289`) |
| `runaway` | no bounded input stops the growth | `RunawayCert.sound` (`Checker/Loops.lean:316`) |

`Certificate.sound` (`Checker.lean:85`) joins these theorems. `accepted_claim` (`Reader.lean:403`) extends them to raw input: whatever the reader accepts is a certificate whose claim holds. `rejected_faults` (`Reader.lean:415`) says that a rejected input could be read and has at least one fault.

The suite stores 280 inputs with proved verdicts. All 87 genuine ones prove their claims (`genuine_claims` (`CertificateSuite.lean:75`)), all 132 altered ones are rejected (`tampered_rejected` (`CertificateSuite.lean:166`)), and all 61 malformed ones are refused (`malformed_refused` (`CertificateSuite.lean:302`)).

## 7. How it was checked

**Lean.** `lean/check.sh` builds all 34 files from an empty directory and treats warnings as errors. The tool `leanchecker` then rechecks every declaration, including the core library, from an empty environment. The script also reads the axioms of all 796 theorems.

- 516 theorems belong to the theory and the checker, 280 fix verdicts.

- 18 use no axiom. The others use only `propext`, `Classical.choice` and `Quot.sound`, the three standard ones.

- No proof is left open, and no library beyond the core of Lean 4.37.1 is imported.

**Python.** `python/check_control_waterbed.py` is a second checker with its own methods. It decides positivity with determinants where the Lean one completes squares, and it simulates motions where the Lean one uses formulas. It works with whole numbers and fractions only.

- Its answers match the expected ones on 87 genuine, 132 altered and 65 malformed inputs. The altered ones cover all 87 pairs of a kind and a fault tag. In 84 of these pairs the tag also occurs alone.

- On 1200 random changes of genuine certificates the Lean kernel confirms the Python answer, fault tags included: 258 accepted, 715 rejected, 227 refused.

- 6,331 exact checks compare the theorems with direct computation on small cases, such as powers of all tested matrices against the stability conditions.

- Three modes of Python (`-I -B`, `-I -O -B`, `-I -B -W error`) print identical bytes. No check relies on an `assert` statement, which the second mode would skip.

A test of the tests: 101 single changes to comparisons and logical operators were planted in the checker. The tests noticed 96 of them. Three of the others do not change any answer, and two concern the reading of files, which the full test run covers.

## 8. What is new

- **N0 (known):** the main theorems of sections 1 to 4. They are due to Kalman, Hautus, Lyapunov, Stein, Schur, Cohn, Routh, Hurwitz, Bode, Zames and others.

- **N1 (known parts, newly combined):** one development in exact fractions, the certificates with their proofs, and the exact examples. Among them are the shortest safe stay of 4 steps and the cycle under saturation in which all parts are stable.

No literature search was made for the N1 items. Some of the examples may have been published before.

## 9. Limits

- **Linear models with exact numbers.** Except for saturation and the general gain theorems, all systems are linear and do not change over time. Noise, rounding and errors in the model are left out.

- **Finite grids.** The waterbed statements hold on evenly spaced frequencies and for responses with at most as many terms as grid points. The integral over all frequencies is not treated. Within the fractions the certificates use 4 frequencies (`grid_four` (`Sensitivity.lean:364`)); the theorems allow other ordered fields with larger grids.

- **No differential equations.** Continuous time appears through certificates and step rules only.

- **Delay up to 2 steps.** Longer delays have no theorem here, and such certificates are rejected with the tag `delayNotCovered`.

- **Small systems in some places.** The conditions with trace and determinant are for 2 states. Certificates for gain and passivity use blocks with one state. The reader refuses lists with more than 40 entries and numbers with more than 60 digits.

- **The Python checker is tested, not verified.** Reading JSON text happens in Python only. The Lean reader starts from parsed data, so 4 of the malformed inputs exist only in Python.
