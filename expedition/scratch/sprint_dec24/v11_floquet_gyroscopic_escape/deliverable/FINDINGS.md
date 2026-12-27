# Findings

Periodic switching beats a static bound only through a specific resource. Each row gives the exact condition, a rational example and the theorem (file and line under `lean/FloquetEscape/`).

| Question | Exact answer | Example | Theorem |
|---|---|---|---|
| Two unstable maps, stable product? | Yes | `[3/2 1; 0 1/2]` then `[1/2 0; -1 3/2]`; the form `3x^2+2xy+y^2` shrinks by `9/16` per period | `noncommuting_escape` (`Switching.lean:237`), `noncommuting_certificate` (`Switching.lean:246`) |
| Must the maps fail to commute? | Yes if both preserve area, one stretches and the product rotates; no in general | `diag(2, 1/4)` and `diag(1/4, 2)` commute and still escape | `escape_needs_commutator` (`Switching.lean:183`), `commuting_can_escape` (`Switching.lean:254`) |
| Least commutator, area preserved | `(tr(A)^2-4)(4-tr(AB)^2) <= -4 det[A,B]` | equality iff `2 tr(B) = tr(A) tr(AB)` | `commutator_floor` (`Switching.lean:171`) |
| Alternating focusing, damping `r`, kick `k` | `(1-r)^2 <= rk < 1+r^2` | `r = k = 1/2` is on the edge that counts | `focusing_window` (`Switching.lean:307`) |
| When does no schedule help (finitely many states)? | Iff one storage function serves all modes | both sides constructive | `storage_iff_no_escape` (`Alternative.lean:133`) |
| Can switching beat the volcano peak? | Yes, `257/68` times | `3855/9826` against `30/289` per tick | `volcano_escape` (`Volcano.lean:306`) |
| What does that cost? | At least the energy swing per extra molecule | work `15/17` of the swing per cycle | `above_ceiling_costs_work` (`Catalysis.lean:306`) |
| Zero work, different energies? | No gain | equal energies break this: `gate_escape_without_work` | `zero_work_below_ceiling` (`Catalysis.lean:296`) |
| When is pulsing never better? | Iff the hazard is convex | cost is curvature times variance | `no_pulse_iff_convex` (`Pulse.lean:67`), `quadratic_slack` (`Pulse.lean:96`) |
| Best gain, hazard `j/(1+j)`, peak `J` | `(1+J)/(1+j0)`, attained | level 1, peak 3: gain 2 at duty `2/3` | `saturation_escape` (`Pulse.lean:251`) |
| Coupling `g` against two unstable directions | conserved positive form iff `ab > 0`, `q = g^2-a-b > 0`, `q^2 > 4ab` (`a, b` not both 0) | `a = b = 1`, `g = 3` | `conserved_form_iff` (`Gyroscopic.lean:146`) |
| Add ordinary damping, however weak | Orbits released from rest leave every ball | damping `1/10`: squared distance passes 100 after 247 steps | `dissipation_destroys` (`Damping.lean:109`) |
| Let the damper turn at rate `w` | All orbits settle iff `k + gw + w^2 < 0` | `k = 1`, `g = 3`, `w = -3/2` | `turning_damper_iff` (`Damping.lean:350`) |
| Does acceptance prove the claim? | Yes, for all twelve kinds | 26 accepted, 60 rejected with predicted faults | `sound` (`Checker.lean:215`), `tampered_rejected` (`Suite.lean:192`) |

## Verification

| Check | Result |
|---|---|
| Lean | 230 named theorems in 12 files; build without warnings; full replay from an empty environment; axioms `propext`, `Classical.choice`, `Quot.sound` only |
| Python | three modes, exit 0, empty error stream, identical output; 21,992 exact checks; all 48 pairs of kind and fault occur alone |

## Boundaries

Ingredients are classical (N0). The unified exact interface with machine-checked matching limits is N1, without a literature search behind it. Orbit theorems for the oscillators concern the implicit midpoint step, not continuous time.

The `4 kT` form of the work floor (`four_kT` (`Volcano.lean:258`)) assumes two properties of the logarithm. The Python checker is tested against the Lean one on 86 certificates and is not itself verified.
