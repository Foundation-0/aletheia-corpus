# Findings

What can feedback do, and what can it never do? Each answer is an exact condition with a machine-checked proof. Locations are file and line under `lean/ControlWaterbed/`. The system is `x' = A x + B u`, `y = C x` in discrete time, with fractions as entries.

| Question | Exact answer | Theorem |
|---|---|---|
| Which states can inputs reach? | All of them iff `[B, A B, ..., A^(n-1) B]` has full rank. Its transpose is the observability matrix of the transposed system. A left eigenvector that `B` does not touch follows `lam^k` under every input | `controllable_iff` (`Kalman.lean:250`), `kalman_duality` (`Kalman.lean:122`), `hautus_invariant` (`Kalman.lean:324`) |
| What is the cheapest input? | The Gramian input, and no other. Moving a double integrator by 1 costs `2` in 2 steps and `1/10` in 5 | `least_energy` (`Energy.lean:80`), `least_energy_exists` (`Energy.lean:139`) |
| When is a system stable? | Iff a positive form falls in every step. With 2 states: iff `abs (tr A) < 1 + det A` and `det A < 1` | `stable_iff_stein` (`Lyapunov.lean:160`), `schur_cohn` (`Planar.lean:227`) |
| Which step rules keep stability? | The Cayley (Tustin) step for every length. Forward Euler with eigenvalues `-a ± b i` iff `h < 2 a / (a a + b b)` | `cayley_equivalence` (`Discretize.lean:151`), `euler_iff_complex` (`Discretize.lean:208`), `euler_spiral_regimes` (`Discretize.lean:237`) |
| What does feedback cost? | `S + T = 1`, so `abs S + abs T >= 1`. Less than 1 on some grid frequencies forces more than 1 on another. Every nonzero loop with a delay of at least one step amplifies some signal | `sensitivity_tradeoff` (`Sensitivity.lean:26`), `waterbed` (`Sensitivity.lean:307`), `loop_amplifies` (`Loop.lean:46`) |
| What does a zero `z > 1` cost? | The step response takes both signs, so it dips below 0 before it settles at a positive value | `zero_forces_both_signs` (`Undershoot.lean:24`), `undershoot` (`Undershoot.lean:185`) |
| How much gain survives delay? | For `x' = x - K x(k-d)`: `0 < K < 2`, `0 < K < 1`, and `0 < K` with `K K + K < 1`. All plants `a` are covered | `integrator_ranges` (`Delay.lean:426`), `delay_two_iff` (`Delay.lean:420`) |
| Do observer and controller disturb each other? | Not without actuator limits: the loop is stable iff both parts are, and it has the block-triangular form with both parts on the diagonal | `separation` (`Observer.lean:59`), `loop_triangular` (`Observer.lean:275`) |

| Common claim | Counterexample | Theorem |
|---|---|---|
| Bounded outputs mean a stable system | Impulse response `(1/2)^k`, while the state grows like `2^k` | `bounded_output_hides_growth` (`Examples.lean:41`) |
| Switching between stable modes is stable, or needs a common form | `[[1/2, 4/3], [0, 1/2]]` and its transpose grow by `9/4` in 2 steps. Stays of 4 steps are safe, stays of 3 are not. Another pair is safe without a common form | `switching_paradox` (`Examples.lean:177`), `shortest_stay` (`Examples.lean:191`), `no_form_needed` (`Examples.lean:225`) |
| A zero beyond 1 turns the first move around, and only such zeros cause a dip | Zeros 2 and 3 give `1, -4, 2`. Zeros `9/10`, `9/10` give `1, -4/5, 1/100` | `two_zeros_start_right` (`Examples.lean:361`), `inner_zeros_can_dip` (`Examples.lean:353`) |
| A stable loop needs a gain product below 1 | Two passive blocks are stable in a loop with a product above any bound | `passive_with_any_gain` (`Passivity.lean:275`) |
| Stable parts stay stable when the actuator saturates | Plant, controller loop and observer are stable, and the state runs around 4 points forever | `stable_parts_cycle` (`Examples.lean:390`) |
| Two steps of delay have a sharp rational gain limit; less delay is always better | `K K + K = 1` has no rational solution. With `a = -1/2`, `K = 3/4` only the delayed loop is stable | `no_rational_ceiling` (`Delay.lean:492`), `delay_can_help` (`Examples.lean:371`) |

**Lean.** 796 theorems, 18 of them without any axiom, the others only with `propext`, `Classical.choice` and `Quot.sound`. Core library only, no build warnings, full kernel replay passed. 280 theorems fix verdicts: 87 accepted, 132 rejected, 61 refused. Record: `lean_replay.txt`.

**Python.** The separate checker gives the same verdicts and fault tags, also on 1200 random changes confirmed by the Lean kernel. All 87 pairs of kind and tag occur. 6,331 exact checks on small cases pass. Three modes print identical bytes. Record: `python/receipt.json`.

**Novelty and limits.** N0 (known): the main theorems. N1 (known parts, newly combined): the exact examples and the certificates, without a literature search. Frequencies form finite grids, there are no differential equations, and the Python checker is tested, not verified. Details: `CONTROL_STABILITY_WATERBED_REPORT.md`.
