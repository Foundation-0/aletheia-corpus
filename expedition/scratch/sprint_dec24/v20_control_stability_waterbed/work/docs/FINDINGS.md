# Findings

What can feedback do, and what can it never do? Each answer is an exact condition with a machine-checked proof. Locations are file and line under `lean/ControlWaterbed/`. The system is `x' = A x + B u`, `y = C x` in discrete time, with fractions as entries.

| Question | Exact answer | Theorem |
|---|---|---|
| Which states can inputs reach? | All of them iff `[B, A B, ..., A^(n-1) B]` has full rank. Its transpose is the observability matrix of the transposed system. A left eigenvector that `B` does not touch follows `lam^k` under every input | {{controllable_iff}}, {{kalman_duality}}, {{hautus_invariant}} |
| What is the cheapest input? | The Gramian input, and no other. Moving a double integrator by 1 costs `2` in 2 steps and `1/10` in 5 | {{least_energy}}, {{least_energy_exists}} |
| When is a system stable? | Iff a positive form falls in every step. With 2 states: iff `abs (tr A) < 1 + det A` and `det A < 1` | {{stable_iff_stein}}, {{schur_cohn}} |
| Which step rules keep stability? | The Cayley (Tustin) step for every length. Forward Euler with eigenvalues `-a ± b i` iff `h < 2 a / (a a + b b)` | {{cayley_equivalence}}, {{euler_iff_complex}}, {{euler_spiral_regimes}} |
| What does feedback cost? | `S + T = 1`, so `abs S + abs T >= 1`. Less than 1 on some grid frequencies forces more than 1 on another. Every nonzero loop with a delay of at least one step amplifies some signal | {{sensitivity_tradeoff}}, {{waterbed}}, {{loop_amplifies}} |
| What does a zero `z > 1` cost? | The step response takes both signs, so it dips below 0 before it settles at a positive value | {{zero_forces_both_signs}}, {{undershoot}} |
| How much gain survives delay? | For `x' = x - K x(k-d)`: `0 < K < 2`, `0 < K < 1`, and `0 < K` with `K K + K < 1`. All plants `a` are covered | {{integrator_ranges}}, {{delay_two_iff}} |
| Do observer and controller disturb each other? | Not without actuator limits: the loop is stable iff both parts are, and it has the block-triangular form with both parts on the diagonal | {{separation}}, {{loop_triangular}} |

| Common claim | Counterexample | Theorem |
|---|---|---|
| Bounded outputs mean a stable system | Impulse response `(1/2)^k`, while the state grows like `2^k` | {{bounded_output_hides_growth}} |
| Switching between stable modes is stable, or needs a common form | `[[1/2, 4/3], [0, 1/2]]` and its transpose grow by `9/4` in 2 steps. Stays of 4 steps are safe, stays of 3 are not. Another pair is safe without a common form | {{switching_paradox}}, {{shortest_stay}}, {{no_form_needed}} |
| A zero beyond 1 turns the first move around, and only such zeros cause a dip | Zeros 2 and 3 give `1, -4, 2`. Zeros `9/10`, `9/10` give `1, -4/5, 1/100` | {{two_zeros_start_right}}, {{inner_zeros_can_dip}} |
| A stable loop needs a gain product below 1 | Two passive blocks are stable in a loop with a product above any bound | {{passive_with_any_gain}} |
| Stable parts stay stable when the actuator saturates | Plant, controller loop and observer are stable, and the state runs around 4 points forever | {{stable_parts_cycle}} |
| Two steps of delay have a sharp rational gain limit; less delay is always better | `K K + K = 1` has no rational solution. With `a = -1/2`, `K = 3/4` only the delayed loop is stable | {{no_rational_ceiling}}, {{delay_can_help}} |

**Lean.** [[theorems]] theorems, [[noaxiom]] of them without any axiom, the others only with `propext`, `Classical.choice` and `Quot.sound`. Core library only, no build warnings, full kernel replay passed. [[suite]] theorems fix verdicts: [[good]] accepted, [[bad]] rejected, [[oddlean]] refused. Record: `lean_replay.txt`.

**Python.** The separate checker gives the same verdicts and fault tags, also on [[mutants]] random changes confirmed by the Lean kernel. All [[pairs]] pairs of kind and tag occur. [[scans]] exact checks on small cases pass. Three modes print identical bytes. Record: `python/receipt.json`.

**Novelty and limits.** N0 (known): the main theorems. N1 (known parts, newly combined): the exact examples and the certificates, without a literature search. Frequencies form finite grids, there are no differential equations, and the Python checker is tested, not verified. Details: `CONTROL_STABILITY_WATERBED_REPORT.md`.
