# Lean formalization

[FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) contributed the Lean proof with Claude Sonnet 5.6 in [PR #2874](https://github.com/1337isnot1337/solved-conjectures/pull/2874). The [submitted revision](https://github.com/1337isnot1337/solved-conjectures/commit/a87e82c4acd1f3783b01b78930c302a8654f8348) passed the [Lean audit and kernel replay](https://github.com/1337isnot1337/solved-conjectures/actions/runs/51564704636/job/159368452747).

Modules are in `lean/Conjectures/SzymanskiAlmostAll/`. The final statements are in
[Main.lean](../../lean/Conjectures/SzymanskiAlmostAll/Main.lean). The mathematics is the
repository's [written proof](PROOF.md). Szymanski posed the conjecture; the two-phase routing
through a random intermediate vertex goes back to Valiant and Brebner. Gu and Tamaki's
half-routing theorem is neither used nor formalized.

## Formalized

All in the namespace `SzymanskiRouting`. The cube has the subsets of the coordinates as vertices,
adjacent when they differ in one coordinate. A `Routing` gives some requests a simple path of
length at most $`4n/3`$, with no directed edge used twice.

- `almost_every_request`: there is an absolute constant $`C`$ such that for every $`n \ge 1`$ and
  every permutation some finite distribution on routings serves each request with probability at
  least $`1-Cn^{-1/1000000}`$. The statement only asserts that $`C`$ exists. The proof takes
  $`C\ge21`$, so its bound is positive only for $`n>21^{1000000}`$, a number with more than
  1.3 million digits. For smaller $`n`$ the Lean proof uses the empty routing.
- `Serves.exists_weighted`: from such a distribution, one routing serves the same fraction of any
  nonnegative request weights.
- `almost_every_request_card`: one routing serves at least $`(1-Cn^{-1/1000000})2^n`$ requests.
- `almost_every_partial_request`: the weighted statement for partial permutations.

## Differences from the written proof

- The random packing runs in discrete time with a small step $`\delta`$, so no continuous-time process is needed. Routes contributing to a load that exceeds its barrier after a step are discarded. The formula for the probability of selecting a fixed route is exact for this chain, and the drift estimates gain errors of order $`\delta^2`$.
- The weight lost by truncating the leg lengths is bounded by $`18/n`$ through a variance estimate, in place of the exponentially small tail. This suffices for the stated exponent.
- Estimate (3) is proved only for $`\lambda=1/200`$ and at most $`200n^5`$ resources, the case the argument uses. The arithmetic–geometric mean inequality replaces Hölder’s.

No error was found in the written proof.

## Not formalized

- Szymanski's conjecture, that all requests can be routed together, which remains open.
- The side notes: [endpoint-switch limit](ENDPOINT-SWITCH.md),
  [residual rematching](RESIDUAL-REMATCHING.md), [exchange distance](EXCHANGE-DISTORTION.md),
  [antipodal repair](ANTIPODAL-REPAIR.md), [four-start routing](FOUR-START.md) with its
  certificates, and [repetition cosets](REPETITION-COSETS.md).

A statement of the conjecture itself (no proof of the results above) is in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/pull/9450).

An agent reviewed the statements adversarially against the written proof; this is not independent human review.
