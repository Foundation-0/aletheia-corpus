## Code submission

[[150,30,11]] CSS, weight-8, local-2d-bilayer. The maximum row weight is 8 and the score is 3630/150. Both witnesses have weight 11. The solver certificate establishes matching lower bounds.

## What frontier does this advance?

For n at most 150, distance at least 11 and row weight at most 8, the new code encodes 30 logical qubits. The best recorded CSS dimension was 24, including all layouts. The comparison uses QEC Challenge main 31ccd0826fc9 and open submissions at 2026-12-29 20:03:19 UTC. It makes no claim about priority in the literature. The repository's matched audit against `codes/150-30-10-b.json` held at both claims with 100,000 trials per seed, seeds 51 and 52 and pair depth 10. The graph signature also occurs at codes/150-30-10-b.json. Its weight-10 logical excludes equivalence by permutation or single-qubit Clifford operations. The same triple appears at higher weight in `codes/150-30-11.json`.

## Checks

- [x] One code JSON with construction details and X and Z logical witnesses
- [x] Per-code verifier, JSON formatting and certificate schema checks
- [x] Independent exhaustive lower bounds on both sides

The construction and completeness argument are in `notes/150-30-11-b.md`. This submission covers code distance only.
