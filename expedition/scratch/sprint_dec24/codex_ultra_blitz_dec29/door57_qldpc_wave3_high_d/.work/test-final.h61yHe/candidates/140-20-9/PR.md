## Code submission

[[140,20,9]] CSS, weight-6, local-2d-bilayer. The maximum row weight is 6 and the score is 1620/140. Both witnesses have weight 9. The solver certificate establishes matching lower bounds.

## What frontier does this advance?

For n at most 140, distance at least 9 and row weight at most 6, the new code encodes 20 logical qubits. The best recorded CSS dimension was 16, including all layouts. The comparison uses QEC Challenge main 31ccd0826fc9 and open submissions at 2026-12-29 20:03:19 UTC. It makes no claim about priority in the literature. The repository's matched audit against `codes/140-20-6.json` held at both claims with 2,000,000 trials per seed, seeds 51 and 52 and pair depth 10.

## Checks

- [x] One code JSON with construction details and X and Z logical witnesses
- [x] Per-code verifier, JSON formatting and certificate schema checks
- [x] Independent exhaustive lower bounds on both sides

The construction and completeness argument are in `notes/140-20-9.md`. This submission covers code distance only.
