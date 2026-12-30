## Code submission

[[128,32,8]] CSS, weight-8, local-2d-bilayer. The maximum row weight is 7 and the score is 2048/128. Both witnesses have weight 8. The solver certificate establishes matching lower bounds.

## What frontier does this advance?

For n at most 128, distance at least 8 and row weight at most 7, the new code encodes 32 logical qubits. The best recorded CSS dimension was 30, including all layouts. The comparison uses QEC Challenge main 31ccd0826fc9 and open submissions at 2026-12-29 20:03:19 UTC. It makes no claim about priority in the literature. The repository's matched audit against `codes/128-32-7.json` held at both claims with 100,000 trials per seed, seeds 51 and 52 and pair depth 10.

## Checks

- [x] One code JSON with construction details and X and Z logical witnesses
- [x] Per-code verifier, JSON formatting and certificate schema checks
- [x] Independent exhaustive lower bounds on both sides

The construction and completeness argument are in `notes/128-32-8.md`. This submission covers code distance only.
