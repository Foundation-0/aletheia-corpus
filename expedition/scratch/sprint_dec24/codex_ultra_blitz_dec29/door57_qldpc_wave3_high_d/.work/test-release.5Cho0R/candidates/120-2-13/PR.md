## Code submission

[[120,2,13]] CSS, weight-6, local-2d-bilayer. The maximum row weight is 5 and the score is 338/120. Both witnesses have weight 13. The solver certificate establishes matching lower bounds.

## What frontier does this advance?

For n at most 120, distance at least 13 and row weight at most 5, the new code encodes 2 logical qubits. There was no CSS entry within these limits, even allowing arbitrary layouts. The comparison uses QEC Challenge main 31ccd0826fc9 and open submissions at 2026-12-29 20:03:19 UTC. It makes no claim about priority in the literature. The repository's matched audit against `codes/120-2-12.json` held at both claims with 2,000,000 trials per seed, seeds 51 and 52 and pair depth 10. The similar check graph signature of codes/120-2-12.json does not imply equivalence. Its weight-12 logical cannot exist here.

## Checks

- [x] One code JSON with construction details and X and Z logical witnesses
- [x] Per-code verifier, JSON formatting and certificate schema checks
- [x] Independent exhaustive lower bounds on both sides

The construction and completeness argument are in `notes/120-2-13.md`. This submission covers code distance only.
