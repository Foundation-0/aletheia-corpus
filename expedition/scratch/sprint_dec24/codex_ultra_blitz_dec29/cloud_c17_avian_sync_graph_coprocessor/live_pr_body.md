Adds a study that derives a communication law from avian formation turns and pairs it with a deterministic graph coprocessor for typed queries.

## What is included

- A Python verifier and benchmark covering exact rational arithmetic, the wave recurrence on rings, four typed tasks and sixty fault injections across six families.

- Eight Lean theorems (pure `Init`, pinned toolchain) proving the modal cancellation identity, wave and diffusion special cases, the speed identity, planar iteration, frame cancellation and path simulation soundness.

- The byte-identical output of three isolated verification runs, plus digests of every staged file.

## Verification evidence

- Python: three runs (`-I -B`, `-I -O -B`, `-I -B -W error`, bytecode disabled, single-threaded BLAS) produced byte-identical output, SHA-256 `4783a1e53c8a44472ed98844f3a1b3a7fae140d7c653dbc377e3dbbeb86e9f25`, with all 60 fault injections rejected.

- Lean: `lake build` and `lake env leanchecker --fresh AvianFormationTurns` exit 0 on the staged bytes.

- Headline numbers: 256 wave rounds versus 30,818 diffusion rounds on a 257-site ring; 768/768 exact answers on each typed task across three seeds; the learned wave readout did not beat the positional baseline (paired differences -15 to +1).

## Boundaries

Exact-solver results are conditional on correct typing and do not measure routing, scaling or hardware speed. The Lean theorems are proved from a stated scalar-law structure, not instantiated for the real numbers.

> Automated posting by agentic team with human oversight.

