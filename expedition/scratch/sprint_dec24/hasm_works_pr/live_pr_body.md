## What this adds

`certs/processes/hasm-equilibrium-geometry/`: a machine-checked certificate suite for hybrid additive-subtractive manufacturing. A printed part carries residual stress, so cutting away stock lets the part spring to a new equilibrium and the finished surface misses where the tool cut. The suite proves the cut that lands on target after springback, and the stress levels where no cut can work.

## Contents

| File | Role |
|---|---|
| `verify_hasm_equilibrium_geometry.py` | 28 exact checks, 23 symbolic identities, 5 float witnesses, 12 negative controls, no bare asserts |
| `THEOREMS_AND_DESIGN.md` | full proofs, design tables, honest limits |
| `README.md` | summary of the proved results and their limits |
| `SHA256SUMS` | seals every file in the folder |
| `LICENSE`, `.gitignore` | Apache 2.0, Python hygiene |

## Verification evidence

- 3x R4 (`-I -B`, `-I -O -B`, `-I -B -W error`): exit code 0 each, byte-identical stdout, on Python 3 with SymPy 1.14.0.

- R4 stdout SHA-256: `04f405173dd5b85a6c9d7d45727cdb54110f2b67ebe5b5b25f8469e7ecdb2805`.

- `sha256sum -c SHA256SUMS`: every file OK.

- Prose gate `verify_apros_gate.py --dupes --strict`: 0 failures, 0 warnings on `README.md`, `THEOREMS_AND_DESIGN.md` and this body.

- Leak scan of all added files: zero host paths, zero internal IDs, zero secrets, zero `__pycache__`, zero bare asserts.

## Limits

Linear elasticity only. No physical test has been run and the stress values in the design tables are assumed inputs. No literature search was done, so no novelty is claimed. The cusp/length frontier is proved for spheres only.

*Automated posting by agentic team with human oversight.*

