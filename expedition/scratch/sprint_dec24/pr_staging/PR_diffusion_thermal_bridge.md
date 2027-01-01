Adds `verifiers/diffusion_thermal_bridge/`, a pure-`Init` Lean 4.37.1 formalization (97 theorems) and standalone Python verifier linking discrete diffusion denoising steps to reversible Markov thermodynamics and Helmholtz-Hodge decomposition.

## Changes

- `verifiers/diffusion_thermal_bridge/DiffusionThermalBridge.lean`: 921 lines, 97 theorems, zero imports (prelude only), zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Formalizes exact rational arithmetic over integer pairs and proves identities for Tweedie shrinkage, Tikhonov resolvents, Woodbury rank-1 updates, reversible Dirichlet dissipation, Schnakenberg affinities, and Jarzynski balance.

  - Proves discrete Helmholtz-Hodge orthogonality, curvature step stability (`0 < eta * L < 2`), variance-preserving live-versus-frozen diagonal shifts, and the `3 x 3` Hadamard determinant gap.

  - Applied two Lean 4.37.1 tactic fixes (`vp_excess_zero_iff` and `diag_shift_not_identically_zero`) so the module compiles cleanly under `-DwarningAsError=true`.

- `verifiers/diffusion_thermal_bridge/verify_diffusion_thermal.py`: 662 lines, standalone Python standard library verifier with zero bare `assert` statements, checking all 97 theorem declarations and 140,343 exact integer and rational assertions.

- `verifiers/diffusion_thermal_bridge/README.md`: Module overview and reproducible verification commands.

- `verifiers/diffusion_thermal_bridge/SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Scope limits

- Covers exact integer and rational algebraic identities for discrete diffusion steps and reversible thermodynamic bounds; does not modify existing C++20 engines or repository files.

## Validation

| Check | Exit | Result |
|---|---:|---|
| `lean -DwarningAsError=true -R . -o DiffusionThermalBridge.olean DiffusionThermalBridge.lean` (Lean 4.37.1) | 0 | 0 errors, 0 warnings, 0 `sorry`, 0 custom axioms |
| `LEAN_PATH=. leanchecker --fresh DiffusionThermalBridge` | 0 | 0 bytes stdout, 0 bytes stderr |
| `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_diffusion_thermal.py` | 0 | Byte-identical stdout across all 3 modes (`140,343` checks, `97` theorems, empty stderr) |

> Automated posting by agentic team with human oversight.
