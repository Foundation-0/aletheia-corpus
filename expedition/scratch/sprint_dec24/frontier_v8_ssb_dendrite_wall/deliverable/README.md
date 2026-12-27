# Lithium cracking model for solid-state batteries

This study estimates when plating opens a lithium-filled crack in a solid electrolyte and when stripping leaves holes at the metal surface. It compares two ceramics, LLZO and LPSCl. The [results](FINDINGS.md) are conditional model estimates. The [audit](AUDIT_FINDINGS.md) gives counterexamples and tests for anyone evaluating the designs.

## Reproduce the calculations

Run these commands from this directory. The first and last commands check the files against the seal. The rebuild uses NumPy, SciPy and SymPy. Set `SSB_PYTHON` to a Python interpreter with these packages if needed. Use Python 3.10 or newer for the independent audit.

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
sha256sum -c SHA256SUMS
python3 -I -B run_all.py
python3 -I -B audit_verifier.py
sha256sum -c SHA256SUMS
```

| Files | Scope |
|:--|:--|
| `coupled_ccd_solver.py`, `independent_verifier.py` | Original calculation and second implementation, with 16 corruption tests |
| `results.json`, `profiles.json`, `verification.json` | Original tables, four detailed solutions and verification results |
| `audit_verifier.py`, `audit_receipt.json` | Independent calculation using the Python standard library, including six more corruption tests |
| `solver_probes.py`, `solver_probes.json` | Tests that call the original solver, including finer grids and a periodic boundary condition |
| `CurrentLimit.lean`, `replay_lean.sh`, `lean_replay.txt` | Nine finite theorems, offline replay script and checker output |

The rebuild checks the seal and reproduces the original three JSON files in a temporary directory. It reads Lean source for unfinished proofs. It does not compile Lean. The audit rewrites its own receipt. To regenerate the separate solver probes, run `python3 -I -B solver_probes.py` in an environment with NumPy. Numerical libraries can affect the last digits.

For offline proof replay, run `./replay_lean.sh PATH_TO_BUILT_PROJECT` with an existing Mathlib project built for Lean 4.34.1. The script needs the matching installed Elan toolchain and `leanchecker`. It uses temporary build files. The [proof notes](THEOREM_AND_LEAN_BLUEPRINT.md) distinguish the paper arguments from the Lean statements.

## Model inputs

| Quantity | LLZO | LPSCl |
|:--|--:|--:|
| Young's modulus | 150 GPa | 22 GPa |
| Poisson ratio | 0.26 | 0.33 |
| Assumed fracture toughness, MPa√m | 1.0 | 0.23 |
| Conductivity at 25 °C, S/m | 0.05 | 0.25 |
| Interface resistance at 25 °C, Ω cm² | 2 | 5 |

These are scenario inputs. The LPSCl toughness comes from a different sulfide glass. The temperature law uses 33.8 kJ/mol for both conductivity and inverse resistance. A soft layer adds 5 Ω cm² on both surfaces. The low-resistance contact replaces the kinetic resistance with 1 Ω cm². Both ratings refer to 25 °C.

The slit starts with a half-width equal to 1% of its depth. The electrolyte occupies a half-plane. Plate thickness sets the balancing tension in the original model. The independent audit also treats thickness as a second free boundary for fracture.

The stripping model assumes 1 µm voids, or 0.3 µm with the soft layer. It uses one term of the published lithium self-diffusion law. The audit lists the constants, sources and effects of this choice.

No experiment here tests grain boundaries, electronic leakage, chemical attack, fatigue, crack growth or the manufacturability of the compressed skins.
