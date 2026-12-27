# Eight-coil quasi-axisymmetric stellarator: coils, theory, and an independent check

This directory holds a vacuum stellarator coil set with 8 coils of 2 shapes, the conventional 16-coil sets it is compared with, the near-axis theory behind the study, and a separate field-line code that checks all of it from the coil points alone.

Lengths are in units of the major radius (R0 = 1 m, B0 = 1 T). All sets have two field periods, aspect ratio 5.91 and edge rotational transform 0.42.

## Run it
```
python3 -I -B run_all.py
```
Needs numpy, scipy and sympy, CPU only. It checks file hashes, re-runs every part in a temporary directory, compares the results with the shipped JSON, and exits non-zero if anything fails.

## Files
| file | purpose |
|---|---|
| `coils/*.json` | coil points in metres and currents in amperes, 96 points per coil |
| `coils/solver_states.json` | solver unknowns for the five single-stage sets, to restart the optimizer |
| `near_axis_theory.py` | symbolic derivation to second order, exact identities, numerical solver checked against pyQSC values |
| `single_stage_solver.py` | the optimizer: coils, currents and magnetic surfaces solved together |
| `coil_optimizer_and_biot_savart.py` | `evaluate`, `montecarlo`, and `optimize NAME SECONDS` |
| `independent_fieldline_verifier.py` | reads coil JSON only; DOP853 tracing; shares no code with the files above |
| `flat_b20_axis.json` | magnetic axis with almost constant second-order field strength |
| `verification_results.json`, `montecarlo_results.json` | shipped outputs |
| `FINDINGS.md` | results, comparison table, limits |
| `THEOREM_AND_LEAN_BLUEPRINT.md` | theorem statements, proofs, Lean 4 lemma list (not compiled) |

## Reading the numbers
`f_QS` is the rms part of |B| on a surface that breaks quasi-axisymmetry, divided by the rms of |B|. It is measured along a traced field line in Boozer angle. `well` is the relative drop of V' from axis to edge; positive means a magnetic well.

## Check your own coils
```
python3 -I -B independent_fieldline_verifier.py my_coils.json
```
The file needs `name`, `nfp`, `fieldline_start_R_m` (four equally spaced start radii in the Z = 0 plane, innermost first) and `coils`, each with `name`, `current_A` and `points_m`.
