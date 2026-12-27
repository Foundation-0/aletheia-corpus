# How wide is the safe window for a detached tokamak divertor?

Seeding a divertor with nitrogen, neon or argon radiates the exhaust heat before it reaches the tungsten target. Too little and the target overheats. Too much and the radiating front climbs past the X-point, where this model has no stable position left. This study computes the gap between those limits for ITER-like, SPARC-like and DEMO-like conditions, and how flux expansion, species choice and power steps change it.

Start with [FINDINGS.md](FINDINGS.md) for the results in one page. [FUSION_DIVERTOR_STABILITY_REPORT.md](FUSION_DIVERTOR_STABILITY_REPORT.md) has the equations, sources, full tables and limits.

## Reproduce

Python 3.10 or newer, standard library only. No packages, no network, no GPU. Run from this directory. Both programs use up to four processes.

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS
python3 -I -B divertor_solver.py             # writes divertor_certificates.json, about a minute
python3 -I -B verify_divertor_certs.py       # writes divertor_receipt.json, under a minute
sha256sum -c SHA256SUMS                      # both files reproduce byte for byte
```

The verifier gives the same receipt under `-I -B`, `-I -O -B` and `-I -B -W error`. Both programs accept file paths as arguments if you want to write elsewhere. The solver uses floating point, so its last digits could differ on another platform. The verifier decides everything with integers.

The Lean proofs need a Lake project with Mathlib already built for Lean 4.36.0, and `leanchecker`:

```sh
./replay_lean.sh PATH_TO_LAKE_PROJECT > lean_replay.txt
```

The script compiles the file, checks the axioms of every theorem and replays the proofs in the kernel together with all imported Mathlib modules. The replay takes several minutes.

## Files

| File | Contents |
|:--|:--|
| `divertor_solver.py` | Floating-point solver: steady states, folds, front position, sensitivity, power steps, time-dependent runs |
| `divertor_certificates.json` | All solver results, plus 72 proposed steady-state boxes and 97 claims for the verifier to test |
| `verify_divertor_certs.py` | Independent exact check. Shares no code with the solver and enters the physics constants separately |
| `divertor_receipt.json` | Verifier output: enclosed steady states, decided claims, 26 refused tampered inputs |
| `DivertorStability.lean` | 19 theorems about the reduced thin-front model |
| `replay_lean.sh`, `lean_replay.txt` | Proof check script and its recorded output |
| `SHA256SUMS` | Hashes of every other file |

## What a pass means

A verified certificate shows that the stated steady state of the stated one-dimensional equations exists inside the stated box. It does not show that the equations describe a real machine. The report lists what they leave out.
