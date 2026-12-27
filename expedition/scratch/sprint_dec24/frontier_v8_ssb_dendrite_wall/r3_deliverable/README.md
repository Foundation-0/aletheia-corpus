# Reproducing the finite-thickness separator study

Python 3.10 or later, standard library only. Run from this directory.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify_r3_certificates.py
python3 -I -O -B verify_r3_certificates.py
python3 -I -B -W error verify_r3_certificates.py
```

Each verifier run takes about a minute on four cores and rewrites `r3_receipt.json`. The file must not change between modes.

To rebuild the certificates (about a minute, four processes):

```sh
python3 -I -B ssb_r3_solver.py
```

Certificate values are rounded to ten digits. A different math library could still change the last digit, so check the seal before rebuilding.

To check the Lean file, supply a built Mathlib project that uses Lean 4.34.1, with `leanchecker` in `$HOME/.local/bin`:

```sh
./replay_lean.sh path/to/mathlib-project
```

The strict replay rechecks every imported declaration and takes several minutes.

## Files

| File | Purpose |
|:--|:--|
| `FINDINGS.md` | One-page summary |
| `R3_SSB_FINITE_THICKNESS_REPORT.md` | Results, verdicts and limits |
| `ssb_r3_solver.py` | Strip kernel, skin designs, ceilings, pulses, stripping |
| `r3_certificates.json` | Solver output |
| `verify_r3_certificates.py` | Rational-arithmetic checks and 18 tampered inputs; does not import the solver |
| `r3_receipt.json` | Verifier output |
| `FiniteThicknessLimit.lean`, `replay_lean.sh`, `lean_replay.txt` | Proofs, replay script and its output |

The verifier proves statements about the tabulated kernel. It takes the kernel error allowance, the buried-crack factors and the whole-crack pulse results as inputs.
