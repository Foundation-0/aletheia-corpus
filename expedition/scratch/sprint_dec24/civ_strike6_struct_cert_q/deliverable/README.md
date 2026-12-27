# StructCert-Q

StructCert-Q lets researchers check safety and failure claims for three illustrative structural models. Each certificate supplies the parameters and proof data. A separate Python program checks the inequalities over continuous time using integers and fractions.

| Certificate | What the checker proves |
|---|---|
| `seismic_survival` | From rest or anywhere in the certified ellipsoid, the isolated building stays within its limits for every measurable ground acceleration bounded by 0.756 m/s². |
| `seismic_modal_blindness` | Both linear models stay below 74% of the drift threshold. With the same pulse, the nonlinear model exceeds twice that threshold by 1.10 s. |
| `vertical_collapse_bracket` | For the 30 m drop, tilt stays below 0.1 rad within the stated safe box. A nearby range of aligned imperfections drives tilt above 0.1 rad before impact. |
| `bridge_flutter` | For the stated initial box, the bare deck is stable through 38 m/s. A tuned mass damper raises this to 47.5 m/s. The bare deck loses local exponential stability between 39.231934 and 39.231935 m/s. |

## Reproduce the checks

Run these commands from this directory with Python 3.9 or later. The programs use only the standard library.

```sh
sha256sum -c SHA256SUMS
python3 -I -B check_struct_certificate.py --all --json
python3 -I -B mutation_tests.py
python3 -I -B audit_cases.py
```

To rebuild the four JSON files in place, run `python3 -I -B struct_cert_engine.py`, then repeat the checks. The engine uses a fixed rational seed for seismic survival and solves the other matrix equations over fractions. The checker imports no engine code.

## Read the results

The checker exits with 0 only when every input passes. A rejected run exits with 1 and invalid command syntax exits with 2. To check selected files, replace `--all` with their paths.

| Status | Meaning |
|---|---|
| `ACCEPT` | The benchmark matches and the proof passes. |
| `MATH_REJECT` | A required mathematical condition failed. |
| `SCHEMA_REJECT` | The input violates the format or size limits. |
| `BINDING_MISMATCH` | The statement, digest or expected benchmark differs. |
| `EXEC_ERROR` | Verification could not finish. This counts as a test failure. |

The mutation suite tests 132 changes, checks 826 arithmetic cases and compares the JSON output in three interpreter modes. Running `audit_cases.py` separately replays all four proofs without hashing and checks the matrix signs by a second determinant calculation.

[Findings](FINDINGS.md) gives the numerical bounds. [Theorems](THEOREMS.md) defines the equations, initial states and assumptions. The parameters are illustrative. These results give no design capacity, demolition clearance or approval for a real structure.
