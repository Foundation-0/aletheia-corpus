# DoseCert-Q

DoseCert-Q verifies nine synthetic dosing scenarios using exact rational arithmetic. Four models cover saturable elimination, renal clearance and redistribution, competitive metabolism, and glucose response to insulin. Each certificate contains the full mathematical statement, a sequence of enclosing boxes and quantitative claims.

**For mathematical research only.** This software provides no medical advice and has no FDA clearance. Do not use it to select a dose, interpret a patient measurement or guide treatment. Acceptance establishes the stated property of a model. Some accepted certificates prove a threshold violation.

## Reproduce the results

Run from the directory containing `deliverable` with Python 3.10 or later. The scripts use the standard library and run on CPU.

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
(cd deliverable && sha256sum -c SHA256SUMS)
python3 -I -B deliverable/check_dose_certificate.py --all --json
python3 -I -B deliverable/mutation_tests.py
```

To regenerate the nine JSON files in place and check reproducibility, run

```sh
python3 -I -B deliverable/dose_cert_engine.py
(cd deliverable && sha256sum -c SHA256SUMS)
```

For a single proof, supply a path. Use `--case` to require a specific benchmark when testing a renamed copy.

```sh
python3 -I -B deliverable/check_dose_certificate.py deliverable/certificates/renal_safe.json --case renal_safe --json
```

| Exit | Verdict | Meaning |
| --- | --- | --- |
| 0 | ACCEPT | All required checks passed |
| 1 | MATH_REJECT | A proof obligation or reported bound failed |
| 2 | SCHEMA_REJECT | Malformed certificate or invalid encoding |
| 3 | BINDING_MISMATCH | A statement digest or case identity failed |
| 4 | EXEC_ERROR | Execution or file access failed |

Only exit 0 with `ACCEPT` confirms a proof. The mutation suite runs the checker as a separate process, requires matching verdicts and exit codes, and compares the complete stdout bytes under isolated, optimized and warnings-as-errors execution.

## How to audit a certificate

1. Inspect `statement` for the model, units, thresholds, parameters, starting state, schedule and time step. A scalar is a canonical rational string. A pair of rational strings in a scalar field denotes an inclusive interval. Each smooth segment gives a duration and a vector of constant rates.
2. Check `statement_sha256` against the independent pin in `check_dose_certificate.py`. The digest covers the ASCII JSON of the statement with sorted keys, no spaces and no trailing newline. The checker recognizes only the nine reviewed statements. A new benchmark requires separate review of the equations, bounds, units and verifier pin.
3. Inspect `proof.tubes`. Each path has one row per step and one interval per state coordinate. The periodic case carries two paths ordered by dose time. The checker reconstructs every endpoint from the initial state, verified boxes and scheduled jumps.
4. Compare `proof.results` with the recomputed quantities. `range` covers continuous time and `end` encloses the final state. The renal results include central concentration extrema and integrated exposure.

The checker accepts at most 1 MiB per file and limits each rational component to 64 digits. It rejects numeric JSON tokens, duplicate keys, booleans, nulls, extra proof members and noncanonical rational strings. It has no dependency on the generator. The checksum file detects changes relative to a trusted copy of the manifest. It does not authenticate its own origin.

See [Findings](FINDINGS.md) for the certified numbers and [Theorems](THEOREMS.md) for the assumptions, proof and scope of each claim.
