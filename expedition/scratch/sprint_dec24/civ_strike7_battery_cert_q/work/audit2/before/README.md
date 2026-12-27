# BatteryCert-Q

BatteryCert-Q proves statements about thermal runaway in a lumped lithium-ion battery model, using exact rational arithmetic. A generator writes certificates. A separate checker, which shares no code with it, re-proves every inequality.

**This is a mathematical study of a model with illustrative parameters.** It is not a safety approval, a fire-test substitute or design guidance for a real battery system.

## What is proved

| Certificate | Statement |
| --- | --- |
| `linear_blindness` | With degraded cooling, the linearized model never exceeds 359.82 K, below the 363.15 K onset threshold. The nonlinear model passes 523.15 K within 28.8 hours. |
| `safe_basin` | Over a box of ambient temperature, cooling, heat input and starting state, the cell stays at or below 353.15 K for all time. |
| `outage_bracket` | Every cooling outage up to 7,440.5 s recovers. Every outage of 7,445.5 s or longer runs away, even if cooling returns. |
| `pack_baseline` | In a four-cell pack with a thin gap, a failed cell 1 drives cell 2 into runaway within 332 s. |
| `pack_firewall` | With a thermal barrier, cells 2 to 4 stay below 341.20 K for all time, at least 16.95 K under the 358.15 K limit. |

"Recovers" means that the temperature returns to normal. The cell can pass the onset threshold on the way and be permanently damaged. The longest outage certified to stay below onset is 4,741 s.

## Reproduce

Python 3.10 or later is enough. There are no other dependencies. Run from this directory.

```sh
sha256sum -c SHA256SUMS
python3 -I -B check_battery_certificate.py --all --json
python3 -I -B mutation_tests.py
```

Regenerating the certificates gives identical files:

```sh
python3 -I -B battery_cert_engine.py
sha256sum -c SHA256SUMS
```

## Verdicts

| Exit | Verdict | Meaning |
| --- | --- | --- |
| 0 | `ACCEPT` | The proof holds and the statement matches a reviewed digest |
| 1 | `MATH_REJECT` | An inequality fails |
| 2 | `SCHEMA_REJECT` | The file is malformed |
| 3 | `BINDING_MISMATCH` | The statement is not one of the reviewed ones |
| 4 | `EXEC_ERROR` | The checker could not finish |
| 5 | `ACCEPT_UNBOUND` | The proof holds, but `--unbound` skipped the digest check |

Only exit 0 confirms a published claim. Use `--unbound` to test the mathematics on an edited statement.

## Audit a certificate

1. Read `statement`. It holds the cell data, the scenario and the claims, with units in the field names. Every number is a string holding an integer or a reduced fraction.
2. Compare its digest with `PINS` in the checker. The pins record which statements were reviewed.
3. Follow the check in `check_battery_certificate.py`. Each certificate kind has one function.

`proof` contains search output only. A wrong entry can cause a rejection but cannot make a false statement pass.

`SHA256SUMS` detects changes to the files. It does not prove who made them.

See [FINDINGS.md](FINDINGS.md) for the numbers and [THEOREMS.md](THEOREMS.md) for the proofs, assumptions and limits.
