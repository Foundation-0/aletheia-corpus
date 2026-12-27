# BatteryCert-Q

BatteryCert-Q proves statements about thermal runaway in a lumped lithium-ion battery model, using exact rational arithmetic. A generator writes certificates. A separate checker, which shares no code with it, re-proves every inequality.

**This is a mathematical study of a model with illustrative parameters.** It is not a safety approval, a fire-test substitute or design guidance for a real battery system.

## What is proved

| Certificate | Statement |
| --- | --- |
| `linear_blindness` | With degraded cooling, the linearized model never exceeds 359.82 K, below the 363.15 K onset threshold. The nonlinear model reaches 523.15 K within 28.8 hours. |
| `safe_basin` | Over a box of ambient temperature, cooling, heat input and starting state, the cell stays at or below 353.15 K for all time. |
| `outage_bracket` | Every cooling outage up to 7,440.5 s recovers. Every outage of 7,445.5 s or longer runs away, even if cooling returns. |
| `pack_baseline` | In a four-cell pack with 8 W/K gap conductance, a failed cell 1 drives cell 2 into runaway within 332 s. |
| `pack_firewall` | At 0.15 to 0.20 W/K between cells, cells 2 to 4 stay below 341.20 K for all time, at least 16.95 K under the 358.15 K limit. |

"Recovers" means reaching 323.15 K or below and staying there. The model does not assess damage. Outages through 4,741 s stay below onset, including after cooling returns.

The firewall covers any nonnegative measurable release rate in cell 1 with total energy up to 3.6 MJ. There is no peak power limit. The ambient temperature stays constant and heat transfer between cells is by conduction.

## Reproduce

Python 3.10 or later is enough. There are no other dependencies. Run from this directory.

```sh
sha256sum -c SHA256SUMS
python3 -I -B check_battery_certificate.py --all --json
python3 -I -B arithmetic_tests.py
python3 -I -B mutation_tests.py
```

The arithmetic tests compare both programs against a separate exponential bound and replay each tube step. The mutation tests run each case twice and compare the full JSON reports across interpreter modes.

Regenerating the certificates gives identical files.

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
| 3 | `BINDING_MISMATCH` | The statement, digest or expected kind does not match |
| 4 | `EXEC_ERROR` | The checker could not finish |
| 5 | `ACCEPT_UNBOUND` | The proof holds with trusted digest pins disabled |

Only exit 0 confirms a published claim. The diagnostic option `--unbound` skips trusted digest pins. It checks the mathematics before comparing the full statement with the literal study data. Both modes require an accurate statement checksum. Even a true change to a weaker claim describes a different question.

## Audit a certificate

1. Read the cell data, scenario and claims in `statement`. Numbers are strings holding integers or reduced fractions.
2. Compare its digest with `PINS` in the checker.
3. Compare the scenario, claims, cell and rate samples with the literal data beside `check_contract`.
4. Follow the check in `check_battery_certificate.py`. Each certificate kind has one function.

The checker reads ASCII JSON up to 4 MiB. It rejects duplicate keys after escape decoding, bare numbers, non-string leaves and noncanonical fractions. Each integer part is limited to 60 digits. Nesting is limited to 16 levels and the file may contain at most 100,000 commas, brackets and braces combined.

The checker bounds list lengths at 5,000, rate rows at 12 and the accumulated time denominator at 256 bits. A published filename must contain its matching kind. Use `--all` for the cross-certificate comparison.

`SHA256SUMS` detects changes to the files. It does not prove who made them.

See [FINDINGS.md](FINDINGS.md) for the numbers and [THEOREMS.md](THEOREMS.md) for the proofs, assumptions and limits.
