# Grid-Cert-Q

This package certifies fault ride-through and loss of synchronism in idealized
grid-forming inverter models. The two single-inverter controllers share the same
current ceiling and the same local eigenvalues. Their critical clearing times
fall in disjoint one-millisecond intervals.

| Benchmark | Every clearing time certified safe | Certified failure |
|---|---|---|
| Droop | 0 through 111 ms | 112 ms |
| Angle reserve with additional damping | 0 through 186 ms | 187 ms |
| Four-bus mesh, three inverters | 0 through 60 ms | No upper bound tested |
| Nine-bus adaptation, three inverters | 0 through 60 ms | No upper bound tested |

The guaranteed CCT gain exceeds 66.07%. The two network cases include a
grounded three-phase fault, a line opening and a verified post-fault decay
rate of at least 4 per second in relative-angle coordinates.

## Reproduce the checks

Use Python 3.10 or later with its standard library. The recorded run used
Python 3.14.8. From the directory containing this file, run the following
commands on CPU.

```sh
export CUDA_VISIBLE_DEVICES=""
sha256sum -c SHA256SUMS
python3 -I -B check_grid_certificate.py --all --json
python3 -I -O -B check_grid_certificate.py --all --json
python3 -I -B -W error check_grid_certificate.py --all --json
python3 -I -B check_grid_certificate.py certificates/mesh9.json --json
```

To regenerate the six JSON files, exercise the arithmetic regressions and
run the isolated adversarial tests, use the full runner.

```sh
python3 -I -B run_grid_benchmarks.py
```

Its three stages can also be run separately.

```sh
python3 -I -B engine_tests.py
python3 -I -B generate_grid_certs.py
python3 -I -B mutation_tests.py
```

The generator uses floating-point proposals for network equilibria and
metric matrices. Proposals can vary between math libraries. The manifest
describes the distributed bytes. The checker uses only integer and rational
arithmetic and requires no generator files. It independently solves the
network, encloses every step and proves the terminal or escape inequalities.

## Reading a result

The checker writes one JSON object to standard output. The summary reports
the clearing duration T and the final time of the explicit tube from fault
inception. The certified region accounts for subsequent motion in safe cases.
The unsafe end time bounds when a full pole slip has already occurred.

| Exit | Status | Meaning |
|---|---|---|
| 0 | ACCEPT | Proof verified |
| 1 | MATH_REJECT | Benchmark mismatch or failed proof obligation |
| 2 | SCHEMA_REJECT | Invalid syntax, structure, token or invocation |
| 3 | EXEC_ERROR | File access or unexpected execution error |

The closed suite binds each raw model to a canonical JSON SHA-256 digest.
The digests exclude all times, steps, admittances and proof data. The
`--all` option verifies the six named files and checks their bracket relation.
The mutation runner also checks the exact JSON inventory. Pass an individual
path to check a replacement proof for one of the four supported models.
Use reduced rational strings for proof scalars. Each step stores
`[duration, method, enclosure, endpoint]` with integer box endpoints in
units of 2^-60. Floating JSON numbers and duplicate keys are rejected.

Read [the mathematical statements](THEOREMS.md) for proofs and assumptions,
[the engine audit](AUDIT_R1_ENGINE.md) for primitive-level reasoning and
[the measured findings](FINDINGS.md) for timings and parity. The network
data describe inverter benchmarks with static loads. These model certificates
do not authorize protection settings or establish real-equipment compliance.
