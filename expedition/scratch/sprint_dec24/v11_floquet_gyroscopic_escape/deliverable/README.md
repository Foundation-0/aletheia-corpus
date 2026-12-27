# When switching beats a static bound, and when it cannot

This package decides, with exact arithmetic, whether periodic switching, pulsing or a gyroscopic force can beat the best constant setting of a system. It contains 230 theorems checked by the Lean proof assistant and a small Python program that accepts or rejects certificates built from fractions. It is written for readers who want to check a claim of the form "switching helps" without trusting a simulation.

A certificate is a short list of fractions that proves one statement. An example is a quadratic form that shrinks along every trajectory. The checker reads twelve kinds of certificate. For each kind, Lean proves that an accepted certificate implies its stated claim.

## Contents

| Path | What it is |
|---|---|
| `FINDINGS.md` | One page of results with theorem locations |
| `FLOQUET_GYROSCOPIC_ESCAPE_REPORT.md` | Statements, examples, limits and sources |
| `floquet_cert_checker.py` | The certificate checker, standard library only |
| `verify_floquet_escape.py` | 26 valid, 60 tampered and 13 malformed inputs, plus separate recalculation |
| `receipt.json` | Results of the last run, the same bytes every time |
| `lean/` | The proofs, using the Lean core library only |
| `lean_replay.txt` | Output of `lean/check.sh` |
| `SHA256SUMS` | Checksums of every other file |

## Run it

```sh
python3 -I -B verify_floquet_escape.py
(cd lean && ./check.sh)
sha256sum -c SHA256SUMS
```

The first command takes about two seconds and rewrites `receipt.json` with the same content. The second needs the Lean version named in `lean/lean-toolchain` and takes under a minute. It creates a build folder, `lean/.lake`, that can be deleted afterwards.

## Check your own certificate

```python
from fractions import Fraction as F
from floquet_cert_checker import faults

faults(("window", F(1, 2), F(1, 2)))       # [] means accepted
faults(("window", F(1, 2), F(499, 1000)))  # ['belowWindow']
```

An empty list means the claim holds. Any other answer names each condition that failed. A rejected certificate does not show that the claim is false, because a different certificate may still prove it.

## Limits

The models are small: maps of the plane, one catalytic site, one stored quantity, and two coupled oscillators. The report lists where each hypothesis is needed and gives a counterexample when it is dropped. Nothing here was measured on a device.
