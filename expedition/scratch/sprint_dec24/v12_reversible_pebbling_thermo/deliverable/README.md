# When can a computation run without losing energy?

This package proves exact limits on the space, time and energy of a computation that avoids erasing data. It contains 202 theorems checked by the Lean proof assistant and a small Python program that checks certificates in exact fractions. It is written for readers who want the precise condition behind two common claims.

The first claim is that every logic gate must cost at least `kT ln 2`. The second is that a slow, reversible machine can compute for almost nothing. Each holds only under conditions, and the theorems state them.

## The model

A chain of `n` steps is a path with `n` nodes. A pebble on a node means that this intermediate result is in memory. A pebble may be placed or removed when the node before it carries one, because the result can then be recomputed or uncomputed. Removing a pebble without that support is an erasure.

A clean finish leaves only the output in memory. With `s` pebbles and no erasure it is possible at node `n` exactly when `n <= 2^(s-1)`. Within that range, and without noise, the energy loss falls below any target if the machine runs slowly enough. Beyond it, a clean finish needs erasures. With noise, no speed brings the loss to zero.

## Contents

| Path | What it is |
|---|---|
| `FINDINGS.md` | One page of results with theorem locations |
| `REVERSIBLE_PEBBLING_THERMO_REPORT.md` | Statements, examples, assumptions and sources |
| `reversible_thermo_checker.py` | The certificate checker, standard library only |
| `verify_reversible_thermo.py` | 30 genuine, 50 tampered and 6 malformed certificates, plus separate exhaustive searches |
| `receipt.json` | Results of the last run |
| `lean/ReversiblePebblingThermo.lean` | All definitions and theorems in one file, Lean core library only |
| `lean/check.sh` | Build, source scan, axiom audit of every theorem, fresh kernel replay |
| `lean_replay.txt` | Output of that script |
| `SHA256SUMS` | Checksums of every other file |

## Run it

```sh
python3 -I -B verify_reversible_thermo.py            # compare with receipt.json, about two seconds
python3 -I -B verify_reversible_thermo.py --parity   # three interpreter modes, rewrites receipt.json
(cd lean && ./check.sh)                              # about one minute
sha256sum -c SHA256SUMS
```

The Lean version is named in `lean/lean-toolchain`. The build creates a folder `lean/.lake`, which can be deleted afterwards.

## Check your own certificate

```python
from fractions import Fraction as F
from reversible_thermo_checker import check

check(("schedule", ("path", 3), False, 3, 3, [1, 2, 3, 2, 1], 5, 0))  # 'accepted'
check(("schedule", ("path", 3), False, 2, 3, [1, 2, 3, 2, 1], 5, 0))  # 'overBudget'
check(("speed", F(18), F(1, 2), F(6), F(6)))                          # 'accepted'
```

The fields of a schedule are the graph, whether erasing is allowed, the pebble budget, the output node, the moves, their number and the number of erasures. A rejected certificate names its first fault.

## Limits

The energy formulas are standard idealised models and are assumed, not derived from quantum mechanics. Moves run one after another. Nothing here was measured on a device. The report lists every assumption.
