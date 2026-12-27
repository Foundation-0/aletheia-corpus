# One certificate interface for seven physical domains

This study lets engineers and proof authors reuse one small, machine-checked safety argument across seven unrelated problems, and shows where that stops working. It contains a Lean 4 development and an exact Python harness.

| Domain | Bound that is certified |
|:--|:--|
| Grid-forming inverters | Stored energy decays at a set rate while the current limiter is active |
| Lattice metamaterials | An isotropic pin lattice has at most one third of the Voigt modulus |
| Desalination | Work is at least the reversible minimum; membrane area has a floor |
| Solid-state batteries | Compressed skins shield cracks only up to a force budget |
| Dynamic catalysis | Slow averaging of steady rates cannot beat the static optimum |
| Fusion divertor | A two-species blend has no wider detachment window than its better parent |
| Generic reachability | Friction plus reversible motion conserves energy and never lowers entropy |

The [findings](FINDINGS.md) fit on one page. The [report](UNIVERSAL_CERT_UNIFICATION_REPORT.md) has the definitions, theorems, limits and sources.

## Run it

Standard library only, tested with Python 3.14:

```
python3 -I -B verify_universal_unification.py             # compare with receipt.json, a few seconds
python3 -I -B verify_universal_unification.py --parity    # three interpreter modes, rewrites receipt.json
```

Lean {lean}, no external packages:

```
cd lean && ./check.sh                # build, source scan, axiom audit, fresh kernel replay
cd lean && ./check.sh --no-replay    # the same without the replay
```

The build takes about half a minute on a desktop. The replay rechecks the Lean core library as well and takes several minutes.

## Files

| File | Content |
|:--|:--|
| `lean/UniversalCertUnification.lean` | All definitions and {named} named theorems in one file |
| `lean/check.sh` | Build, forbidden-token scan, axiom audit of every theorem, replay |
| `lean_replay.txt` | Output of that script, with the axioms of each theorem |
| `verify_universal_unification.py` | {acc} genuine and {rej} tampered certificates in exact arithmetic |
| `ir_checker.py` | Unmodified certificate checker from the `blood-continuum-ai` compiler-verification study |
| `receipt.json` | Verdicts, tags and counts of the harness |
| `SHA256SUMS` | Checksums of every other file |

The harness writes the programs that Lean evaluates. If the text between the two `GENERATED` marks in the Lean file differs from what the harness emits, the harness stops with an error.

## Scope

The physical premises, such as the decrease inequality of the inverter, are assumptions taken from the seven underlying studies. Nothing here was compared with an experiment.
