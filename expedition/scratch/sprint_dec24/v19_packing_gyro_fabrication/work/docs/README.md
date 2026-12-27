# Packing, spinning and making, in exact numbers

This package answers questions such as "how many balls fit in a bearing?", "why does a spinning racket turn over?" and "can this part be milled, printed, or neither?" with exact conditions. Each condition is a theorem checked by the Lean 4 proof assistant. It is for readers who want the statement, an example in fractions, and a way to check both on their own computer.

| Subject | Main question | Short answer |
|---|---|---|
| Golden ratio | How badly do fractions fit it, and how well does it spread points? | No fraction fits better than `2/1`. It is never best for one fixed count, but its bound holds for all counts at once. |
| Packing and bearings | Which lattice is densest, and how many balls fit on a ring? | Hexagonal in the plane. For a ring there is a bound in fractions, which the examples reach. |
| Spinning bodies | About which axes is a spin steady? | The first and third without friction, only the third with friction. |
| Building and cutting | Which shapes can each process make? | Neither covers the other, and together they make shapes that neither makes alone. |

## Files

| File | Content |
|---|---|
| `FINDINGS.md` | the results on one page, with numbers, counterexamples and theorem locations |
| `PACKING_GYRO_FABRICATION_REPORT.md` | definitions, theorems, examples and limits |
| `lean/PackingGyroFab/` | definitions and proofs |
| `lean/PackingGyroFab/Examples.lean` | common short statements that are false, each with an exact counterexample |
| `lean/PackingGyroFab/Suite/` | <<certs>> certificates as Lean data, each with its verdict proved |
| `lean/check.sh` | builds the proofs from nothing and audits them |
| `lean_replay.txt` | output of that script |
| `python/check_packing_gyro_fab.py` | checker for certificates in JSON |
| `python/certificates.json` | <<good>> genuine, <<bad>> altered and <<malformed>> malformed certificates |
| `python/test_packing_gyro_fab.py` | rebuilds the certificates, compares them with the stored files, runs the tests |
| `python/receipt.json` | output of that script |
| `SHA256SUMS` | checksums of all files |

## Run it

The Python scripts need only the standard library and take about ten seconds.

```
sha256sum -c SHA256SUMS
python3 -I -B python/test_packing_gyro_fab.py
python3 -I -B python/check_packing_gyro_fab.py python/certificates.json
bash lean/check.sh
```

The last command needs Lean 4.37.1 (named in `lean/lean-toolchain`) and took about two minutes with four processes. It creates `lean/.lake/`, which can be deleted afterwards.

## Certificates

A certificate is a small table of numbers that proves one claim about one example. This one says that between rings of radius 2 and 3, with the inner ring turning at speed 5 and the outer one fixed, the cage turns at speed 2 and each ball at speed -10:

```
{"kind": "bearing", "inner": 2, "outer": 3, "innerSpin": 5, "outerSpin": 0, "cage": 2, "ball": -10}
```

The checker accepts it, rejects it with a list of named faults, or refuses it because the format is wrong. In Lean, the theorem `sound` for each of the <<kinds>> kinds says that an accepted certificate proves its claim. The Python checker shares no code with Lean. The two are compared on the <<certs>> stored certificates with a verdict and on <<mtot>> random alterations.

To check your own example, add an entry with a name and a certificate to the `genuine` list in a copy of `python/certificates.json`, then run the checker on the copy. Numbers are whole numbers or fractions such as `"3/5"` in lowest terms. Decimal numbers are refused.

## Limits

Solids are made of unit cubes, and building uses the six grid directions. A result about a shape says what is possible in this model, not what a certain machine will do. The report lists the conditions of each theorem and what is left out.
