# Exact thresholds in epidemics, mutation and cooperation

This package answers questions such as "when does an infection die out?" and "when does a population lose its best gene sequence?" with exact conditions. Each condition is a theorem checked by the Lean 4 proof assistant. It is for readers who want the statement, a worked example in fractions, and a way to check both on their own computer.

The four subjects share one pattern. Something multiplies, something else removes it, and a sharp line separates loss from survival:

| Subject | What sits on the line |
|---|---|
| Spread between groups of people, and immunization | one case causes one new case |
| Infection with and without lasting immunity | the share of susceptible people equals `1/R`, where `R` is the number of new cases caused by one case |
| Mutation against selection | the chance of a perfect copy equals the fitness ratio of the other sequences to the best one |
| Cooperators against parasites in separate compartments | the gain from differences between compartments equals the loss inside them |

The package also finds the largest part of a catalytic network that can sustain itself from food.

## Files

| File | Content |
|---|---|
| `FINDINGS.md` | the results on one page, with numbers and theorem locations |
| `EPIDEMIC_ERROR_THRESHOLD_REPORT.md` | models, theorems, examples and limits |
| `lean/BioThreshold/` | definitions and proofs |
| `lean/BioThreshold/Suite/` | 160 certificates as Lean data, each with its verdict proved |
| `lean/check.sh` | builds the proofs from nothing and audits them |
| `lean_replay.txt` | output of that script |
| `bio_threshold_cert_checker.py` | checker for certificates in JSON |
| `certificates.json` | 51 valid, 109 altered and 36 malformed certificates |
| `verify_bio_threshold.py` | rebuilds the certificates, compares them with the stored files, runs the tests |
| `receipt.json` | output of that script |
| `SHA256SUMS` | checksums of all files |

## Run it

The Python scripts need only the standard library and take a few seconds.

```
sha256sum -c SHA256SUMS
python3 -I -B verify_bio_threshold.py
python3 -I -B bio_threshold_cert_checker.py certificates.json
bash lean/check.sh
```

The last command needs Lean 4.37.1 (named in `lean/lean-toolchain`), about 4 GB of memory and several minutes. It creates `lean/.lake/`, which can be deleted afterwards.

## Certificates

A certificate is a small table of numbers that proves one claim about one example. This one says that an infection with transmission rate `1/2` and recovery rate `1/5` settles at `3/5` of the population:

```
{"kind": "sis", "transmission": "1/2", "recovery": "1/5", "ratio": "5/2", "level": "3/5", "extinct": false}
```

The checker accepts it, rejects it with a list of named faults, or refuses it because the format is wrong. In Lean, the theorem `sound` for each of the 18 kinds says that an accepted certificate proves its claim.

To check your own example, add an entry with a name and a certificate to the `genuine` list in a copy of `certificates.json`, then run the checker on the copy. Numbers are whole numbers or fractions such as `"3/5"` in lowest terms. Decimal numbers are refused.

## Limits

The models are simple: discrete time steps, constant rates, large populations described by fractions. Nothing here was fitted to data, and the numbers are examples, not advice on real outbreaks. The report lists the conditions of each theorem.
