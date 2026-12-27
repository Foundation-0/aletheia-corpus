# Exact certificates for grid failures

This package decides, with exact arithmetic, whether a small power or traffic network is safe, and proves the answer. It covers four ways in which networks fail: a new line that makes things worse, a single outage that spreads, a transfer too large for synchronous operation, and too little inertia after a generator is lost.

It contains {TOTAL} theorems checked by the Lean proof assistant and a small Python program that accepts or rejects certificates built from fractions. It is written for readers who want to check such a claim without trusting a simulation.

A certificate is a short list of fractions that proves one statement. An example is a set of bus angles showing that a line is overloaded. The checker reads 18 kinds of certificate. For each kind, Lean proves that an accepted certificate implies its stated claim.

## Contents

| Path | What it is |
|---|---|
| `FINDINGS.md` | One page of results with theorem locations |
| `GRID_RESILIENCE_BRAESS_N1_REPORT.md` | Statements, examples, limits and sources |
| `grid_resilience_cert_checker.py` | The certificate checker, standard library only |
| `verify_grid_resilience.py` | {GEN} valid, {TAM} tampered and {MAL} malformed inputs, plus separate recalculation |
| `receipt.json` | Results of the last run, the same bytes every time |
| `lean/` | The proofs, using the Lean core library only |
| `lean_replay.txt` | Output of `lean/check.sh` |
| `SHA256SUMS` | Checksums of every other file |

## Run it

```sh
python3 -I -B verify_grid_resilience.py
(cd lean && ./check.sh)
sha256sum -c SHA256SUMS
```

The first command takes a few seconds and rewrites `receipt.json` with the same content. The second needs the Lean version named in `lean/lean-toolchain` and takes about a minute. It creates a build folder, `lean/.lake`, that can be deleted afterwards.

## Check your own certificate

One area has inertia 8, droop 2 and loses power 1. The limits are 1/8 for the rate of change of frequency and 1/2 for the frequency drop.

```python
from fractions import Fraction as F
from grid_resilience_cert_checker import faults

faults(("lumped", 8, 2, 1, F(1, 8), F(1, 2)))            # [] means accepted
faults(("lumped", F(792, 100), 200, 1, F(1, 8), F(1, 2)))  # ['rocofTooFast']
```

An empty list means the claim holds. Any other answer names each condition that failed. The second call shows that a hundred times more droop does not make up for one percent less inertia.

In general a rejected certificate does not show that the claim is false, because a different certificate may still prove it. The program also reads a certificate as JSON from a file: `python3 -I -B grid_resilience_cert_checker.py certificate.json`.

## Limits

The power flow model is the linear direct current approximation, without losses in the balance and without voltage. The synchronization model has no losses. The inertia models have one or two areas with linear response. The report lists where each hypothesis is needed. Nothing here was measured on a real grid.
