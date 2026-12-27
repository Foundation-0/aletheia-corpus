# Exact transport, balance and dissipation

This package answers questions such as "which way of moving goods is cheapest?", "can this network be at rest?" and "how much must a clock dissipate to be precise?" with exact conditions. Each condition is a theorem checked by the Lean 4 proof assistant. It is for readers who want the statement, an example in fractions, and a way to check both on their own computer.

The four subjects share one question: when does a table of numbers come from a single potential, and what does it cost when it does not?

| Subject | With a potential | Without one |
|---|---|---|
| Moving mass at least cost | prices prove that a plan is cheapest | some rotation of used pairs saves cost |
| Jumps between states | weights balance every edge, and nothing dissipates | some cycle has a preferred direction, and dissipation is positive |
| Flows on a graph and descent of an energy | the flow is a gradient and no orbit returns | the flow circulates |
| Precision of a clock and response of a network | no current, no clock, symmetric response | precision has a minimal price |

## Files

| File | Content |
|---|---|
| `FINDINGS.md` | the results on one page, with numbers, counterexamples and theorem locations |
| `EQUILIBRIUM_TRANSPORT_DISSIPATION_REPORT.md` | definitions, theorems, examples and limits |
| `lean/EqTransport/` | definitions and proofs |
| `lean/EqTransport/Examples.lean` | common short statements that are false, each with an exact counterexample |
| `lean/EqTransport/Suite/` | {suitecerts} certificates as Lean data, each with its verdict proved |
| `lean/check.sh` | builds the proofs from nothing and audits them |
| `lean_replay.txt` | output of that script |
| `python/check_eq_transport.py` | checker for certificates in JSON |
| `python/certificates.json` | {genuine} genuine, {tampered} altered and {malformed} malformed certificates |
| `python/test_eq_transport.py` | rebuilds the certificates, compares them with the stored files, runs the tests |
| `python/receipt.json` | output of that script |
| `SHA256SUMS` | checksums of all files |

## Run it

The Python scripts need only the standard library and take a few seconds.

```
sha256sum -c SHA256SUMS
python3 -I -B python/test_eq_transport.py
python3 -I -B python/check_eq_transport.py python/certificates.json
bash lean/check.sh
```

The last command needs Lean 4.37.1 (named in `lean/lean-toolchain`) and took about one minute on four cores. It creates `lean/.lake/`, which can be deleted afterwards.

## Certificates

A certificate is a small table of numbers that proves one claim about one example. This one says that a ring of three states, with rate 2 one way and rate 1 the other, is steady, is not balanced, and dissipates `2/3`:

```
{"kind": "steady", "rates": [[0, 2, 1], [1, 0, 2], [2, 1, 0]], "weight": ["1/3", "1/3", "1/3"], "loss": "2/3", "balanced": false}
```

The checker accepts it, rejects it with a list of named faults, or refuses it because the format is wrong. In Lean, the theorem `sound` for each of the {kinds} kinds says that an accepted certificate proves its claim. The Python checker shares no code with Lean. The two are compared on every stored certificate and on {mutants} random alterations.

To check your own example, add an entry with a name and a certificate to the `genuine` list in a copy of `python/certificates.json`, then run the checker on the copy. Numbers are whole numbers or fractions such as `"3/5"` in lowest terms. Decimal numbers are refused.

## Limits

All state spaces are finite and all numbers are fractions. Nothing was fitted to data. The report lists the conditions of each theorem and what is left out.
