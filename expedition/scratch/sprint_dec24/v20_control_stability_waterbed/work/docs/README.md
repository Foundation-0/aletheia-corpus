# Exact limits of feedback control

This package answers questions such as "how much delay can a control loop take?" and "does a stable output mean a stable system?" with exact conditions. Each condition is a theorem checked by the Lean 4 proof assistant. It is for readers who want the statement, a small worked example, and a way to check both on their own computer.

| Subject | Where the line lies |
|---|---|
| Steering and observing | between inputs that reach every state and inputs that leave one direction untouched |
| Stability | between modes that are safe on their own and modes that are safe under every order of switching |
| Feedback | between frequencies where a loop reduces disturbances and frequencies where it must amplify them |
| Delay, gain and actuator limits | between `K < 2`, `K < 1` and `K K + K < 1` for an integrator with 0, 1 and 2 steps of delay |

Many short summaries of these results leave out a condition. The package gives a counterexample for each such summary it found. One of them is a pair of stable modes that grow by the factor `9/4` when they alternate.

## Files

| File | Content |
|---|---|
| `FINDINGS.md` | the results on one page, with numbers and theorem locations |
| `CONTROL_STABILITY_WATERBED_REPORT.md` | models, theorems, examples and limits |
| `lean/ControlWaterbed/` | definitions and proofs |
| `lean/ControlWaterbed/Examples.lean` | counterexamples stated as theorems |
| `lean/ControlWaterbed/Checker.lean` | [[kinds]] kinds of certificates, and the proof that acceptance implies the claim |
| `lean/ControlWaterbed/Reader.lean` | reads untyped input and gives the verdict |
| `lean/ControlWaterbed/CertificateSuite.lean` | the stored inputs as lists; imports `Suite/` |
| `lean/ControlWaterbed/Suite/` | [[suite]] stored inputs, each with its verdict proved |
| `lean/check.sh` | builds the proofs from nothing and audits them |
| `lean_replay.txt` | output of that script |
| `python/check_control_waterbed.py` | a separate checker for the same certificates |
| `python/certificates.json` | [[good]] valid, [[bad]] altered and [[odd]] malformed inputs |
| `python/test_control_waterbed.py` | rebuilds the certificates, compares them with the stored files, runs the tests |
| `python/receipt.json` | results of that script |
| `SHA256SUMS` | checksums of all files |

## Run it

The Python scripts need only the standard library and take a few seconds.

```
sha256sum -c SHA256SUMS
python3 -I -B python/test_control_waterbed.py
python3 -I -B python/check_control_waterbed.py python/certificates.json
bash lean/check.sh
```

The last command needs Lean 4.37.1 (named in `lean/lean-toolchain`), up to [[mem]] GB of memory and about a minute on a computer with 16 threads. It runs at most 4 jobs at a time. It creates `lean/.lake/`, which can be deleted afterwards.

## Certificates

A certificate is a small piece of data that proves one claim about one example. This one says that an integrator with 2 steps of delay is stable with the gain `144/233`:

```
{"kind": "delay", "plant": 1, "gain": "144/233", "delay": 2, "stable": true}
```

There are three possible answers. The input is accepted, rejected with a list of named faults, or refused because it does not fit the format. In Lean, the theorem `accepted_claim` says that every accepted input proves its claim.

To check your own example, add an entry with a name and a certificate to the `genuine` list in a copy of `python/certificates.json`, then run the checker on the copy. Numbers are whole numbers or fractions such as `"3/5"` in lowest terms. Decimal numbers are refused.

## Limits

The theorems cover exact numbers and the models described in the report, mostly linear systems in discrete time. They leave out noise, rounding and errors in the model, so they do not certify a real controller.
