# Exact certificates for rigid frames, prestress, buckling and straight falls

This project checks facts about frames of bars and joints with exact fractions. It answers questions such as: is this frame rigid, does tension stiffen it, at which load does a column buckle, and does a falling frame drift sideways? It is for readers who want a proof they can rerun.

The proofs are written in Lean 4, a language in which a small program (the kernel) checks every step. They use nothing outside Lean's own core library. A Python checker with no dependencies reads the same certificates.

## Words used here

| Word | Meaning |
|---|---|
| Flex | A way to start moving the joints without changing any bar length to first order, other than moving the whole frame |
| Self-stress | Forces in the bars that balance at every joint without any load |
| Prestress | A self-stress that is really present, like the tension in a bicycle wheel |
| Certificate | A list of fractions that proves one claim about one example |
| Fault | The name of a check that a certificate fails |

## Files

| Path | Content |
|---|---|
| `FINDINGS.md` | The results on one page |
| `RIGIDITY_PRESTRESS_COLLAPSE_REPORT.md` | Statements, examples, corrections and limits in full |
| `certificates.json` | 52 genuine and 68 tampered certificates, and 22 malformed inputs |
| `rigidity_collapse_cert_checker.py` | The Python checker |
| `verify_rigidity_collapse.py` | Runs all tests and compares Python with Lean |
| `receipt.json` | Result of the tests in three Python modes |
| `lean/` | The Lean project: 22 modules, 543 theorems |
| `lean_replay.txt` | Full output of `lean/check.sh` |
| `SHA256SUMS` | Checksums of all other files |

## Run it

```
sha256sum -c SHA256SUMS
python3 -I -B verify_rigidity_collapse.py
bash lean/check.sh
```

The Python tests take about ten seconds. The Lean check took under two minutes on a 16-core machine. It needs `elan`, which fetches Lean 4.37.1. It writes a build folder `lean/.lake`, which can be deleted afterwards.

`lean/check.sh` does four things. It searches the sources for forbidden words such as `sorry`. It builds everything and stops at any warning. It lets the kernel recheck every declaration, core library included, with `leanchecker --fresh`. It prints the axioms behind each of the 543 theorems and accepts only Lean's three standard ones.

## Check your own certificate

```
python3 -I -B rigidity_collapse_cert_checker.py my_certificate.json
```

The exit status is 0 for accepted, 1 for rejected and 2 for refused. This example claims that two links with springs of stiffness 3 and length 2 buckle at load 7/2:

```json
{"kind": "column", "size": {"n": 1},
 "data": {"spring": "3", "link": "2", "load": "7/2",
          "evidence": {"case": "buckled", "shape": ["1"]}}}
```

Fractions are strings in lowest terms. Decimal numbers are refused, so nothing is ever rounded. The twelve kinds and their fields are listed in `SCHEMA` at the top of the Python checker.

## What to trust

An accepted certificate is a proof only through Lean: each kind has a theorem `sound` in `lean/RigidityCollapse/Checker.lean` which says that an empty fault list implies the claim. The Python checker is a second program written after the Lean one. It is tested, not proved.

A rejected certificate shows that this evidence fails. It does not show that the claim is false.

The certificates were found by exact row reduction. That script is not included, because neither checker relies on where a certificate comes from.

The models are simple: point masses, rigid links, exact time steps. Do not use them to plan work on a real structure.
