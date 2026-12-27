# Exact limits of voting, payments, matching and consensus

This package answers questions such as "which voting rules cannot be gamed?" and "how many computers are needed to agree if some of them lie?" with exact conditions. Each condition is a theorem checked by the Lean 4 proof assistant. It is for readers who want the statement, a small worked example, and a way to check both on their own computer.

| Subject | Where the line lies |
|---|---|
| Voting | between two and three alternatives: majority is fair on two, and on three only a dictator meets the usual conditions |
| Payments that make honesty pay | between paying outsiders and balancing the budget: truth and efficiency leave a surplus or a deficit |
| Matching two groups | between the side that proposes, which cannot gain by lying, and the side that receives, which sometimes can |
| Agreement despite faults | between `3f` and `3f + 1` nodes when `f` of them may lie, and between `2f` and `2f + 1` when they only crash |

Many short summaries of these results leave out a condition. The package gives a counterexample for each such summary it found, for instance an auction in which one more bidder lowers the revenue from 5 to 0.

## Files

| File | Content |
|---|---|
| `FINDINGS.md` | the results on one page, with numbers and theorem locations |
| `MECHANISM_MATCHING_CONSENSUS_REPORT.md` | models, theorems, examples and limits |
| `lean/MechanismConsensus/` | definitions and proofs |
| `lean/MechanismConsensus/Checker.lean` | 22 kinds of certificates, and the proof that acceptance implies the claim |
| `lean/MechanismConsensus/Reader.lean` | reads untyped input and gives the verdict |
| `lean/MechanismConsensus/CertificateSuite.lean` | counterexamples stated as theorems; imports `Suite/` |
| `lean/MechanismConsensus/Suite/` | @VERDICTS@ stored inputs, each with its verdict proved |
| `lean/check.sh` | builds the proofs from nothing and audits them |
| `lean_replay.txt` | output of that script |
| `mechanism_consensus_cert_checker.py` | checker for certificates in JSON |
| `certificates.json` | 62 valid, 103 altered and 63 malformed inputs |
| `verify_mechanism_consensus.py` | rebuilds the certificates, compares them with the stored files, runs the tests |
| `receipt.json` | results of that script |
| `SHA256SUMS` | checksums of all files |

## Run it

The Python scripts need only the standard library and take a few seconds.

```
sha256sum -c SHA256SUMS
python3 -I -B verify_mechanism_consensus.py
python3 -I -B mechanism_consensus_cert_checker.py certificates.json
bash lean/check.sh
```

The last command needs Lean 4.37.1 (named in `lean/lean-toolchain`), about 5 GB of memory and two to three minutes on a laptop. It creates `lean/.lake/`, which can be deleted afterwards.

## Certificates

A certificate is a small piece of data that proves one claim about one example. This one says that 7 nodes with quorums of 5 survive 2 liars, because any two quorums share 3 nodes and at least 1 honest one:

```
{"kind": "quorum", "nodes": 7, "faulty": 2, "quorum": 5, "shared": 3, "honestShared": 1}
```

There are three possible answers. The input is accepted, rejected with a list of named faults, or refused because it does not fit the format. In Lean, the theorem `accepted_claim` says that every accepted input proves its claim.

To check your own example, add an entry with a name and a certificate to the `genuine` list in a copy of `certificates.json`, then run the checker on the copy. Numbers are whole numbers or fractions such as `"3/5"` in lowest terms. Decimal numbers are refused.

## Limits

The theorems cover finite groups, exact numbers and the models described in the report. They do not say how people behave, and they are not advice on running an election, an auction or a network. A computer system that follows the consensus rules can still fail for reasons outside the model, such as late messages.
