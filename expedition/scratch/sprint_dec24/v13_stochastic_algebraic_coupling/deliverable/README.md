# Exact coupling of mixing Markov chains with algebraic graph invariants

A Markov chain that mixes forgets where it started. An exact algebraic fact, such as a parity or the product of a word in a group, must never be forgotten. This study proves when the two can be combined, what is lost when they are combined badly, and how to refuse contradictory input with a short proof.

It is for people who prove or check properties of systems that are part random and part exact. It contains a Lean 4 development that uses only the core library, and a certificate checker in Python that uses only exact fractions.

| Question | Answer |
|:--|:--|
| Can a strictly mixing channel keep an exact fact? | No. The best readout after `L` steps has total error at least `1 - alpha^L` |
| Which channels can? | Exactly those where some set of state pairs can never meet. One matrix power decides it |
| How should the two parts be coupled? | Side by side. The exact part has no drift and the random part keeps its law |
| What if the observations contradict each other? | A closed walk of at most `n` steps proves it |
| How wide must the interface be? | At least one message per different row of the predicate |

The [findings](FINDINGS.md) fit on one page. The [report](STOCHASTIC_ALGEBRAIC_COUPLING_REPORT.md) has definitions, theorems, limits and sources.

## Run it

Python 3.14 was used; only the standard library is needed.

```
python3 -I -B verify_hybrid_algebra.py            # rerun everything, compare with the stored files (2 s)
python3 -I -B verify_hybrid_algebra.py --parity   # the same in three interpreter modes, output compared
python3 -I -B hybrid_algebra_cert_checker.py certificates.json   # check a file of certificates
```

The last command reports 37 accepted and 70 rejected certificates and exits with status 1, because the file includes the tampered ones.

Lean 4.37.1, no external packages:

```
cd lean && ./check.sh                # build, source scan, axiom audit, fresh kernel replay (1 min)
cd lean && ./check.sh --no-replay    # the same without the replay
```

## Files

| File | Content |
|:--|:--|
| `lean/HybridAlgebra/` | Eleven files with definitions and 278 theorems |
| `lean/HybridAlgebra/Suite/` | Every certificate as a Lean term, with its verdict recomputed by the kernel (147 theorems) |
| `lean/check.sh`, `lean_replay.txt` | The Lean checks and their output, with the axioms of each theorem |
| `hybrid_algebra_cert_checker.py` | The certificate checker, usable from the command line |
| `verify_hybrid_algebra.py` | Certificates, tampering, exhaustive tests, and the writer of the Lean suite |
| `certificates.json`, `receipt.json` | All certificates, and all verdicts, tags and test counts |
| `SHA256SUMS` | Checksums of every other file |

## Scope

The theorems are about finite state spaces, finite graphs and rational probabilities. Nothing here was compared with a trained or physical system.
