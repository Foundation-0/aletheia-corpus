# Exact limits of binary codes, chain complexes and matroids

This package answers questions such as "how many words can a code with this distance have?", "which cycles on a torus are real holes?" and "which number systems can represent this set of points?" with exact conditions. Each condition is a theorem checked by the Lean 4 proof assistant. It is for readers who want the statement, a small worked example, and a way to check both on their own computer.

| Subject | Where the line lies |
|---|---|
| Codes and their duals | the weights of a binary linear code fix the weights of its dual |
| Size against distance | between three upper bounds and the guarantee of the greedy code |
| Chain complexes | between cycles that bound something and cycles that do not |
| Products of two check matrices | the product is a complex for all pairs, and its homology follows from the factors |
| Decoding by bit flipping | between graphs with cycles of length 4, where it can stall, and graphs without them |
| Matroids | between fields with `2 = 0` and fields with `2 ≠ 0` |

A binary code is a set of rows of zeros and ones, chosen so that any two differ in many places. A chain complex is a pair of check matrices `X` and `Z` with `X Zᵀ = 0`. A matroid records which sets of columns of a matrix are independent, and forgets the numbers.

## Files

| File | Content |
|---|---|
| `FINDINGS.md` | the results on one page, with numbers and theorem locations |
| `REPORT.md` | definitions, theorems, examples and limits |
| `lean/CodingHomology/` | definitions and proofs |
| `lean/CodingHomology/Named.lean` | named codes and complexes with their exact parameters |
| `lean/CodingHomology/Checker.lean` | 23 kinds of certificates, and the proof that acceptance implies the claim |
| `lean/CodingHomology/Reader.lean` | reads untyped input and gives the verdict |
| `lean/CodingHomology/CertificateSuite.lean` | the stored inputs as lists; imports `Suite/` |
| `lean/CodingHomology/Suite/` | 311 stored inputs, each with its verdict proved |
| `lean/check.sh` | builds the proofs from nothing and audits them |
| `lean/lean_axioms_receipt.txt` | theorem counts, and the axioms of every theorem |
| `python/check_coding_homology.py` | a separate checker for the same certificates |
| `python/certificates.json` | 134 valid, 108 altered and 77 malformed inputs |
| `python/test_coding_homology.py` | rebuilds the certificates, compares them with the stored files, runs the tests |
| `python/mode_checks.json` | results of that script in three modes of Python |
| `SHA256SUMS` | checksums of all files |

## Run it

The Python scripts need only the standard library and take a few seconds.

```
sha256sum -c SHA256SUMS
python3 -I -B python/test_coding_homology.py
python3 -I -B python/check_coding_homology.py python/certificates.json
bash lean/check.sh
```

The last command needs Lean 4.37.1 (named in `lean/lean-toolchain`), about 6 GB of memory and two to three minutes. It creates `lean/.lake/`, which can be deleted afterwards.

## Certificates

A certificate is a small piece of data that proves one claim about one example. This one says that no code with 4 words of length 4 has distance 3, because the Plotkin bound allows only 2 words:

```
{"kind": "excluded", "length": 4, "dimension": 2, "distance": 3, "bound": "plotkin"}
```

There are three possible answers. The input is accepted, rejected with a list of named faults, or refused because it does not fit the format. In Lean, the theorem `accepted_claim` says that every accepted input proves its claim.

To check your own example, add an entry with a name and a certificate to the `genuine` list in a copy of `python/certificates.json` and run the checker on the copy. Vectors and matrix rows are lists of 0 and 1.

## What was checked

| Check | Result |
|---|---|
| Theorems | 928. 15 use no axiom, and the others use only `propext`, `Classical.choice` and `Quot.sound`, the three standard ones of Lean |
| Build | core library only, no warnings, full recheck by the kernel from an empty environment |
| Random changes | 1,200 changed certificates got the same verdict, with the same faults in the same order, from Python and from the Lean kernel |
| Small cases | 14,888 exact checks, with code that is separate from both checkers |

The main theorems are known results, and no claim of novelty is made for them. `REPORT.md` lists what is not covered.
