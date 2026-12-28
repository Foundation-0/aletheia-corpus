# Receipt: binary codes, CSS homology, hypergraph products, matroids

Status: complete and sealed, awaiting the blinded audit. Nothing was committed, pushed or opened as a PR.

## Lean 4.37.1, core library only
| Item | Result |
|---|---|
| Modules | 37 (plus `lakefile.lean`) |
| Theorems | 928: 617 theory, 311 certificate verdicts |
| Axiom-free | 15; the other 913 use only `propext`, `Classical.choice`, `Quot.sound` |
| Forbidden axioms or words | 0 |
| `lake build --wfail` | exit 0, 0 warnings (77 jobs) |
| `leanchecker --fresh -v CodingHomology` | exit 0 |
| `#print axioms` | run on all 928; record `deliverable/lean/lean_axioms_receipt.txt` |

The earlier figure of 609 was a count of the unfinished sources. The theory grew by one helper (`rows_agree`, replacing
`same_entries`) and three suite theorems; the 311 verdict theorems are new. The unfinished module was `Named.lean`
(5 failing `decide` goals, fixed); `Pascal.lean` already compiled.

## Python, standard library only
| Item | Result |
|---|---|
| Stored certificates | 134 accepted, 108 rejected, 77 refused; 23 kinds, all 61 kind and fault pairs occur |
| Random changes, Lean kernel against Python | 1200 of 1200 equal, including fault order (191 accepted, 698 rejected, 311 refused) |
| Negative control | one wrong expected verdict makes Lean fail |
| Separate small-case checks, 6 pillars | 14,888 |
| Three modes | exit 0, identical bytes; checker stdout `9470a5355050d8cf...`, tests stdout `d78c560f612dfdf0...` |
| `mode_checks.json` sha256 | `15ef1138696cdc53450d3d821090d3fc0a57fd6cf9689e347b83231534a87639` |
| Asserts, floats, `eval`/`exec`/`pickle`/`shell` | 0, tested on the syntax tree |

## Documents and seal
| Item | Result |
|---|---|
| Prose gate `--dupes --strict` | README, FINDINGS, REPORT: 0 failures, 0 warnings each |
| Clean copy in `/tmp` | build, kernel replay, audit, 1200 comparisons and 3-mode tests passed; copy deleted |
| `SHA256SUMS` | 50 files, all verified; sha256 of the list `638afa19b294c9f4...` |
| `.lake`, `__pycache__`, `/home/` paths, internal IDs, em dashes | 0 |

## Difference from the specification
- The specification asks for `regular` strictly inside `binary` and `ternary` together. That is false: `regular_iff` proves
  equality (Tutte). Proved instead: regular is strictly smaller than each class, and neither class contains the other.

## Limits
- N0: the main theorems are known. N1: certificates and examples, without a literature search.
- Hamming, Plotkin, Gilbert-Varshamov, MacWilliams and bit flipping are for F2 only.
- General products have distance lower bounds; exact distances only for toric, planar, code times path, and named examples.
- Integer-lift results are for 3 rows. Total unimodularity implying regularity in general is not proved.
- Bit flipping: one round, few worst-case errors; no noise model, threshold or circuit.
- The parity test runs the Lean verdict in the kernel on parsed data. The JSON reader is outside the proofs, and 8 of the
  77 malformed texts are tested in Python only. The Python checker is tested, not verified.
