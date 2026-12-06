# W6 verification receipt

At `lam = 0`, the last document determines the final state, regardless of the initial state or the size, order and transition gains of the prefix. This also erases a needed first hop: no readout of the state after the second reset can recover it. A bridge works by explicitly carrying the first clean state into the replay, not by extracting it from the erased history.

## Lean certificate

Lean 4.36.0, implicit `Init` only. **101/101 theorems have axiom set `[]`**: 63 original, 19 merged from the scratch proofs, 19 additional. The declaration names, audit commands and printed results match in order, with no missing, extra or duplicate entries.

| Command | RC | Result |
|---|---:|---|
| `lake build` | 0 | Both targets built; 0 warnings |
| `lake env lean VerifyAxioms.lean` | 0 | 101 instances of `does not depend on any axioms` |
| `lake env leanchecker --fresh SSMLambda0Cert` | 0 | Certificate passed |
| `lake env leanchecker --fresh VerifyAxioms` | 0 | Audit module passed |

- **Leakage:** the scalar and pointwise diagonal-vector reset laws require no bound on the transitions. A unit write followed by `m` doublings gives a nonzero difference of `2^m` at `lam = 1` and exactly `0` at `lam = 0`, including `m = 0`. For `m = 12` the contrast is `4096` versus `0`.
- **Retrieval:** `cleanSum_perm` covers any permutation of independently evaluated notes. The replay theorem ranks supplied scores descending, breaks ties by ascending ID, and bundles the first `k` notes with the query. It fixes that replay and allows the entire preceding corpus to change. It does not assert that arbitrary order *within* a replay is harmless.
- **Two hops:** the concrete first documents produce `3` and `2`; the second applies `2*h + 1`. Bundling gives `7` versus `5`, as does replacing the first document with its one-write summary. Changing distractors alone changes neither answer. Resetting *between* documents gives `1` in both cases.

## Exact Fraction oracle

| Probe | Exact result |
|---|---|
| Scalar and dense 8-by-8 affine decomposition | Residuals `0`, `0` |
| Equal-product document perturbations, tail prediction at `lam = 1, 1/2, 1/10` | Maximum residual `0` at each retention; predicted perturbations nonzero |
| Last-document reset after 12 explosive distractors | Residual `0` |
| Rational BM25 top two over all 24 input orders | IDs `[2, 4]` every time; state drift `0` |
| Two-hop edge probe | Inter-document reset: state difference `0`; bundled two-read output difference `1` |

## Paired benchmark

Counts are correct answers out of **480 per cell** (seeds 0-11, 40 episodes each, dimension 16, eight steps per note). Full-precision margins, norms and drift are in `w6_results.json`.

**Single document.** `K` counts all documents. The last column reverses the corpus before retrieval; both clean BM25 arms had exactly zero maximum logit drift in every row.

| K | Transition | Full, unreset | Random, reset | BM25, unreset | BM25, clean | Reversed BM25, clean |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 0.985 | 282 | 114 | 478 | 480 | 480 |
| 4 | 1.015 | 291 | 114 | 452 | 480 | 480 |
| 16 | 0.985 | 120 | 67 | 437 | 480 | 480 |
| 16 | 1.015 | 104 | 68 | 135 | 480 | 480 |
| 64 | 0.985 | 38 | 32 | 370 | 480 | 480 |
| 64 | 1.015 | 60 | 29 | 60 | 480 | 480 |

**Two hops.** `K` now counts distractors *in addition to* the two relevant notes. The decoder is the same in every arm. Single-note retrieval and inter-note reset each produced 480/480 null reads per row: their correct counts come from the tie rule, not chain recovery. The bridge has both oracle notes and resets before the pair, not between them.

| K | Transition | BM25, one note | Oracle pair, reset between | Full, unreset | Oracle pair, bridged |
|---:|---:|---:|---:|---:|---:|
| 16 | 1.015 | 41 | 41 | 49 | 480 |
| 64 | 1.015 | 34 | 34 | 29 | 480 |

## Python verification

Each isolated run used unchanged source copies. The check output was compared byte for byte with the pre-existing 12,277-byte JSON, SHA-256 `3402e4fdf732a71a6691421da4308ea90cc46571a72ee12f21c86c9d772e2274`. The unittest runner wrote its report to stdout so interpreter stderr was measured separately.

| Flags | `--check` / tests RC | Tests passed | Stderr (check / tests) | Peak RSS, KiB (check / tests) |
|---|---|---:|---:|---:|
| `-I -B` | 0 / 0 | 9/9 | 0 B / 0 B | 17,160 / 17,564 |
| `-I -O -B` | 0 / 0 | 9/9 | 0 B / 0 B | 17,524 / 17,396 |
| `-I -B -W error` | 0 / 0 | 9/9 | 0 B / 0 B | 17,308 / 17,644 |

Peak Python RSS across the six children: **17,644 KiB** (Linux `wait4`, per process). Both Python sources have zero bare `assert` statements and zero absolute home-directory literals; no `__pycache__` was produced. **R5: 6/6 injected faults caught** with their expected codes: nonzero-retention leakage, permutation drift, state overflow, dimension mismatch, unflagged chain erasure and invalid decay or empty input.
