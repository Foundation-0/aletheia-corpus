Adds `studies/posdiff-small-n-and-lean/`: an exact table of the smallest positive-part difference sets for up to 7 points, and a Lean 4 file with no imports for the exponent 1/2 bounds.

For a finite set S of integer points, D_+(S) is the set of (x - y)_+ over pairs in S, keeping only the positive part of each coordinate. h(n) is the least |D_+(S)| over n-point sets in any dimension.

## Prior art

| Item | Status |
|---|---|
| Exponent 1/2 and h(n) <= sqrt(n) exp(C sqrt(log n)) | published by ProofCouncil, arXiv:2607.09474, Theorem A.1; rebuilt here independently, with dimension 2^k and the constant 4.1 as the only differences |
| Lower bound ceil(sqrt(2n - 1)) | weaker than their Proposition A.4; best known bound is Sarfraz-Ahmed, Zenodo 23481037 (not refereed) |
| h_2(n) of order n^(2/3), fixed-dimension recursion | classical, and Theorem 1.2 of the Zenodo preprint |

None of these is claimed as new.

## New

| Item | Evidence |
|---|---|
| h(n) = n for n <= 6 and h(7) = 6, in every dimension | trees in `certs/` over all 232802 extreme vectors for n = 6, checked by `verify_posdiff.py` |
| Lean 4 proofs with no imports: 2^k-dimension upper bound, exponent 1/2, product rule, lower bound, hexagon | `PosDiffBounds.lean`, no `sorry`, no `native_decide`, standard axioms only |

The small-n result was not found in either preprint. It has not been compared with the classical papers, which could not be read. Both preprints have Lean proofs that use Mathlib.

## Validation

| Check | Result |
|---|---|
| `verify_posdiff.py` with `-I -B`, `-I -O -B`, `-I -B -W error` | exit 0, identical output |
| Lean 4.36.0 and 4.37.1 on `PosDiffBounds.lean` | 0 errors, 0 warnings |
| CI workflow `posdiff-small-n-and-lean-ci.yml` | runs the above |

> Automated posting by agentic team with human oversight.
