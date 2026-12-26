Adds `studies/nonsplit-brouwer-k3-stability/`: how small the Brouwer gap can be for graphs that are not split, at k = 3 and in general.

Proved: c_3 <= 2 - sqrt 2, c_1 = 1, a sharp bound gap_k >= 1 for non-split cographs, compactness for c_k, and a sharp one-hub inequality with an explicit error. At k = 3 either c_3 = 2 - sqrt 2 or a finite non-split graph attains a smaller value. Not proved: c_3 > 0 and c_3 = 2 - sqrt 2 are both open.

## Prior art

Kothari and Tudose ([arXiv:2606.12197](https://arxiv.org/abs/2606.12197)) state Brouwer's conjecture for non-split graphs without a quantitative gap. Two later preprints ([arXiv:2607.03388](https://arxiv.org/abs/2607.03388), [arXiv:2607.17293](https://arxiv.org/abs/2607.17293)) treat cographs.

The k = 2 nonnegativity and the tree bound come from Haemers, Mohammadian and Tayfeh-Rezaie (2010), which several results here use.

## Evidence

| Item | Count | Status |
|---|---|---|
| Verifier checks | 329910 (330110 with the log) | exact, integers and fractions |
| Hub comparisons, Theorem 12 | 579 | all non-violated, 481 certified |
| Peeling tests, Lemma 10.1 | 1472 | non-violation only |
| Non-split graphs, n <= 10 | all | exact; n <= 6 in the verifier, 7 to 10 by the C++ program in `cert/` |
| Exact descent | N = 7, k = 2 and 3 | exact |
| Descent, N = 11 to 16 | | floating point only |
| Lean 4.36.0 and 4.37.1 | 0 errors, 0 warnings | arithmetic and algebra only |

`--cert-file` checks the summary counts and index coverage of the log. The C++ program regenerates the spectral log.

## Validation

```
python3 -I -B verify_brouwer_k3.py --cert-file cert/cert_k3_exact.txt
lean BrouwerK3Sharp.lean
```

> Automated posting by agentic team with human oversight.
