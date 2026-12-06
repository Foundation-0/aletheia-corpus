# W4 verification receipt

## Packing and oracle

76 distinct weight-six supports, all 24 degrees equal to 19. Construction
and exhaustive verification of all 2,850 unordered pairs took 0.024 s
including interpreter startup. The first 64 supports are transversals:
evaluate a quadratic over GF(4) at four field elements and append its
quadratic and linear coefficients. The other 12 use two three-element
subsets each, assigned to edges of a six-vertex graph minus a matching.
The explicit masks are in `w4_results.json`.

| Family | Size | Exact minimum squared distance |
|---|---:|---:|
| Binary supports | 76 | 8 |
| Even signs | 2,432 | 8 |
| Full signs | 4,864 | 4 |

For distinct supports the closest signs agree on the intersection; the
all-positive assignment attains that distance. Within a support each
disagreement costs four. The independent coordinate oracle checked the
binary identities on all pairs and found 0 decoder mismatches on 50
integer vectors. All 6 adversarial injections raised the specified codes.

## Paired benchmark

Mean block SQNR (dB), 8 seeds x 128 blocks **per regime**. No outlier
supports were selected from the CWC codebook.

| Regime | Even CWC | Full CWC | Sparse null | Dense null | Top-2 RTN | Dense sign RTN |
|---|---:|---:|---:|---:|---:|---:|
| Six heavy outliers | 2.6360 | 2.6612 | 2.4933 | 2.6000 | 2.3203 | 1.2569 |
| Cubed Gaussian | 2.4519 | 2.4973 | 2.3004 | 2.6000 | 6.3364 | 1.2830 |
| Gaussian | 2.4138 | 2.6456 | 2.3787 | 2.6265 | 1.8667 | 4.6728 |
| Same outliers after Paley rotation | 2.3962 | 2.6299 | 2.3682 | 2.6309 | 1.7267 | 4.4903 |

Even CWC beats both nulls on the sparse sample. On heavy tails it beats
the sparse null but **not** the dense null. Rotation costs even CWC
0.2398 dB; dense sign RTN wins there at a higher rate. Its rotated mean
cosine-squared is 0.6375 versus even CWC's 0.4214. This does **not**
violate the flat-vector theorem: a rotation of six outliers is generally
not flat. On genuinely flat Hadamard rows the exact oracle maximum is
1/4 (SQNR 1.249387 dB); on a code-aligned sparse vector it is 1.

The even, sparse-null, dense-null and top-2 shapes all use 12 fixed index
bits; full signs use 13 and dense RTN uses 24. All charge the same 64
bits for the floating-point projection gain: total 76, 77 and 88 bits per
block, respectively. No claim of a low-rate scale codec. The JSON also
reports ideal log-cardinality, bpw, mean cosine-squared and distortion
extrema. Full signs and dense RTN are not exact rate matches to even CWC.

## Python reproduction

- CPython 3.14.8, standard library only. `--check` under `-I -B`,
  `-I -O -B`, and `-I -B -W error`: RC 0, stderr 0 bytes in each mode.
- All three JSON files were byte-identical:
  `7af0dbc3721db44363505eb6b587d8b5972108462147a207059bc478dda6422b`
  (SHA-256). Measured peak Python RSS: 22,420 KiB (21.9 MiB).
- Literal `-I -m unittest -v test_w4_cwc_siliquant.py`: RC 1 in all
  three modes. Isolated Python excludes the current directory and
  unittest attempts a named import before any test code can run.
  Verbose unittest also sends its normal progress to stderr by default.
- Isolated discovery: 10/10 pass in all three modes. The following
  equivalent discovery runner also passed with **0 bytes of stderr**
  without modifying the host or redirecting errors. Use the same three
  flag combinations as for `--check`.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -c '
import sys, unittest
suite = unittest.defaultTestLoader.discover(".", pattern="test_w4_cwc_siliquant.py")
r = unittest.TextTestRunner(stream=sys.stdout, verbosity=2).run(suite)
sys.exit(not (r.wasSuccessful() and r.testsRun == 10))'
```

## Lean 4.36.0 Certificate

`lake build` returned RC 0 with 0 warnings. The axiom audit matched all
162 theorems one-to-one: 162 reported `[]`, with 0 axiom dependencies.
`lake env leanchecker --fresh` returned RC 0 for `CWCSiliQuantCert` and
RC 0 for `VerifyAxioms`.
