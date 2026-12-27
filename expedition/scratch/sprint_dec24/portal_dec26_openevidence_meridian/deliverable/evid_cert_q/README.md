# EvidCert-Q

A label beside a sentence can show exactly which calculation passed. Here a separate checker recomputes the evidence for each displayed span from a registered bundle. The examples use synthetic data.

## Replay

Run from this directory with Python 3.12 or 3.14 and the standard library. This pin identifies the supplied example. For a new study, obtain the expected digest independently of the person supplying the certificate.

```sh
python3 -I -B evidence_binder.py --bundle fixtures/clinical.bundle.json --out cert.json
python3 -I -B check_evidence_cert.py --cert cert.json --bundle fixtures/clinical.bundle.json \
  --bundle-sha256 364ed5ced0a2cdcd345c297d4d56aca3e919d29bc0ec14e5ba0eaf7e3c5fcfb6
python3 -I -B ../run_r4.py
```

The last command runs the audit, the [inflation theorem](THEORY.md) checks and the geometry oracle under isolation, optimisation and warnings as errors. It records the SHA-256 of each JSON result in `../R4_RECEIPT.json`. All three modes must agree byte for byte.

| Status | Exit | Meaning |
|---|---:|---|
| ACCEPT | 0 | The derivation matches the pinned registration, including abstentions. |
| MATH_REJECT | 10 | A recomputed bound, decision, checksum or label differs. |
| SCHEMA_REJECT | 11 | Invalid input, including duplicate keys or invalid counts. |
| SCOPE_OMISSION_REJECT | 12 | The pin, scope, document, span, family or registered looks differ. |
| EXEC_ERROR | 20 | No verdict. This never counts as a rejection. |

## What the label means

A look uses a one-sided Fisher exact test or a permutation rank with one added to both numerator and denominator. An unsupported look or degenerate Fisher margin makes its hypothesis abstain. It receives zero evidence and stays in the family. The checker combines lower bounds on evidence with fixed nonnegative weights and reports the reciprocal capped at one.

Only e-BH rejections get a label. It reports the combined p bound, population covered by positive weights and groups too small to assess alone. The subgroup flag records the minimum size test. It cannot establish that a particular comparison is estimable. Spans use half-open Python character offsets. The document and span digests cover UTF-8 bytes. The bundle pin covers the original file bytes.

## Input and audit limits

Each file may contain up to 8,000,000 bytes. Numeric JSON tokens are integers of at most 20 characters. Probabilities, weights and bounds use reduced nonnegative rational strings, with up to 4,000 digits per component. Boolean values are reserved for explicit flags. Objects cannot repeat keys. IDs use ASCII letters, digits, dots, underscores or hyphens and have length 1 to 128. ALL denotes the whole study.

Registration lists have 1 to 1,024 entries. Each Fisher table may include up to 12,000 observations. Every published enclosure must contain the independent checker's interval and have width at most 2⁻⁴⁰ times its upper endpoint.

`mutation_tests.py` checks four certificates, 75 adversarial inputs and two controls. It also compares independent calculations on 1,936 Fisher tables, 30 calibration points and two extreme probabilities. `sharp_search.py` proposes witnesses using floating point. `verify_sharp_inflation.py` checks 14 finite couplings and the numerical conditions of the continuum proof without importing either proposer.

If someone replaces both registration and pin, an internally consistent omission can pass. One control demonstrates this. Acceptance does not establish that the source is true, that the statement follows from it, that observations are disjoint, that the design warrants the test, or that registration actually preceded selection. The markup is a checked string. No renderer or clinical workflow was tested.
