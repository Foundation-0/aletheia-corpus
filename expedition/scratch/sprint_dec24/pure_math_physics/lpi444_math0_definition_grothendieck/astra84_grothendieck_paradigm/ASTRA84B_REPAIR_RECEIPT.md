# ASTRA-84B-REPAIR verification receipt

This local receipt sits outside the eight-file manifest. The six theorem statements and mathematical conclusions are unchanged. The certificate was renamed to `grothendieck_bridge_certificates.json` and retains its original SHA-256. No publication was performed.

## Audit closures

| Finding | Change and evidence |
|---|---|
| P1-1 | Both implementations evaluated 196608 signed functionals on 51 primitive rays, with 34 tight and no negative ray evaluations on every facet. The primary count comes from the loop and distinct ray evaluations. A second route uses Gray code and packed integer dot products. Rank 26 was checked on 24 and 27 faces respectively, covering all three families. Each route tested six interior, six boundary and six exterior points with explicit ray coefficients and signed inequalities. The pages distinguish 51 coordinate-lattice rays from 723 for the Coxeter maximal order. |
| P1-2 | Both reconstructors take only the 84 readings. They recover the pencil and normalized pair, test all six eigenvalue orders under rational orthogonal conjugation and octonion triality, and compare with direct signed evaluations. Each tested 11 singular cases including the three repeated pairs, scalar, zero and rank-one inputs, vanishing slots, real slots and diagonal B. Identity C and deficient transverse rank also give zero on the regular branch. The four collision readings recover the square, while identical tables give +4 and -4. The computational tests use rationally split pencils and rational charts. The manuscript proof covers arbitrary compact real triples. |
| P1-3 | Contextual numeric and logical checks precede digest checks. All 34 manuscript and 28 report occurrences of the requested numbers failed individual edits when tested without digests. The 181 comparison and input faults are joined by 16 primary source or input edits, seven independent source edits and eight resealed prose edits. The latter 31 each run a fresh write in a temporary directory. Only the intended diagnostic counts. |
| P2-1 | The scanner uses structural patterns and checks all eight files, including source and the generated receipt. Separate checks found no local account names, host paths, internal identifiers, mentions or non-ASCII characters. All 80 synthetic leak probes failed. The required reproduction command is allowed in the report and machine receipt. |
| P2-2 | The study report and the machine receipt contain the same full check command. The environment failure was tested and names both required settings. |
| P2-3 | Both pages credit Foundation-0/math0#523 and Foundation-0/math0#531 for the inverse-Lefschetz question. The report adopts N1_prov without a priority claim. |
| P2-4 | The multiplicity test reduces the tensor map and checks its Smith factors. The ray test independently counts a non-coordinate congruence line. Truncation charges are checked against live profiles. Redundant Jordan and branch-count clauses were removed. |

## Independent spot checks

On separate disposable copies, both the standalone verifier and the write command rejected each of the edits `-512` to `-521`, `630` to `640` and `51` to `53` in each page after resealing. Both also rejected a half-size facet loop with a matching halved certificate and a full loop with duplicated sign patterns. All eight copies were removed. Both reconstructors agreed on the same six additional cross-checks using the primary rotated tables. Runtime instrumentation observed 862 exact arithmetic divisions in the primary run and 22827 in the independent run, with no inexact result.

## Final local verification

```
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2
sha256sum -c SHA256SUMS.txt
find . -name __pycache__ -o -name "*.pyc" | wc -l
```

Both runs passed on CPU with two jobs. Wall times were 81.158 seconds for write and 80.499 seconds for check. The manifest returned 8/8 OK and the cache search returned 0.

```
PASS four=33 albert=23 cone=12 local=23 integral=35 motives=15 text=2 total=143 independent=PASS
mutants=212 killed=212 survivors=0 misattributions=0 exception_only=0
modes=3 usage=7 AST=PASS clean_room=PASS PYCACHE=0
R4 WRITE PASS files=8
R4 CHECK PASS files=8
```

## SHA-256 manifest

```
c0875023791f12735d72cb1eff46314d4710f0b1a2a7bf8044e6f77cee2da2cf  MANUSCRIPT.md
810fa555c5c80c8887eba5fce1afa3af3691c37c5b7456b4dab7b646ed6db082  R4_RECEIPT.json
e63fccb2241299dba764af8def9764f96841a9fd8b461a0c2a935688a551289e  STUDY_REPORT.md
e948cdc87ccf3553f9b14e8d87b7d9e7e5082b19752498ef4163ed5115d8d909  grothendieck_bridge_certificates.json
3d4e33634cec8943b0e8c1d561093032a143a03e0ef2da6aaff2966fe3b39d14  independent_checks.py
90ae1cb7b72f9ee7222a33a1d1460cc1f2df0f3192f924afec22f980b8b23da3  mutate_grothendieck_bridge.py
9605ce8e96df451bb691d2d2249cf2a91a7d8593f40967a3c10e3baa951aeadf  run_r4.py
513f321e4fefa5d5c94b268f8c23bfff701fa4cef1d0562f4b384568bc7fd49f  verify_grothendieck_bridge.py
```
