# Closure receipt: minimum overlap study, 15 P1 and 5 P2 findings

Status: all 20 items closed. No theorem, bound or certificate changed; `erdos36_certificates.json` is byte-identical (sha256 84a6e2f5…).

| | Before | After |
|---|---:|---:|
| Verifier checks | 57 | 96 (14 groups) |
| Mutants killed | 100/100 | 172/172 |
| Survived / misattributed / exception-only / invalid | 0/0/0/0 | 0/0/0/0 |
| Reviewer's 13 surviving edits, now rejected | 0/13 | 13/13 |

## P1

"Mutants" are the numbers printed by `mutate_erdos36.py`. Kind A repeats the reviewer's edit literally.

| Item | Repair | Mutants |
|---|---|---|
| P1-01 | Theorem 7 (title, table, statement, Section 6, report) is about one convex relaxation valid throughout B. The claims of necessity are deleted. A paragraph lists what is not covered (boundary through B, exact triples, non-convex steps). 2333/7488 and 0.38072 are not called exact infima. The wall check now averages the quadratic deviations over the 60 functions instead of using the centre of B | text; check in group `wall` |
| P1-02 | All quoted upper bounds are rounded up: 0.380854837, 0.380907440 and also Haugland 1996, 0.382003 (was 0.382002). The verifier compares exact fractions. The runner refuses a decimal cut off below a known upper bound, and tests itself on six bad and four good examples | P mutants in `upper` |
| P1-03 | Second minimum from clamped stationary points, on every leaf of all three trees and on a concave example | 154, 155 |
| P1-04 | Coefficients against Lemma 4 with an independent π; the measured error must be below the budget, and the budget must be 4 per odd frequency | 156 |
| P1-05 | `run_bound` against an independent enclosure (160 binary digits) in 40 random cases | 157 |
| P1-06 | Exact maximum, 160 steps, denominator 2^40; claim 0.380907440 instead of 0.38091 | 158 |
| P1-07 | Strictly increasing support lists, exact bit count of the mask, no repeated set | 159 |
| P1-08 | Exact numbers of certificates and leaves; all certificates different and used | 160 |
| P1-09 | Explicit kinds b, s, a, m with arities; no catch-all branch; relabelled rows are refused | 161, 162 |
| P1-10 | 4 singular semidefinite and 7 negative or indefinite test matrices; leading minors of the n = 5 witness as a second proof | 163 |
| P1-11 | Faces of B written as numbers; all moments keep 9e-7 from both faces; hull and box of Theorem 3 bound to literal values | 164 |
| P1-12 | Weight sum 10^7 and the exact maximum of the mean, at ±1/16 only | 165, 166 |
| P1-13 | Threshold equals 0.38089, and the smallest margin lies in a fixed interval that excludes other thresholds | 167, 168 |
| P1-14 | `glue` joins the leaves again through exact common faces and must return the root box | 169, 170 |
| P1-15 | Mass on all of [-2,2] against an independent lower bound (gap below 1e-5), and two one-sided tail tests | 171, 172 |

## P2

| Item | Repair |
|---|---|
| P2-01 | 0.3807185192272369…, checked by integer long division in the verifier and, for every "p/q = 0.…" in the texts, in the runner |
| P2-02 | Error budget table in Section 3, with the size bound 2^32 behind the 4 units (enforced on input). Outward corrections in the bath-floor sum and in the test for B. All 2^15 cosine entries are compared with independent values |
| P2-03 | System name replaced by the authors of [7]. Preparation wording and the internal label are removed, and the runner refuses them |
| P2-04 | "Provisionally identified results". 0.380627425 is credited to J. Wetch via MathWorld [8], confirmed on the page. The older exact upper fraction was not found in the public table and is removed, with its decimal |
| P2-05 | Strict reader (duplicate keys, inexact or non-finite numbers), group `input` run before all others, no silent `zip` truncation of parallel data lists, separate diagonal test, 30 damaged copies refused |

## Commands and output

Environment: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`

```
$ python3 -I -B run_r4.py --write --jobs 2
R4 PASS: 96 checks, 172 mutants killed, 3 modes, 32 usage tests        (exit 0)
$ python3 -I -B run_r4.py --check --jobs 2
R4 PASS: 96 checks, 172 mutants killed, 3 modes, 32 usage tests        (exit 0)
$ sha256sum -c SHA256SUMS.txt
7/7 OK
$ find . -name '__pycache__' -o -name '*.pyc' | wc -l
0
$ python3 -I -B mutate_erdos36.py --jobs 4 | tail -1
172 killed, 0 survived, 0 misattributed, 0 exception-only, 0 invalid; 172 mutants
```

* Report renamed to `STUDY_REPORT.md` in a temporary copy: `--write` and `--check` pass with the same line, 7/7 OK, 0 bytecode files. Copy deleted.
* All 20 edits of the audit (13 survivors, 7 others) were applied to the complete verifier from the command line: 20/20 exit 1 on a failed
  check, without a traceback. In the full run P1-07, P1-08 and P1-09 stop at the group `input`; the mutants show that their
  mathematical checks reject them as well.
* 15 malformed or missing data files: exit 1 with a FAIL line, without a traceback.
* sha256 of `SHA256SUMS.txt`: 0de2ab83d15739c43db616a61945c996f550b6c0f3017998b21f11f303e4c717
