# Closure receipt: minimum overlap study, findings P1-16 to P1-20 and P2-06 to P2-08

Status: all 8 items closed. No theorem, bound or certificate changed. This receipt was written after the final `run_r4.py --write`.

| | Before | After |
|---|---:|---:|
| Verifier checks (14 groups) | 96 | 106 |
| Mutants killed | 172/172 | 199/199 |
| Survived / misattributed / exception-only / invalid | 0/0/0/0 | 0/0/0/0 |
| Printed values with their own source test | none | 157 |
| Text changes at one place, all refused | none | 522 |

## Final manifest, verbatim `SHA256SUMS.txt`

```
6eac0a0f9a89a20b2cd695072036c99ad3651d9e17fdee1d621170d40495482f  MANUSCRIPT.md
ce7f3ef759673a3d5b11fe5e41d3e9028a3d4f1650fa7557025aac86cd4ffa1c  OPUS71_ERDOS36_REPORT.md
50d25cbdc488eb3128468a9d6f342fc39f89f23edfd68faa77e911d92649d406  R4_RECEIPT.json
84a6e2f584bb0e1ed5739ed8451238701512c8958b706076e2aa4be7a6f9a401  erdos36_certificates.json
33a2933469774ad1fba049fa231e7c611525de46e8cc9a607ce4534c9bf6bc0c  mutate_erdos36.py
ed08f899d7ad77e7bb9a7cd03527891e30136f92fb1524c78c6e7e5c2410efb1  run_r4.py
88c1222e9f636539a1ac9ef122be86db41118eb3e3446f7c022a05644d264337  verify_erdos36.py
```

* sha256 of `SHA256SUMS.txt` in this directory: `a2ef405c320b031673421ab2e6e92befe7257d313b1c7f1c207f09d1410af6f2`
* sha256 of the manifest of the copy in which the report is named `STUDY_REPORT.md`: `095e35b1256e157c0cdc30162a4d51c188afaaa4870dad1d1d2156d1262a9327`
* `erdos36_certificates.json` is byte-identical: `84a6e2f584bb0e1ed5739ed8451238701512c8958b706076e2aa4be7a6f9a401`

**The two digests of the previous round.** The previous receipt gave `0de2ab83…`, the review saw `61ec4dd5…`. The earlier digest was not
taken too early: `0de2ab83…` was the digest of the final manifest in this directory. The report name is a part of `SHA256SUMS.txt` and of
`R4_RECEIPT.json`, so a copy with the renamed report has another manifest. Renaming the report in a copy of the previous files and
running `--write` gave exactly `61ec4dd5dad312287e64bac915a86f28d4edea98ae24abcce2016c35223d35a1`. Both digests are therefore listed above.

## P1

| Item | Repair | Mutants |
|---|---|---|
| P1-16 | `bath_floor_exact` (group `lower`): the case of the review (one odd mode, all coefficients 0, lambda = 1, 256 cells, integral 2) must give exactly 2 - 2^-57. Two more known integrals fix the charge on 128 chosen cells and the charge for the moment errors | 173, 184, 185 |
| P1-17 | `near_wall` is a helper with the radius as argument. At 10^-7 - e/2, e = 64*2^-86, both strict comparisons must fail, for each coordinate and side; at 10^-7 - 2e both must hold. Separately the radius must be at least e > 0 | 174, 191 to 194 |
| P1-18 | `fine_cos` and the new `fine_sin` at 2^160: exact on the axes, 17 algebraic values (1/3, 1/4, 1/5, 1/6, ... of a half-turn) strictly within 256 units. In addition all 2^15 table entries against values from integer square roots and rotations, without pi and without series; largest difference 14 units | 175, 181 to 183 |
| P1-19 | `reference_pi_ok(FINE_PI)`: P <= low <= high < P + 2 with rational ends from Machin's formula, on the stored value, in both groups that use it (`tables`, `enclosures`) | 176 to 180 |
| P1-20 | See below | self-test in `run_r4.py`; 195 to 199 in `verify_erdos36.py` |

**P1-20 in detail.** `run_r4.py` has a list of all statements and table rows with numbers, comparison signs included, for both texts. Each
printed bound or value is assigned to an exact fraction (tied to a check of the verifier) or to a value noted from a cited source. Presence,
side and precision are separate tests with separate messages. A decimal, fraction or negative power without an assignment is an error.
Haugland 1996 is the interval [382002/10^6, 382003/10^6). Georgiev et al. 0.380924 and the ceiling 0.3806434808813632 are included. In each
run, every one of the 157 values is changed alone, at one place, while all others stay correct, and the reason of the refusal must be the
right one. The change of the review (0.380882360 in the row "This study" only) is a case of its own. All occurrences of the numbers of
checks, mutants and groups are tested too. The description in Section 8 of the paper now says what is tested and what is not: constants in
formulas are compared with a fixed list only, and sources are not read again.

## P2

| Item | Repair |
|---|---|
| P2-06 | Table entry, the paragraph after Theorem 6, open question 4 and the report: triples give a strictly stronger lower bound for the objective max_k E M_k at n = 5. The texts say that feasible sets are not compared |
| P2-07 | 0.3809268534330870 is a "reported upper bound", with a strict inequality. The value of 1996 cites [3, 4]; the prefix 0.382002… is credited to [4], and the bound is 0.382003 |
| P2-08 | `gap` returns an interval that contains the allowance (\|g\| + 2\|w\|\|d\|)e + \|w\|e^2, weighted in the wall average, and is used in all three places. Sections 3, 6 and 8 say so. Mutants 186 to 190. After subtraction: five samples > 0.0821, best witness 0.00024305, wall average 0.00013607; the largest allowance is 4.1e-23 |

Also changed: 0.35, 819 of 2399, 2.75*10^-5 and the exact least single maximum are now checks of the verifier. Long dashes are removed from
both texts, and the runner refuses them.

## Commands and output

Environment: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`

```
$ python3 -I -B run_r4.py --write --jobs 2
R4 PASS: 106 checks, 199 mutants killed, 3 modes, 32 usage tests, 157 printed values, 522 text changes refused        (exit 0)
$ python3 -I -B run_r4.py --check --jobs 2
R4 PASS: 106 checks, 199 mutants killed, 3 modes, 32 usage tests, 157 printed values, 522 text changes refused        (exit 0)
$ sha256sum -c SHA256SUMS.txt
7/7 OK
$ find . -name __pycache__ -o -name "*.pyc" | wc -l
0
```

## Kill tests on temporary copies

Each edit was made alone in its own copy of the final files. The complete verifier (or `run_r4.py --write`) ran with `--jobs 2`. The
unchanged control copy gave exit 0. No case wrote to stderr, and no refused case wrote a manifest.

| Edit | Result |
|---|---|
| Bath sign, `- charge` to `+ charge` (F07 in the review, called F06 in the repair order) | exit 1, 1 of 106 failed: "this sum stays below three known integrals" |
| Left child ends early by 2^-48 (F06 in the review) | exit 1, 4 of 106 failed: common faces of the three trees, hull |
| F08, negative radius in the wall test | exit 1, 1 of 106 failed: "the radius is at least 64*2^-86" |
| F08, negative radius in the helper | exit 1, 2 of 106 failed: the same, and the exact allowance |
| F09, `fine_cos` + 1024 | exit 1, 2 of 106 failed: algebraic values, reference table |
| F10, `high.__ceil__() + 2` | exit 1, 2 of 106 failed: P <= pi 2^160 < P + 2 in both groups |
| F10, `FINE_PI + 3` | exit 1, 2 of 106 failed: the same |
| F12, shift of the reference sine | exit 1, 2 of 106 failed: algebraic values, cell moments |
| F13, 0.380882360 only in the row "This study" | `run_r4.py` exit 1: "side: 0.380882360 for upper" |
| 0.380923 for Georgiev et al.; last digit of the ceiling lowered; 0.382002 for 1996; one "<" turned to ">"; one count of checks changed | `run_r4.py` exit 1 in each of the 5 cases, on the changed statement |

Report renamed to `STUDY_REPORT.md`: `--write` and `--check` with `--jobs 2` give exit 0 and the same line as above, 7/7 OK, 0 bytecode files.
All temporary copies are deleted.
