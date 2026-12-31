# Closure receipt: minimum overlap study, findings P1-21, P1-22 and P2-09

Status: all 3 items closed. No theorem, bound or certificate changed. This receipt was written last, after the final `--write` and `--check`.

| | Before | After |
|---|---:|---:|
| Verifier checks (14 groups) | 106 | 106 |
| Mutants killed | 199/199 | 202/202 |
| Survived / misattributed / exception-only / invalid | 0/0/0/0 | 0/0/0/0 |
| Printed values with their own source test | 157 | 157 |
| Text changes at one place, all refused | 522 | 522 |

## Final manifest, verbatim `SHA256SUMS.txt`

```
8fe2c22f44836976954789b4e4bc1dce72e35f3020ebe1c6f23b9665c33a210a  MANUSCRIPT.md
2c5578a438db69fb871cba9dc0d532f1403a3d077e1342f605acef4bc1689aba  OPUS71_ERDOS36_REPORT.md
217ccc8ba368b2820b164ab2e2afd6c5bdb17b648dc8066b784615c3cf6bdb60  R4_RECEIPT.json
84a6e2f584bb0e1ed5739ed8451238701512c8958b706076e2aa4be7a6f9a401  erdos36_certificates.json
4054fac979606c9f7730cd9baa99faac8d5d5e01918f71f56577e8af8ef7c17f  mutate_erdos36.py
8625433d39afed50e54aae5cac45770542dd70e488e233d6e0cb48dd0df679fd  run_r4.py
cefa33e75f551d630908bf25e2a6731bc548f785b208f8bb8a8bdbe6c15c7af0  verify_erdos36.py
```

* sha256 of `SHA256SUMS.txt` in this directory: `e0d074c537c564e9af079d76509c91a91d076e60f9c4357d9c46935a7c6cc9cb`
* sha256 of the manifest of the copy in which the report is named `STUDY_REPORT.md`: `cc99a1b3818b86b4f9a048bb06dd200df6ea9f3952fbb9cda2bc50266c9002e9` (the report name is a part of the manifest and of the receipt, so the two digests differ)
* `erdos36_certificates.json` is byte-identical: `84a6e2f584bb0e1ed5739ed8451238701512c8958b706076e2aa4be7a6f9a401`

## Repairs

| Item | Repair | Mutants |
|---|---|---|
| P1-21 | `bath_floor_exact`: fourth case, 256 cells, `ms = S = [2]`, g = [0, -2^30, 0], all else 0, so lambda - Phi = cos(pi x). The result must equal `Q(1 << 101, PI) - Q(128, 1 << 86)`. It must also lie below 2^161/(FINE_PI + 2), a rational lower bound of 2/pi. The label of the check now says "four known integrals" | 200: `abs(a) + abs(b)` to `abs(b)` in the charge |
| P1-22 | `allowance_exact`: g = 0, w = 1, c = 1/2, t = 0, e = 2^-80 must give e + e^2, which is also the exact change of the deviation at -e. Weights (0,1,1) with centre (0,1/2,0) must give e + 2e^2 | 201: `abs(t)` for the distance; 202: `c = 0` inserted in the loop |
| P2-09 | `run_r4.py`: new entry `sonny_h` = 6/1000, `source [6]`, relation `is 3`, for the quoted \|h\| < 0.006 in Section 7. `hull_e` = 3/512 is now used only for the study's own hull | tested by the self-test of the text gate |

In both texts only the number of mutants changed, 199 to 202. The three new mutants have kind F. The sentence about "seventeen changes, found in two
independent reviews" is unchanged and still true. It does not count the edits of this third review; the header of `mutate_erdos36.py` names them.

## Commands and output

Environment: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`

```
$ python3 -I -B run_r4.py --write --jobs 2
R4 PASS: 106 checks, 202 mutants killed, 3 modes, 32 usage tests, 157 printed values, 522 text changes refused        (exit 0)
$ python3 -I -B run_r4.py --check --jobs 2
R4 PASS: 106 checks, 202 mutants killed, 3 modes, 32 usage tests, 157 printed values, 522 text changes refused        (exit 0)
$ sha256sum -c SHA256SUMS.txt
7/7 OK
$ find . -name __pycache__ -o -name "*.pyc" | wc -l
0
```

## Kill tests on copies in /tmp/opus71e_check/

Each edit was made alone in its own copy of the final files. Both `verify_erdos36.py --jobs 2` and `run_r4.py --write --jobs 2` ran on each copy.
Nothing was written to stderr, and no refused copy got a receipt or a manifest.

| Edit in `verify_erdos36.py` | Verifier | `run_r4.py --write` |
|---|---|---|
| Line 673, `abs(a) + abs(b)` to `abs(b)` | exit 1, 1 of 106 failed: "this sum stays below four known integrals by exactly the full charge" | exit 1 |
| Line 719, `abs(t - Q(c, 1 << COEF))` to `abs(t)` | exit 1, 1 of 106 failed: "the allowance for the errors of the moments has the exact value" | exit 1 |
| `c = 0` inserted in the loop that begins at line 718 | exit 1, 1 of 106 failed: the same check | exit 1 |

Report renamed to `STUDY_REPORT.md`: `--write --jobs 2` and `--check --jobs 2` give exit 0 and the same line as above, 7/7 OK, 0 bytecode files.
`/tmp/opus71e_check/` is deleted.
