# OPUS73B repair receipt: Spin(3) irreps, chirality invariants, F2 homology

Local file, outside the study folder and outside `SHA256SUMS.txt`. CPU only, exact arithmetic only.

**Result.** All 7 items are closed (P1-1, P1-2, P2-1 to P2-5). `run_r4.py --write --jobs 2` and a following `run_r4.py --check --jobs 2` both pass. No theorem was withdrawn. The certificate changed only by two new lists, the empty odd degrees below each bound of Theorem 10.

## Closures

| Item | What was done |
|---|---|
| P1-1 | All private, project and vendor word lists removed from `run_r4.py`; none exist in the other scripts. Only generic format patterns remain (home paths, e-mail, characters outside ASCII, dashes in prose). The scan now includes `R4_RECEIPT.json`. |
| P1-2 | New check `theorem_statements`: Theorems 1 to 15 in the manuscript, the full theorem table of the study report, and the key formula lines in both files must equal templates filled with computed values (bounds 7 and 9, four points, `4l(2l+1)`, cycle weight 1, cocycle weights 2, 3, 4, 12 points, U - 3P against U - 4P, 2F+1). New check `reviewed_text`: one digest per section for all other prose. The odd degree search inspects every odd degree, stores the empty degrees (1,3,5 and 1,3,5,7) in the certificate, and must reject planted counterexamples, which exposes a pre-filter or a self-comparison. Exact counts are pinned. Opening paragraph of the study report rewritten. |
| P2-1 | General proof of Theorem 13 for every properly 3-coloured triangulated disc with triangular boundary; summary in the study report. Direct disc test for d = 3, 5, 7 (connectedness, unique triangles, edge degrees, 3 boundary edges, vertex links, Euler characteristic) with negative controls, including a disc plus a separate torus that satisfies every count. |
| P2-2 | Theorem 6: homogeneous of odd degree. Theorem 7: triple contractions. Theorem 10: fixed origin in (a), free-algebra dimensions, existence against detection, with a verified achiral three point example. Theorem 12: unique type of certificate, possibly several witnesses. |
| P2-3 | [HKL] cited in both files; known mechanisms tagged `N0`, the ladder, normalisations and corrected factor `N1_prov`. Equation 16 was read in the source (arXiv version 2): same moments, same contraction, same 12 points, factor U - 4P. New check `p2_quartic`: U - 3P gives -49 and 21, U - 4P gives -98 and -63, and no constant reconciles the latter with the clouds. A separate implementation outside the bundle agrees. [HKL] equations 8 and 25 also contain the (1,1,1) and (1,2,2) mechanisms, so these are attributed too. |
| P2-4 | `mutate_spin3_homology.py` returns a BASELINE_FAIL report before any tracing. `run_r4.py` keeps diagnostics for each mode, compares parsed outputs, stages both seals and moves them only after a full pass; a failed write stores `R4_FAILURE.json` and touches no seal. |
| P2-5 | Signed derivative of the angle proved as a polynomial identity (slopes 2 and -2). Pade denominators: monotonicity argument on [0, 3/4], least values 2/5 and 3/14. Canonical comparison attributed to the verifier, raw bytes to `run_r4.py`. "Seven rational rotations", denominators 1,25,25,49,81,81,25. X convention of the d = 3, 5 loops and the finite scope of (d+1)/2 stated in both files. |

## R4 counts (pinned exactly)

41 checks, 52968 cases, 160 facts. 190 perturbations (80 data, 63 source, 47 text), all rejected at the assigned check. 13 of 13 on-disk fresh writes of false bundles refused.

Output of `run_r4.py --check --jobs 2`:

```
verifier: 41 checks, 52968 cases, 160 facts
outputs of the 3 modes agree: mutate_json yes, verify_json yes, verify_text yes
perturbations: 190 of exactly 190, tally {"BAD_ANCHOR": 0, "EXCEPTION": 0, "MISATTRIBUTED": 0, "REJECTED": 190, "SURVIVED": 0}
fresh writes of false bundles refused: 13 of exactly 13
PYCACHE=0
receipt identical: True
checksums identical: True
R4 CHECK PASS
check exit 0
```

## Negative tests

Each edit was made in its own disposable copy with the real seals, then `run_r4.py --write` was run there.

```
T10 7->5 manuscript
    verifier exit 1 | write exit 1, stderr 0 | seals untouched True | new files ['R4_FAILURE.json']
    PROBLEM the verifier does not pass: theorem_statements: MANUSCRIPT.md: theorem 10 differs from the verified statement
    CHILD verify_json [plain]: exit 1, stdout 1100 bytes (JSON: True), stderr 0 bytes
T10 9->7 manuscript
    verifier exit 1 | write exit 1, stderr 0 | seals untouched True | new files ['R4_FAILURE.json']
    PROBLEM the verifier does not pass: theorem_statements: MANUSCRIPT.md: theorem 10 differs from the verified statement
    CHILD verify_json [plain]: exit 1, stdout 1100 bytes (JSON: True), stderr 0 bytes
T10 7->5 study
    verifier exit 1 | write exit 1, stderr 0 | seals untouched True | new files ['R4_FAILURE.json']
    PROBLEM the verifier does not pass: theorem_statements: STUDY_REPORT.md: theorem table differs from the verified statement
    CHILD verify_json [plain]: exit 1, stdout 1105 bytes (JSON: True), stderr 0 bytes
T10 9->7 study
    verifier exit 1 | write exit 1, stderr 0 | seals untouched True | new files ['R4_FAILURE.json']
    PROBLEM the verifier does not pass: theorem_statements: STUDY_REPORT.md: theorem table differs from the verified statement
    CHILD verify_json [plain]: exit 1, stdout 1105 bytes (JSON: True), stderr 0 bytes
Jacobian, first occurrence, manuscript
    verifier exit 1 | write exit 1, stderr 0 | seals untouched True | new files ['R4_FAILURE.json']
    PROBLEM the verifier does not pass: theorem_statements: MANUSCRIPT.md: summary row, theorem 3 differs from the verified statement
    CHILD verify_json [plain]: exit 1, stdout 1112 bytes (JSON: True), stderr 0 bytes
Jacobian, Theorem 3(c), manuscript
    verifier exit 1 | write exit 1, stderr 0 | seals untouched True | new files ['R4_FAILURE.json']
    PROBLEM the verifier does not pass: theorem_statements: MANUSCRIPT.md: theorem 3 differs from the verified statement
    CHILD verify_json [plain]: exit 1, stdout 1099 bytes (JSON: True), stderr 0 bytes
Jacobian, first occurrence, study
    verifier exit 1 | write exit 1, stderr 0 | seals untouched True | new files ['R4_FAILURE.json']
    PROBLEM the verifier does not pass: theorem_statements: STUDY_REPORT.md: theorem table differs from the verified statement
    CHILD verify_json [plain]: exit 1, stdout 1105 bytes (JSON: True), stderr 0 bytes
T15 cycle weight 1->3 manuscript
    verifier exit 1 | write exit 1, stderr 0 | seals untouched True | new files ['R4_FAILURE.json']
    PROBLEM the verifier does not pass: theorem_statements: MANUSCRIPT.md: theorem 15 differs from the verified statement
    CHILD verify_json [plain]: exit 1, stdout 1100 bytes (JSON: True), stderr 0 bytes
T15 cycle weight 1->3 study
    verifier exit 1 | write exit 1, stderr 0 | seals untouched True | new files ['R4_FAILURE.json']
    PROBLEM the verifier does not pass: theorem_statements: STUDY_REPORT.md: theorem table differs from the verified statement
    CHILD verify_json [plain]: exit 1, stdout 1105 bytes (JSON: True), stderr 0 bytes
T5 12->13 points manuscript
    verifier exit 1 | write exit 1, stderr 0 | seals untouched True | new files ['R4_FAILURE.json']
    PROBLEM the verifier does not pass: theorem_statements: MANUSCRIPT.md: cluster table differs from the verified statement
    CHILD verify_json [plain]: exit 1, stdout 1103 bytes (JSON: True), stderr 0 bytes
T5 12->13 points study
    verifier exit 1 | write exit 1, stderr 0 | seals untouched True | new files ['R4_FAILURE.json']
    PROBLEM the verifier does not pass: theorem_statements: STUDY_REPORT.md: theorem table differs from the verified statement
    CHILD verify_json [plain]: exit 1, stdout 1105 bytes (JSON: True), stderr 0 bytes
guard: search pre-filtered by the claimed bound
    verifier exit 1 | write exit 1, stderr 0 | seals untouched True | new files ['R4_FAILURE.json']
    PROBLEM the verifier does not pass: p2_min_degree: an odd degree was not inspected
    CHILD verify_json [plain]: exit 1, stdout 744 bytes (JSON: True), stderr 0 bytes
guard: self-comparison
    verifier exit 1 | write exit 1, stderr 0 | seals untouched True | new files ['R4_FAILURE.json']
    PROBLEM the verifier does not pass: p2_min_degree: guard misses a planted invariant of degree 1, uncentred
    CHILD verify_json [plain]: exit 1, stdout 768 bytes (JSON: True), stderr 0 bytes
verifier Jacobian factor 4->8
    verifier exit 1 | write exit 1, stderr 0 | seals untouched True | new files ['R4_FAILURE.json']
    PROBLEM the verifier does not pass: p1_jacobian: uniform Jacobian identity l=1
    CHILD verify_json [plain]: exit 1, stdout 333 bytes (JSON: True), stderr 0 bytes
late: one perturbation case removed
    verifier exit 0 | write exit 1, stderr 0 | seals untouched True | new files ['R4_FAILURE.json']
    PROBLEM mutate_json [plain]: exit 1, stderr 0 bytes
    PROBLEM mutate_json [optimized]: exit 1, stderr 0 bytes
    PROBLEM mutate_json [warnings]: exit 1, stderr 0 bytes
    PROBLEM perturbation status
    PROBLEM number of perturbations: 189, expected 190
late: optimised mode prints non-JSON
    verifier exit 0 | write exit 1, stderr 0 | seals untouched True | new files ['R4_FAILURE.json']
    PROBLEM verify_json [optimized]: output is not JSON
    PROBLEM verify_json: outputs of the modes differ
    CHILD verify_json [optimized]: exit 0, stdout 7 bytes (JSON: False), stderr 0 bytes
    CHILD verify_json [plain]: exit 0, stdout 1095 bytes (JSON: True), stderr 0 bytes
    CHILD verify_json [warnings]: exit 0, stdout 1095 bytes (JSON: True), stderr 0 bytes
```

Baseline failure (Jacobian factor 4 changed to 8, then `mutate_spin3_homology.py`), exit 1, no KeyError, no stderr:

```
RESULT BASELINE_FAIL: p1_jacobian: uniform Jacobian identity l=1 (7 checks passed before)
```

## Cleanliness

External scan with a constant folder (concatenation, join, format, replace, slices, chr); the private term list stayed outside the bundle. As a control, the same scan flags the bundle before the repair 45 times.

```
mutate_spin3_homology.py {'asserts': 0, 'inexact': 0, 'names': 0, 'div': 0}
run_r4.py {'asserts': 0, 'inexact': 0, 'names': 0, 'div': 0}
verify_spin3_homology.py {'asserts': 0, 'inexact': 0, 'names': 0, 'div': 0}
files 8, folded strings 2739, private terms 28, problems 0
PYCACHE=0
sha256sum -c: 7 of 7 OK
```

## SHA256SUMS.txt

```
f6e70510eec8b42b362c19fa62195ce67f8e820e94e0d9e8ce7c4d7872e62ef3  MANUSCRIPT.md
322e1c90da8afa1b9ebb3fe7325e5b879d0f2cc030006fc22b30b43bd2d15a1f  R4_RECEIPT.json
0ff23b3ec5ab18ac8b8368fb33163c49d216932d7562281fa3a1ecd3cd76934e  STUDY_REPORT.md
147850b53d2e2d1330e7912b0d350d239dd70f53fb9108675e0e8dad6e1201c6  mutate_spin3_homology.py
1e153da36419f4c1783690c47c039916bfd875e09385e5854e72a0adda06aa30  run_r4.py
f5f1808aeda21bfcea5385d066a76e1560c7c88eb8cce113f351d7edb81a57dd  spin3_chirality_homology_certificates.json
492fdea8081b5f0160b44a85aa72969446bd9d37a7a2c8eb10e3769604af705e  verify_spin3_homology.py
```

## Limits

* The templates and digests live in the verifier. Someone who edits the documents and the verifier together can still seal a false text; a trusted copy of the manifest remains necessary.
* `reviewed_text` detects change only. The written proofs, including the new proof of Theorem 13, are not machine checked and not refereed.
* Intended edits to the prose now require updating the digests in `verify_spin3_homology.py`.
* The two seals are moved one after the other, with restoration if a move fails. A crash between the two moves would leave a mismatch that `--check` and `sha256sum -c` report.
* The earlier local receipt `OPUS73_RECEIPT.md` was moved, unchanged, from the study folder to this folder. Its hashes describe the bundle before the repair.
