# OPUS73C polish receipt: Spin(3) irreps, chirality invariants, F2 homology

Local file, outside the study folder and outside its `SHA256SUMS.txt`. CPU only, exact arithmetic only.

**Result.** The 4 findings of `AUDIT_OPUS73B_DELTA_VERDICT.md` (1 P1, 3 P2) are closed. `run_r4.py --write --jobs 2`, the following `run_r4.py --check --jobs 2` and `sha256sum -c SHA256SUMS.txt` all pass. No theorem was withdrawn, and the certificate file is unchanged.

## Closures

| Finding | What was done |
|---|---|
| 1. P1, prose binding | All 17 overview rows (`MANUSCRIPT.md:13-29`, with the table header) form one template in `theorem_statements`; a row outside the template is also rejected. The cutoff in row 5(c) is the new fact `P1.cg_max_degree = 4`: the largest degree among the couplings that passed the equivariance check, which must be the complete set up to that degree. The standalone quartic correction in the study report has its own template, filled from `P2.quartic.ratio` and `P2.quartic.cited_ratio`. Both audit edits (`l <= 4` to `l <= 5`; U - 3P and U - 4P swapped) were added to the perturbation suite and to the fresh-write suite, assigned to `theorem_statements`, which runs before `reviewed_text`. |
| 2. P2, odd sum | The overview row of Theorem 7 and its template now say "Odd triple contractions". Recomputed with the bundle's own routines: I_222 = -1179648 on {+e3, -e3}. |
| 3. P2, file system | See the next section. |
| 4. P2, Theorem 8 | The 4, 6 and 12 point families are labelled "generically" in Theorem 8(b), in the overview row and in the study report. A paragraph in Theorem 8 states that multipoles sum over the listed points, so coinciding points count with multiplicity and the identities hold for all real parameters in this sense. The degenerate examples are computed facts: `P2.distinct.O.1,0,0 = 2`, `P2.distinct.axial.1,2,3,0 = 5`, `P2.distinct.T.1,1,1 = 4`. The verifier also checks that the lists of 4, 6 and 12 points are distinct at (1,2,3), with d = 2. |

Consequential edits: two introductory sentences now mention the overview tables, Appendix A lists the 4 new facts, and 6 of the 24 section digests were refreshed.

## Changes in `run_r4.py`

* `--write` tests the path of `R4_FAILURE.json` at the start and again just before the seals are moved. A directory, a symbolic link, another special file or an unwritable folder gives exit 1 with the seals untouched.
* Missing inputs, exceptions during the tests, and staging or commit errors become structured reports with a stage and a problem list. They go to `R4_FAILURE.json`, or to stdout if that path is unusable.
* An old `R4_FAILURE.json` is removed after staging and before the first move, so no fallible cleanup remains after the commit. Copies of the old seals are staged and moved back if a move fails.
* The line "previous seals untouched" is now measured by comparing the bytes.

## R4 counts (pinned exactly)

| | Before | Now |
|---|---:|---:|
| checks | 41 | 41 |
| cases | 52968 | 52993 |
| facts | 160 | 164 |
| perturbations rejected | 190 (80 data, 63 source, 47 text) | 192 (80 data, 63 source, 49 text) |
| fresh writes refused | 13 | 15 |

Survived, misattributed, exception and bad anchor are all 0. Output of the final check:

```
verifier: 41 checks, 52993 cases, 164 facts
outputs of the 3 modes agree: mutate_json yes, verify_json yes, verify_text yes
perturbations: 192 of exactly 192, tally {"BAD_ANCHOR": 0, "EXCEPTION": 0, "MISATTRIBUTED": 0, "REJECTED": 192, "SURVIVED": 0}
fresh writes of false bundles refused: 15 of exactly 15
PYCACHE=0
receipt identical: True
checksums identical: True
R4 CHECK PASS
```

## Filesystem guard, real runner

Copies under `/tmp/test_opus73c_fs/`, each with one blank line added to the runner so that new seals would differ. Seals are compared by hash, inode and modification time.

```
== missing_man: exit 1, stderr 0, seals (hash, inode, mtime) IDENTICAL, R4_FAILURE: regular file, extra: 
stopped at stage: inputs; the run is incomplete
PROBLEM input missing or not a regular file: MANUSCRIPT.md
previous seals untouched: True
diagnostics in R4_FAILURE.json
R4 WRITE FAIL
{
 "child_processes": {},
 "missing": [
  "MANUSCRIPT.md"
 ],
 "problems": [
  "input missing or not a regular file: MANUSCRIPT.md"
 ],
 "stage": "inputs",
 "status": "FAIL"
}
== dir_failure: exit 1, stderr 0, seals (hash, inode, mtime) IDENTICAL, R4_FAILURE: directory, extra: 
stopped at stage: failure path; the run is incomplete
PROBLEM R4_FAILURE.json is occupied by something that is not a regular file
previous seals untouched: True
diagnostics not stored: R4_FAILURE.json is occupied by something that is not a regular file
DIAGNOSTICS
{
 "child_processes": {},
 "problems": [
  "R4_FAILURE.json is occupied by something that is not a regular file"
 ],
 "stage": "failure path",
 "status": "FAIL"
}
R4 WRITE FAIL
== both: exit 1, stderr 0, seals (hash, inode, mtime) IDENTICAL, R4_FAILURE: directory, extra: 
 "status": "FAIL"
}
R4 WRITE FAIL
== symlink: exit 1, stderr 0, seals (hash, inode, mtime) IDENTICAL, R4_FAILURE: symbolic link, extra: 
stopped at stage: failure path; the run is incomplete
PROBLEM R4_FAILURE.json is occupied by something that is not a regular file
== readonly: exit 1, stderr 0, seals (hash, inode, mtime) IDENTICAL, R4_FAILURE: none, extra: 
stopped at stage: failure path; the run is incomplete
PROBLEM R4_FAILURE.json cannot be written: PermissionError
previous seals untouched: True
diagnostics not stored: R4_FAILURE.json cannot be written: PermissionError
== check_missing: exit 1, stderr 0, seals (hash, inode, mtime) IDENTICAL, R4_FAILURE: none, extra: 
stopped at stage: inputs; the run is incomplete
PROBLEM input missing or not a regular file: MANUSCRIPT.md
receipt identical: False
checksums identical: False
R4 CHECK FAIL
== unreadable: exit 1, stderr 0, seals (hash, inode, mtime) IDENTICAL, R4_FAILURE: regular file, extra: 
stopped at stage: tests; the run is incomplete
PROBLEM tests: PermissionError: [Errno 13] Permission denied: './STUDY_REPORT.md'
previous seals untouched: True
diagnostics in R4_FAILURE.json
R4 WRITE FAIL
```

## Commit-stage faults

The real `main` and `store`, with the test stage replaced by a modified passing receipt so that the commit is reached at once. These are not full runs. In `staging_blocked` the leftover is the directory planted by the test.

```
== clean_commit_with_stale_failure: exit 0, seals CHANGED, R4_FAILURE none, leftovers []
   R4 WRITE PASS
== failure_dir_appears_during_run: exit 1, seals IDENTICAL, R4_FAILURE dir, leftovers []
   PROBLEM R4_FAILURE.json is occupied by something that is not a regular file
   previous seals untouched: True
   diagnostics not stored: R4_FAILURE.json is occupied by something that is not a regular file
   R4 WRITE FAIL
== staging_blocked: exit 1, seals IDENTICAL, R4_FAILURE commit, leftovers ['.SHA256SUMS.txt.staged']
   PROBLEM commit: IsADirectoryError: [Errno 21] Is a directory: './.SHA256SUMS.txt.staged'
   previous seals untouched: True
   diagnostics in R4_FAILURE.json
   R4 WRITE FAIL
== second_move_fails: exit 1, seals IDENTICAL, R4_FAILURE commit, leftovers []
   PROBLEM commit: OSError: [Errno 28] No space left on device
   previous seals untouched: True
   diagnostics in R4_FAILURE.json
   R4 WRITE FAIL
== stale_failure_cannot_be_removed: exit 1, seals IDENTICAL, R4_FAILURE commit, leftovers []
   PROBLEM commit: PermissionError: [Errno 1] Operation not permitted
   previous seals untouched: True
   diagnostics in R4_FAILURE.json
   R4 WRITE FAIL
== exception_in_tests: exit 1, seals IDENTICAL, R4_FAILURE tests, leftovers []
   PROBLEM tests: ValueError: planted
   previous seals untouched: True
   diagnostics in R4_FAILURE.json
   R4 WRITE FAIL
```

## Replay of the audit attack on finding 1

False text with the section digests refreshed, then a fresh `--write`. Before the repair this was sealed.

```
24 24 changed section indices [1]
== cutoff: exit 1 seals IDENTICAL
PROBLEM the verifier does not pass: theorem_statements: MANUSCRIPT.md: overview table differs from the verified statement
24 24 changed section indices [20]
== quartic: exit 1 seals IDENTICAL
PROBLEM the verifier does not pass: theorem_statements: STUDY_REPORT.md: correction of the quartic factor differs from the verified statement
24 24 changed section indices [1, 20]
== both: exit 1 seals IDENTICAL
PROBLEM the verifier does not pass: theorem_statements: MANUSCRIPT.md: overview table differs from the verified statement
```

Overview rows changed one at a time, false facts, and the wording of findings 2 and 4, with `theorem_statements` run alone (each line names the failing check):

```
baseline None
rows 17 lines 13 29 changed rows rejected 17
extra row: theorem_statements
wrong cutoff fact: theorem_statements
P2.quartic.ratio 4 theorem_statements
P2.quartic.cited_ratio 3 theorem_statements
P2.distinct.O.1,0,0 4 theorem_statements
odd dropped: theorem_statements
generically dropped: theorem_statements
I_222 on {+-e3}: (-1179648, 0)
```

## Cleanliness

External scan with constant folding (concatenation, join, chr); the term list stayed outside the bundle.

```
MANUSCRIPT.md {'terms': [], 'nonascii': 0}
R4_RECEIPT.json {'terms': [], 'nonascii': 0}
SHA256SUMS.txt {'terms': [], 'nonascii': 0}
STUDY_REPORT.md {'terms': [], 'nonascii': 0}
mutate_spin3_homology.py {'terms': [], 'nonascii': 0, 'folded': 1127, 'folded_hits': [], 'asserts': 0, 'floats': 0, 'names': 0, 'div': 0}
run_r4.py {'terms': [], 'nonascii': 0, 'folded': 483, 'folded_hits': [], 'asserts': 0, 'floats': 0, 'names': 0, 'div': 0}
spin3_chirality_homology_certificates.json {'terms': [], 'nonascii': 0}
verify_spin3_homology.py {'terms': [], 'nonascii': 0, 'folded': 2546, 'folded_hits': [], 'asserts': 0, 'floats': 0, 'names': 0, 'div': 0}
PYCACHE=0
/tmp/test_opus73c_fs exists: no
MANUSCRIPT.md: OK
R4_RECEIPT.json: OK
STUDY_REPORT.md: OK
mutate_spin3_homology.py: OK
run_r4.py: OK
spin3_chirality_homology_certificates.json: OK
verify_spin3_homology.py: OK
```

## SHA256SUMS.txt

```
b28c170a97ca820bae478b7192ad85ae78f732d0c8a12d6a7d6d0a134eabc510  MANUSCRIPT.md
e9baf743627a6f5469659b215c9f874f31a0356cb02d20704eeb650b6ee410f5  R4_RECEIPT.json
637805efcda5dcf4be210d71c80a88d194b1343a5df09dbbd8ed540cc4b88bea  STUDY_REPORT.md
4576a17efaa550f022630f5a3ac90239f36348feba738a49821fa38c9ea7a846  mutate_spin3_homology.py
6ddc8dc6428da1643b8c2b1f14070653c5ff8deecd04987016075058dd2c49a1  run_r4.py
f5f1808aeda21bfcea5385d066a76e1560c7c88eb8cce113f351d7edb81a57dd  spin3_chirality_homology_certificates.json
b2d10ab83ac2bd21f6242b5f5058dd16fb0a8382f4b98b29e20f1eadf4cb9045  verify_spin3_homology.py
```

## Limits

* Templates and digests live in the verifier. Someone who edits the documents and the templates together can still seal a false text; a trusted copy of the manifest remains necessary.
* Prose outside the templates, including the proofs, is protected against unnoticed change only.
* The two seals are moved one after the other. A crash or power loss between the moves would leave a mismatch, which `--check` and `sha256sum -c` report.
