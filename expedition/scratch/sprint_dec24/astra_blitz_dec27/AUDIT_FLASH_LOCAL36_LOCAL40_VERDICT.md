# AUDIT FLASH — Independent Blinded Verification: LOCAL36 (5 CSS qLDPC) & LOCAL40 (21 Permutation Arrays)

Auditor: independent adversarial pass, zero shared code, sandbox `$HOME/.cache/aletheia-snaps/audit_qldpc100_perm21/` (deleted after audit). Sources untouched (re-verified `sha256sum -c` RC=0 post-audit; no unlisted files).

## Package A — 5 Break-100 CSS qLDPC codes (`local36_qldpc_break100_frontier/deliverable`)

| # | Check | Result |
|---|-------|--------|
| 1 | Archive & checksums | PASS — 49/49 OK in tree and after tarball extract; 0 junk files |
| 2 | Independent math audit | PASS — fresh verifier: H_X·H_Z^T=0 (mod 2), max check wt = w (8/8/6/7/5), k = n−rank−rank exact (204/242/88/162/64), all 10 witnesses valid (zero syndrome, outside rowspace, wt = d); negative control detected. Submission: `verify.sh audit` all matched; C++17 clean `-Werror` build; spot-check 768-64-13 C++ nodes 615025/370/391784/358 = cpp.csv; 3-mode Python oracle = python.csv; tamper 111/111 rejections = negative.csv; challenge-codes.zip byte-identical + schema-sane |
| 3 | Lean 4.37.1 rebuild | PASS — `leanprover/lean4:v4.37.1`, Init-only, 132 theorems, `lake build --wfail` RC=0, 0 sorryAx, axioms = only propext/Classical.choice/Quot.sound (20 theorems axiom-free; matches axioms.csv 20/1/39/72), `leanchecker --fresh -v CyclicChecks` RC=0 |
| 4 | Honest scope | PASS — README states live board top 124.18 and Lean-vs-C++/Python split; LIMITS.md scopes ceiling proofs to fixed pairings, others open |
| 5 | Prose & hygiene | PASS — apros gate `--dupes --strict`: 0 failures, 0 warnings (3 docs); 0 hits for /home/, /Users/, LOCAL36/40, LPI-, SOP-, Track S, EXP-Q, AUDIT-, CS-, secrets |
| 6 | Teardown | PASS — sandbox chmod + deleted; source tree re-verified 49/49 RC=0 |
| 7 | Verdict receipt | PASS — this file |

**A: 7/7 PASS.** SHA256SUMS digest: `8ce3691b6e53811c81cd0dbb46543ab14767f5d79aee52d2f698fcc3215a7c94`.

## Package B — 21 permutation array bounds (`local40_permutation_arrays_wave2/deliverable`)

| # | Check | Result |
|---|-------|--------|
| 1 | Archive & checksums | PASS — 44/44 OK in tree and after archive extract; 0 junk files. Note: ships `permutation-arrays-wave2.zip`, no `deliverable.tar.gz` |
| 2 | Independent math audit | PASS — fresh C verifier fully checked ALL 21 arrays (not just spot-checks): every row a permutation, all rows distinct, max pairwise agreement = 1 ⇒ min Hamming distance exactly n−1 = d, and m = (q−1)(q²−1)+r exactly for n = q²+r (incl. M(85,84)=644, M(261,260)=3830, M(363,362)=6482, M(534,533)=11621); 3 negative controls (overclaim, duplicate row, crafted 2-agreement) all detected. Submission: baseline.py/groups.py match; replay.cpp clean build, regeneration byte-identical, counts.txt match, `--check` match; oracles 6/6 (2 programs × 3 modes); tamper 882/882 rejections; search.cpp output = small.txt |
| 3 | Lean 4.37.1 rebuild | PASS — v4.37.1, Init-only, `lake build --wfail` RC=0, exactly 55 `#print axioms` all "does not depend on any axioms" (incl. 21 PA.bound*), 0 sorryAx, `leanchecker --fresh -v Records` RC=0 |
| 4 | Honest scope | PASS — FINDINGS.md states Dec-4 and prior comparison bounds with sources; "Priority outside those sources and optimality remain open" |
| 5 | Prose & hygiene | PASS — apros gate `--dupes --strict`: 0 failures, 0 warnings (4 docs); 0 hits on ID/path/secret scan |
| 6 | Teardown | PASS — sandbox deleted; source tree re-verified 44/44 RC=0 |
| 7 | Verdict receipt | PASS — this file |

**B: 7/7 PASS.** SHA256SUMS digest: `e756750048448d8b9e5ecb7f63b562c552a79f05be4d7c80d3c45a522162a9e1`.

## Defects / scope notes

1. Package B has no `deliverable.tar.gz` (archive is `permutation-arrays-wave2.zip`) — packaging deviation, contents verified via the zip.
2. Package A distance lower bounds (d ≥ claimed) rest on exhaustive searches; per audit rules only 768-64-13 was re-run end-to-end (both C++ and Python, exact node-count match). The other four codes' exhaustive trees were not re-executed (hours each); their witnesses, ranks, weights and orthogonality were independently verified, proving d ≤ claimed.
3. Package A Lean theorems use Lean's standard axioms (propext, Classical.choice, Quot.sound) — no custom axioms, no sorry; Package B is fully zero-axiom.
4. `M(534,533) ≥ 11,621` independently confirmed: 11,621 distinct permutations of 534 letters, pairwise Hamming distance ≥ 533 (max agreement 1), bound (q−1)(q²−1)+r = 22·528+5 met exactly.
