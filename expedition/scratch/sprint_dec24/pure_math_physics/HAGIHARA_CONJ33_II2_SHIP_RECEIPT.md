# Ship receipt: Hagihara Conjecture 3.3 Case (II-2) proof (N1_provisional)

Date: 2026-12-30. Local working record; not posted anywhere.

## Live artifacts

- PR: https://github.com/Foundation-0/math0/pull/512
- Branch: `feat/hagihara-conjecture-3-3-case-ii2` (from `origin/main`)
- HEAD SHA: `6a6d9bae6e9aea638915abf7d2eeaec531f58ff1`
- Commit: single line, "Add Hagihara Conjecture 3.3 case (II-2) necessity proof study with exact verifiers", no co-author trailers
- Study directory: `studies/hagihara-conjecture-3-3-case-ii2/`, 12 files (11 manifest entries + SHA256SUMS)
- math0#54 comment: https://github.com/Foundation-0/math0/issues/54#issuecomment-8233167672

## Audit fixes applied (B1-B4, N1-N3)

The shipped tree is the blinded-audit baseline (`hagihara_conj33_blinded_audit_r1/runs/baseline/`, whose
file hashes match the patch pre-image SHA256SUMS exactly) plus `candidate_hardening.patch` applied with
`patch -p1 --fuzz=0`: zero rejected hunks, confirmed by byte-equality with the audit's own patched tree
(`runs/final_patch/`, manifest digest `5a4e62d1...`) for every file the patch touches.

- B1: Corollary 4 restated for real-algebraic inputs (coefficients and initial values), successful
  branch certificate and exceptional subspace stated separately.
- B2: renewal prefix corrected (fresh K, prefix from N_K), parameter ranges fixed (0 < eps < 27q0),
  nth-root growth rate with polynomial-prefactor caveat.
- B3: statement target, roles, protocol parameters, E1-E3 inputs and six ordered initial triples
  pinned in both checkers; reduced rationals and unpadded witness lists required.
- B4: input size bounds (65536-byte certificate cap, 128-char rationals, 64-digit integers,
  exponent range 0..4, degree <= 3 reduced examples), clean rejection of missing files and extra
  arguments.
- N1: boundary qualifications corrected (cancellation explanation, M > 0, p2 = 0 exceptions,
  uncovered-parameter descriptions).
- N2: machine checks delimited to the finite/stored data; analytic steps explicitly not machine-checked.
- N3: `N1_provisional` retained for Theorem 1 and the full Case (II-2) necessity statement.

Post-patch hygiene reflow (prose only, no mathematical content changed; verified by normalized
word-diff against the audited tree): report renamed to `CONJECTURE_3_3_CASE_II2_REPORT.md`,
campaign tags scrubbed from titles/prose ("CANDIDATE", "Wave 2", "wave-1 target"), all U+2013/U+2014
replaced with ASCII hyphens, paragraphs reflowed under the 420-char gate limit, duplicate #3904
reference removed, `README.md` added in the style of PR #511, and two docstring lines in
`verify_wave2_exact.py` updated to the new report filename. `PRIOR_ART_WAVE2.md` keeps its filename
per the task's mandatory-rules file list (the apros gate does not flag WAVE2); its title and campaign
prose were cleaned. Certificate schema kept as `candidate-wave2-cert-v1` (task-permitted; matches the
patched verifiers and the probe's pinned mutants). Certificate JSON, `independent_recheck.py`,
`mutate_wave2_exact.py`, `build_cert.py`, `run_R4.sh` and `R4.json` are byte-identical to the audited
patched tree.

## Verification results (release tree, then fresh clone)

- Primary verifier `verify_wave2_exact.py`: ACCEPT, 12 checks (V00-V11), all 3 modes.
- Independent rechecker `independent_recheck.py`: ALL CHECKS PASS, 103 checks, all 3 modes.
- Mutation suite `mutate_wave2_exact.py`: 681/681 mutants killed, 0 survived, 0 crashed, all 3 modes.
- R4 parity (`run_R4.sh`, modes `-I -B`, `-I -O -B`, `-I -B -W error`, with
  `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`, Python 3.14.8): 9/9 runs exit 0,
  0 stderr bytes, byte-identical stdout per script, `all_rc0_no_stderr_identical: true`.
  R4.json is byte-identical to the audited record and reproducible (SHA256SUMS still passes after a
  fresh-clone rerun).
- Adversarial probe (`adversarial_probe_conj33.py --strict`, run against a writable scratch copy
  outside the repo, since deleted): 120/120 cases clean (60 per verifier: 3 valid controls accepted,
  57 clean rejections, 0 unexpected accepts, 0 unclean errors); integrity check passed (changed report
  rejected, changed manifest rejected). The scratch probe copy was adapted only in its pinned manifest
  anchor (new release manifest digest `d38c8927...`), manifest entry count (10 -> 11, README added) and
  report filename; all probe logic and mutants unchanged. The probe is not committed.
- `sha256sum -c SHA256SUMS`: 11/11 OK, exit 0, on the release tree and on the fresh clone
  (before and after the R4 rerun).

## apros gate and leak scans

- Gate (`verify_apros_gate.py --dupes --strict`), staged: 0 failures, 0 warnings on `README.md`,
  `CONJECTURE_3_3_CASE_II2_REPORT.md`, `PRIOR_ART_WAVE2.md`, `CLAIMS_SPEC.md`, the PR body and the
  math0#54 comment.
- Gate, live re-fetched: PR #512 body 0/0 (byte-identical to staged except a trailing newline);
  math0#54 comment 0/0; fresh-clone markdown files 0/0.
- Leak scans (em/en dashes U+2013/U+2014, host paths, @-mentions, internal IDs OPUS/ASTRA/LPI/SOP/CS/
  EXP-Q/Track S/AUDIT/W18/W19/BRIEF, vendor and model names, *.log/*.pyc/__pycache__/WEIGHTS=0):
  0 hits on every committed file, the staged and live PR body, the staged and live issue comment, and
  the fresh clone. The only `@` characters in the tree are Python `@staticmethod` decorators in the two
  checker scripts (code syntax, not prose mentions).
- Both the PR body and the issue comment end with the exact footer line
  "Posted via an automated research workflow on behalf of ahrazzle."

## Cleanup

- Deleted `$HOME/.cache/pr_stage/math0_hagihara_conj33_ii2/` (staging clone).
- Deleted `$HOME/.cache/pr_stage/math0_hagihara_conj33_ii2_fresh/` (fresh-clone verification copy).
- Deleted the adversarial-probe scratch directory and all R4 temp directories.
- No `BRIEF_*`, `*.log`, `__pycache__` or `*.pyc` files were committed; no host-pinned audit files
  (verdict, patch, probe) were committed to the PR.

## Notes and assumptions

- Nothing was posted to `1337isnot1337/solved-conjectures` (per task scope).
- The fresh-clone verification ran on Python 3.14.8, the same interpreter as the audit record.
- The math0#54 comment records the pre-ship local probe result (120/120); the probe itself is not part
  of the repository.
