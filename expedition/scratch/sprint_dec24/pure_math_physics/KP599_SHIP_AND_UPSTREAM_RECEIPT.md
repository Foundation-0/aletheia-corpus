# KP599 Ship and Upstream Receipt

Date: 2026-12-30. Study: Kneser-Poulsen #599 wall-local criteria (Theorem A and Theorem B proved,
B strictly extends A, N1_provisional). Source: cross-family audited patched tree
(`kp599_blinded_audit_r1/review/patched/`, verdict PASS_WITH_FIXES, 9/9 R4).

## Ship 1: Foundation-0/math0 PR

- PR: https://github.com/Foundation-0/math0/pull/516 (OPEN, base `main`)
- Branch: `feat/kp599-wall-local-criteria`
- HEAD SHA: `29f3b405ce5790e1a055c1a6915881dd1300c627`
- Single clean commit, no co-author trailers, 10 files added under
  `studies/kp599-wall-local-criteria/` (README.md, KNESER_POULSEN_599_REPORT.md, CLAIMS_SPEC.md,
  PRIOR_ART_KP599.md, verify_kp599.py, independent_recheck.py, mutate_kp599.py, run_r4.py,
  R4.json, SHA256SUMS). No third-party PDFs committed; Bezdek-Connelly arXiv:math/0108098 and
  Gorbovickis CDM 9(1) 2014 are cited by bibliographic reference and URL in PRIOR_ART_KP599.md.
- Text prep: all em/en dashes removed (0 residual U+2014/U+2013), internal workflow labels and
  vendor/model names removed (0 hits), referee-example wording neutralized, PDF hash table
  replaced by URL citations, SHA256SUMS regenerated after all final edits.

## Verification (staged tree, before push)

- `python3 -I -B run_r4.py`: 9/9 runs exit 0, empty stderr, byte-identical stdout across
  `-I -B`, `-I -O -B`, `-I -B -W error`. stdout SHA-256 per script identical to the audited
  receipt (verify 40f3523f..., recheck 70189c67..., mutate 7fce25ce...); regenerated R4.json
  byte-identical to the audited R4.json.
- verify_kp599.py: 77/77 checks pass. independent_recheck.py: 76/76 claims confirmed.
- mutate_kp599.py: 53 mutants, 53 killed, 0 survived, 0 invalid, 0 crashes; 0 bare `assert`
  statements in the four scripts.
- `sha256sum -c SHA256SUMS`: 9 entries, 9/9 OK.
- Read-only execution (chmod -R a-w throwaway copy): verify_kp599.py and independent_recheck.py
  run clean (exit 0, empty stderr) with no writes. run_r4.py fails with PermissionError (it
  writes R4.json and R4_logs/). mutate_kp599.py fails with PermissionError because its private
  mutant copy preserves the read-only mode; it requires a writable source tree (as staged).
- Leak scan (staged and fresh clone): WEIGHTS 0, third-party PDFs 0, /home/<user> paths 0,
  secrets 0, internal IDs (ASTRA-/OPUS-/LPI-/SOP-/CS-/EXP-/KG-/AUDIT-) 0, model/vendor/CLI
  names 0, __pycache__ 0, em/en dashes 0.

## Verification (separate fresh clone, after push)

- Fresh clone of `feat/kp599-wall-local-criteria` at HEAD 29f3b405: `sha256sum -c SHA256SUMS`
  9/9 OK on the pristine clone; `run_r4.py` 9/9 with parity; `sha256sum -c` again 9/9 OK after
  the R4 rerun (R4.json rewritten byte-identically); leak scan all zeros.

## apros writing gate (verify_apros_gate.py)

- README.md `--dupes --strict`: 0 fail / 0 warn (staged).
- PR body `--dupes --strict`: 0/0 staged; re-fetched live via `gh pr view`: 0/0.
- math0#54 comment `--dupes --strict`: 0/0 staged; re-fetched live via `gh api`: 0/0.
- solved-conjectures#599 comment `--dupes --strict`: 0/0 staged; re-fetched live via
  `gh api`: 0/0.
- KNESER_POULSEN_599_REPORT.md, CLAIMS_SPEC.md, PRIOR_ART_KP599.md `--strict`: 0 fail each
  (A8 paragraph-length warnings only, 32 total; A8 is warning-only and not required to be zero
  for these technical documents).
- Every PR body and issue comment ends with the exact line
  `Posted via an automated research workflow on behalf of ahrazzle.`

## Ship 2: Foundation-0/math0#54 tracker comment

- https://github.com/Foundation-0/math0/issues/54#issuecomment-8236287672 (live gate 0/0).

## Ship 3: 1337isnot1337/solved-conjectures#599 comment

- Issue #599 is OPEN with no prior comments; per the #3519 pattern the result was announced on
  the open issue thread (no unsolicited main PR). AGENTS.md policy checked.
- https://github.com/1337isnot1337/solved-conjectures/issues/599#issuecomment-8236288185
  (live gate 0/0). Summarizes Theorem A (joint affine rank <= d+2, strictly generalizes
  Gorbovickis without perturbation, sharp at d+2), Theorem B (radial power-ownership lifting
  rank to d+4, strict separation from A via the dim-6 rank-10 construction, triangle identity),
  the Gram-difference inertia test, honest scope (unrestricted KP for d >= 3 open,
  N1_provisional), and links PR #516.

## Staging cleanup

- `$HOME/.cache/pr_stage/kp599-wall-local/` deleted (confirmed absent).
- `$HOME/.cache/pr_stage/kp599-wall-local-fresh/` deleted (confirmed absent).
- No staging ever touched `/tmp`; all staging lived under `$HOME/.cache/pr_stage/`.
