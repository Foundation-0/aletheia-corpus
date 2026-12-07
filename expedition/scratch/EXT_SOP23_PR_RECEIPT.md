# SOP-23 / CS-32 receipt
- Repo: Foundation-0/aletheia (local clone), branch `feat/sop23-cs32-reciprocal-upstream`
- Commit: `29bb46b41a22c166a5bb2fd5eac6585df544b3c2` (signed off, not pushed, no PR opened)
- Files (5, +530/-1): `aletheia/upstream_reciprocity.py` (new), `tests/test_cs32_upstream_reciprocity_r5.py` (new), `spec/proposals/CS32_UPSTREAM_RECIPROCITY.md` (new), `CHANGELOG.md`, `AGENTS.md`
- Tests: `tests/run_all.py` 384/384 OK under `-I -B`, `-I -O -B`, `-I -B -W error`; 0 warnings; 0 `__pycache__`
- R5: `aletheia mutate --max-mutants 0` on the new module: 35/35 killed (100%). `audit-check .` (CI args): passed, 0 bare asserts
- Hygiene: `git diff --check` clean; 0 CR; 0 home paths, internal IDs or model/vendor names in the diff
- Numbering note: neither this branch nor origin/main has CS-30/31 or SOP-21/22 (latest are CS-29 and SOP-20). The CS-32/SOP-23 numbers were used as requested, so the sequence has a gap unless those land first.
- Commit message ends with the required co-author trailer, which names a model; amend it before pushing if that conflicts with the no-vendor-names rule.

## PR title
feat(gates): add CS-32 / SOP-23 mandatory reciprocal upstream contribution gate

## PR body
Adds `aletheia/upstream_reciprocity.py`, a fail-closed checker for the **Upstream Reciprocity Gap (`CS-32`)** that enforces **`SOP-23`**: when an excavated originating public repository yields verified findings, bug/stub/vacuity catches, strengthened proofs or compatible extensions, each one goes back to that repository as a PR or constructive issue that follows its `CONTRIBUTING.md`, style and license.
- Preconditions: `is_private == false`, verification `PASS`, target is the originating repo (not a fork), Law-4 attribution plus oracle class and scope limits, and no host paths, internal IDs or secrets in the outbound text.
- Measured (R7) `reciprocity_q = contributed / owed` in exact `Fraction`. Below the threshold (default `1/1`) it fails with `UPSTREAM_RECIPROCITY_GAP`. Only three structural waivers are allowed, and each needs an https evidence URL.
- Scope: the gate checks a declared record and does not query the host. Spec: `spec/proposals/CS32_UPSTREAM_RECIPROCITY.md`.
- Verification: 384/384 tests in 3 R4 modes; R5 kills 35/35 mutants; audit-check passes.
