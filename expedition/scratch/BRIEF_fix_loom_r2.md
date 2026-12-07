# Mission: `fix-loom-r2` — Surgically Close the Single Remaining `P1` (+ `4 P2`) from Blinded R2 Audit (`AUDIT_BASETEN_LOOM_R2.md`) on `EXP-BASETEN-RECURSIVE-LOOM` (`$0` GPU)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Offline ONLY (`$0` GPU, `ACTIVE_CONTAINERS=0`):** Read `$HOME/Projects/expedition/verification/reports/AUDIT_BASETEN_LOOM_R2.md` completely.
- **Zero Auditor Names / Host Paths** in study artifacts.

## Required Surgical Closures (`1 P1 + 4 P2`)
1. **`[P1-5 REOPENED]`** Fix `verify_study.py:830-883,938-942`: when `--skip-sha256sums` or `--skip-stage1-disk` is passed, NEVER omit `G7`/`G8` or return `overall_pass=True` & `rc=0`! Set skipped gates explicitly to `False` (`gate_verification_scope = "partial_skipped"`), `overall_pass = False`, and non-zero exit code (or require full checks for `overall_pass=True`), AND update `test_verify_study.py:215-218` to assert fail-closed behavior!
2. **Close ALL `4 P2`s:**
   - `G7`: enforce exact `28`-file completeness set parity (`:832-855`).
   - `compile_betaedit_nullspace_patch` (`loom_gate:505-518`): reject rank-0 (`certified_pass=False`)!
   - Replace literal `forbidden_axioms_after=0` (`modal:962,969`) with derived count or explicit scope comment/check.
   - Close the `2` `_require_bool` guard survivors in `verify_study` (`:206, :497` -> `51/51` `100%`!).
3. **Final Verification Gates:**
   - Re-verify `96/96` ref + `20/20` W2 + `4/4` W1 Lean `4.36.0` (`leanchecker --fresh RC=0`).
   - `3x -I -B` bit-identical (`verify_study.py`, `pytest`, `0` asserts), `mutate` `100%` across ALL 5 modules including `_require_bool` (`51/51`), `audit-check 0`, `SHA256SUMS` regenerated & verified (`28/28`).
   - Update `verification/AUDIT_LOG.md`.
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, paths + SHA-256 + mutate + audit-check 0) + `swarm_wait(since=<head>)` in the same final turn!
