# Brief: council-soko-pr3-r2

Role: Blinded multi-arch external-CLI council router (`SOP-11`) running focused R2 verification of `ahrazzle/soko` local branch `pr/rescue-confident-euler @ c7f972ed92ce2c3ba8939932f8f11e9b5a2679c3` before pushing/opening PR 3 (`$0` push).

## Mandatory Profiles & Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
- Enforce **H4 (0 Claude)** — run 2 independent non-Claude external CLI architectures via `scripts/ext_worker_run.py` (Tier-P1: `hermes` + `vibe`).
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside the blinded prompt sent to external auditors!
- Snapshot the R1->R2 delta (`7f30d25b..c7f972ed`) + full modified files (`plan.py`, `receipts_analysis.py`, `tests/test_cold_start_plan_and_receipts.py`) + PR 3 body in `SOKO_PR_PACKAGE.md` from `$HOME/Projects/expedition/worktrees/soko-pr-prep` into `$HOME/.cache/aletheia-snaps/soko_pr3_r2_audit/` (remove snapshot cleanly after verdict).

## Audit Scope
Verify both R1 P1 fixes from `AUDIT_SOKO_PRS_R1_DEC05.md` (`1cfa135a`) + regression checks:
1. `plan.py`: verify `P~F` / unknown-op fail-closed `ValueError` (zero silent fallthrough!), tested under `python3 -I -B`, `-I -O -B`, `-I -B -W error`.
2. `receipts_analysis.py`: verify Py3.10+ syntax compatibility (no nested f-string `SyntaxError` on Py3.10/3.11/3.12/3.14; check AST parse with `feature_version=(3, 10)`!).
3. `tests/test_cold_start_plan_and_receipts.py`: verify non-vacuous assertions (0 bare `assert`s or clean `unittest` methods that run under `-O`!).
4. Verify `0` host paths, `0` secrets, `0` internal IDs in diff & PR 3 description, `0` merge conflicts with `main`, PR `#80`, and PR `#81`.
5. Emit exact `P0 | P1 | P2` counts and explicit verdict: `CLEAR_FOR_PUBLIC_PR` or `FIX_REQUIRED`.

## Deliverable
- Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_SOKO_PR3_R2_DEC05.md`
- Append verdict record to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Clean up `$HOME/.cache/aletheia-snaps/soko_pr3_r2_audit/` post-verdict.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with report path, SHA-256, `P0|P1|P2`, exact verdict) + `swarm_wait`.
