# Brief: council-p396-r2 (Concurrent Blinded R2 Audit of `studies/p396_cispo_muon_exact/` `@ef16aabe4f0b`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.

## Target & Snapshot Hygiene
- Target: `$HOME/Projects/expedition/studies/p396_cispo_muon_exact/` (`ef16aabe4f0b`, `87` Pure-`Init` Lean 4.36.0 theorems + `cispo_objective.py` + `49/49` & `37/37` mutate; already pushed to team repos under Push-First Collab!).
- R1 report for closure verification (do NOT inject into blinded prompt!): `$HOME/Projects/expedition/verification/reports/AUDIT_P396_CISPO_MUON_R1.md` (`0 P0 | 2 P1 | 8 P2`).
- Snapshot root: `$HOME/.cache/aletheia-snaps/p396_audit/r2/` (clean copy excluding `.lake/build`, `.git`, `__pycache__`; `chmod -R a-w`; delete cleanly post-verdict so `SNAP_GONE=1`).

## Blinded External Verification (`SOP-11`)
1. Run blinded external R2 audit via `scripts/ext_worker_run.py` using **`qwen`** with **`qwen4-max`** (different model family from R1's grok; fail-closed `rc=2`, fallback `commandcode`/`deepseek-v4-pro` ONLY if qwen fails; **ZERO Claude** per H4; **ZERO model/vendor/tier/CLI names inside the audit prompt itself**!).
2. Instruct the external reviewer to perform a fresh ruthless blinded audit of `Spec.lean`, `VerifyAxioms.lean`, `PREREGISTRATION.md`, `verify_p396.py`, `cispo_objective.py`, `test_p396.py`, `results.json`, `REPORT.md`. Return `P0`/`P1`/`P2` + verdict (`PASS` iff `0 P0` and `0 P1`, else `REVISE`).
3. Independently verify on the live directory (CPU-only, `nice -n 10`):
   - `PREREGISTRATION.md` unchanged (`34ebaf9c4b4a...`).
   - `lake build` + `leanchecker --fresh Spec` & `leanchecker --fresh VerifyAxioms` `RC=0` (`87/87`, `0` forbidden axioms).
   - `3x -I -B` bit-identical under `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES=""`) AND clean bare `python3` fail-closed check.
   - `aletheia mutate --max-mutants 0` on `verify_p396.py` AND `cispo_objective.py`.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/studies/p396_cispo_muon_exact" --safety-scan --include-host-hygiene --prereg-check --plan-commit 98203aeb217d --data-commit ef16aabe4f0b --lean-audit --allow-project-import Spec --strict-ancestors` (`0` findings).
4. Verify R1 closure (`2/2 P1 + 8/8 P2`), save blinded critique to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_P396_R2.md`, write `$HOME/Projects/expedition/verification/reports/AUDIT_P396_CISPO_MUON_R2.md`, append row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, run `audit-check --safety-scan --include-host-hygiene` on the report (`0` findings), and clean up snapshot (`SNAP_GONE=1`).

## Done Contract
Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `PASS`/`REVISE`, `P0|P1|P2`, R1 `2/2 P1 + 8/8 P2` closure status, Lean/mutate/audit receipts, report path + SHA-256, `SNAP_GONE=1`) and `swarm_wait(since=<head>)` in the SAME final turn.
