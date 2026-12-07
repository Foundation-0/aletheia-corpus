# Brief: council-p393-p395-r2 (Concurrent Blinded R2 Audit of `studies/p393_p395_cgls_grind/` `@432637dd0c3b`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.

## Target & Snapshot Hygiene
- Target: `$HOME/Projects/expedition/studies/p393_p395_cgls_grind/` (`432637dd0c3b`, `84` Pure-`Init` Lean 4.36.0 theorems + live `DiagMechanism.lean` + `189/189` mutate; already pushed to team repos under Push-First Collab!).
- R1 report for closure verification (do NOT inject into blinded prompt!): `$HOME/Projects/expedition/verification/reports/AUDIT_P393_P395_CGLS_GRIND_R1.md` (`0 P0 | 3 P1 | 6 P2`).
- Snapshot root: `$HOME/.cache/aletheia-snaps/p393_p395_audit/r2/` (clean copy excluding `.lake/build`, `.git`, `__pycache__`; `chmod -R a-w`; delete cleanly post-verdict so `SNAP_GONE=1`).

## Blinded External Verification (`SOP-11`)
1. Run blinded external R2 audit via `scripts/ext_worker_run.py` using **`commandcode`** with **`deepseek-v4-pro`** (different model family from R1's qwen; fail-closed `rc=2`, fallback `grok`/`grok-4.7` ONLY if commandcode fails; **ZERO Claude** per H4; **ZERO model/vendor/tier/CLI names inside the audit prompt itself**!).
2. Instruct the external reviewer to perform a fresh ruthless blinded audit of `Spec.lean`, `VerifyAxioms.lean`, `DiagMechanism.lean`, `PREREGISTRATION.md`, `verify_p393_p395.py`, `test_p393_p395.py`, `results.json`, `REPORT.md`. Return `P0`/`P1`/`P2` + verdict (`PASS` iff `0 P0` and `0 P1`, else `REVISE`).
3. Independently verify on the live directory (CPU-only, `nice -n 10`):
   - `PREREGISTRATION.md` unchanged (`f5f1085db409...`).
   - `lake build` + `leanchecker --fresh Spec` & `leanchecker --fresh VerifyAxioms` `RC=0` (`84/84`, `0` forbidden axioms).
   - `3x -I -B` bit-identical on `verify_p393_p395.py` (`--live-lean --check` + default) & `test_p393_p395.py`.
   - `aletheia mutate --max-mutants 0` on `verify_p393_p395.py`.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/studies/p393_p395_cgls_grind" --safety-scan --include-host-hygiene --prereg-check --plan-commit a6210e238cca --data-commit 432637dd0c3b --lean-audit --allow-project-import Spec --strict-ancestors` (`0` findings).
4. Verify R1 closure (`3/3 P1 + 6/6 P2`), save blinded critique to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_P393_P395_R2.md`, write `$HOME/Projects/expedition/verification/reports/AUDIT_P393_P395_CGLS_GRIND_R2.md`, append row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, run `audit-check --safety-scan --include-host-hygiene` on the report (`0` findings), and clean up snapshot (`SNAP_GONE=1`).

## Done Contract
Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `PASS`/`REVISE`, `P0|P1|P2`, R1 `3/3 P1 + 6/6 P2` closure status, Lean/mutate/audit receipts, report path + SHA-256, `SNAP_GONE=1`) and `swarm_wait(since=<head>)` in the SAME final turn.
