# Brief: council-p400-r2 (Blinded External R2 Audit of `studies/p400_beckmann_bbp_exact/` — Cross-Architecture Verification)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.

## Target & Snapshot Hygiene
- Target directory: `$HOME/Projects/expedition/studies/p400_beckmann_bbp_exact/` (commit `9e961d4`, `82` Pure-`Init` Lean 4.36.0 theorems + exact-Q Beckmann-Hodge-Farkas & `bbp_early_stop.py`).
- R1 report for closure verification (do NOT expose inside blinded prompt; summarize closure checklist neutrally or verify closures independently in your report!): `$HOME/Projects/expedition/verification/reports/AUDIT_P400_BECKMANN_BBP_R1.md` (`0 P0 | 3 P1 | 12 P2`).
- Snapshot root: `$HOME/.cache/aletheia-snaps/p400_audit/r2/` (clean copy excluding `.lake/build`, `.git`, `__pycache__`; `chmod -R a-w`; delete cleanly post-verdict so `SNAP_GONE=1`).

## Blinded External Verification (`SOP-11`)
1. Run blinded external R2 audit via `scripts/ext_worker_run.py` using **`qwen`** with **`qwen4-max`** (different model family from R1; fail-closed `rc=2`, fallback `commandcode`/`deepseek-v4-pro` ONLY if qwen fails; **ZERO Claude** per H4; **ZERO model/vendor/tier/CLI names inside the audit prompt itself**!).
2. Instruct the external reviewer to perform a fresh ruthless blinded audit of the entire study (`Spec.lean`, `VerifyAxioms.lean`, `PREREGISTRATION.md`, `verify_p400.py`, `bbp_early_stop.py`, `test_p400.py`, `results.json`, `REPORT.md`), specifically scrutinizing `IsBoundedSignAligned` / `beckmann_cycle_subtraction_strict_improvement`, `KG_A_EXACT_Q` Hodge+Pythagoras gating, `KG_B_BENCHMARK` exact-Q BBP gating, `bbp_early_stop.py`, strict JSON, R5 controls, and report parity. Return `P0`/`P1`/`P2` + verdict (`PASS` iff `0 P0` and `0 P1`, else `REVISE`).
3. Independently verify on the live directory (CPU-only, `nice -n 10`):
   - `PREREGISTRATION.md` unchanged (`sha256` matches `3f4f2169efde...`).
   - `lake build` + `leanchecker --fresh Spec` & `leanchecker --fresh VerifyAxioms` `RC=0` (`82/82`, `0` forbidden axioms).
   - `3x -I -B` bit-identical on `verify_p400.py` (`--live-lean --check-report` + default) & `test_p400.py`.
   - `aletheia mutate --max-mutants 0` on `verify_p400.py` AND `bbp_early_stop.py`.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/studies/p400_beckmann_bbp_exact" --safety-scan --include-host-hygiene --prereg-check --plan-commit e03438a24ef8 --data-commit 9e961d4 --lean-audit --allow-project-import Spec --strict-ancestors` (`0` findings).
4. Verify R1 closure (`3/3 P1 + 12/12 P2`), save blinded critique to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_P400_R2.md`, write `$HOME/Projects/expedition/verification/reports/AUDIT_P400_BECKMANN_BBP_R2.md`, append row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, run `audit-check --safety-scan --include-host-hygiene` on the report (`0` findings), and remove snapshot (`SNAP_GONE=1`).

## Done Contract
Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `PASS`/`REVISE`, `P0|P1|P2`, R1 `3/3 P1 + 12/12 P2` closure status, Lean/mutate/audit receipts, report path + SHA-256, `SNAP_GONE=1`) and `swarm_wait(since=<head>)` in the SAME final turn.
