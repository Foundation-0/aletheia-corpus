# Brief: council-sigma-q-r1 (Concurrent Blinded R1 Audit of `studies/sigma_quarter_commensurability/` `@132e067`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.

## Target & Snapshot Hygiene (`SOP-11b` Concurrent Audit — Already Pushing to Team Repo!)
- Target: `$HOME/Projects/expedition/studies/sigma_quarter_commensurability/` (`a2b225c..132e067`, `157` Pure-`Init` Lean 4.36.0 theorems: `D^* ∝ Sigma^{1/4}|W|^{-1/2}` Lagrange optimality, `Sigma^{1/2}` Chebyshev overshoot, `g16`/`g64` block-commensurability & `B_16` scale-cancellation).
- Snapshot root: `$HOME/.cache/aletheia-snaps/sigma_q_audit/r1/` (clean copy excluding `.lake/build`, `.git`, `__pycache__`; `chmod -R a-w`; delete cleanly post-verdict so `SNAP_GONE=1`).

## Blinded External Verification (`SOP-11`)
1. Run blinded external R1 audit via `scripts/ext_worker_run.py` using **`commandcode`** with **`deepseek-v4-pro`** (fail-closed `rc=2`, fallback `qwen`/`qwen4-max` ONLY if commandcode fails; **ZERO Claude** per H4; **ZERO model/vendor/tier/CLI names inside the audit prompt itself**!).
2. Instruct the external reviewer to ruthlessly audit `Spec.lean`, `VerifyAxioms.lean`, `PREREGISTRATION.md`, `verify_sigma_quarter.py`, `test_sigma_quarter.py`, `results.json`, `REPORT.md` (vacuity, universal vs finite-instance proofs, `121/202`, `441<451<505<802`, `32/57`, `g16`/`g64` sim fairness, strict JSON, R5 controls, `3x -I` determinism). Return `P0`/`P1`/`P2` + verdict (`PASS` iff `0 P0` and `0 P1`, else `REVISE`).
3. Independently verify on live target (CPU-only, `nice -n 10`):
   - `lake build -R` + `leanchecker --fresh Spec,VerifyAxioms` `RC=0` (`157/157`, `0` forbidden axioms).
   - `3x -I -B` bit-identical on `verify_sigma_quarter.py` & `test_sigma_quarter.py`.
   - `aletheia mutate --max-mutants 0` on `verify_sigma_quarter.py`.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/studies/sigma_quarter_commensurability" --safety-scan --include-host-hygiene --prereg-check --plan-commit a2b225c --data-commit 132e067 --lean-audit --allow-project-import Spec --strict-ancestors` (`0` findings).
4. Save critique to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SIGMA_Q_R1.md`, write `$HOME/Projects/expedition/verification/reports/AUDIT_SIGMA_QUARTER_R1.md`, append row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, run `audit-check` on report (`0` findings), remove snapshot (`SNAP_GONE=1`).

## Done Contract
Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `PASS`/`REVISE`, `P0|P1|P2`, P0/P1 list if any, Lean/mutate/audit receipts, report path + SHA-256, `SNAP_GONE=1`) and `swarm_wait(since=<head>)` in the SAME final turn.
