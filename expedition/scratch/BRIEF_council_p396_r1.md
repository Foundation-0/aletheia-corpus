# Brief: council-p396-r1 (Blinded External R1 Audit of `studies/p396_cispo_muon_exact/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.

## Target & Snapshot Hygiene
- Target directory: `$HOME/Projects/expedition/studies/p396_cispo_muon_exact/` (`83` Pure-`Init` Lean 4.36.0 theorems: CISPO vs GRPO anti-collapse RL, 49-piece universal Bernstein Polar-Express `[0.9969, 1.0018]` spectral band proof, `192D = 3×64` `I_3 ⊗ (H_4 ⊗ Had.16.3)` zero-pad/0.0 BF16 orthog, plus drop-in `cispo_objective.py`).
- Snapshot root: `$HOME/.cache/aletheia-snaps/p396_audit/r1/` (copy clean tree excluding `.lake/build`, `.git`, `__pycache__`; `chmod -R a-w`; delete cleanly via `chmod -R u+w` + `rm -rf` + `rmdir` after verdict so `SNAP_GONE=1`).

## Blinded External Verification (`SOP-11`)
1. Run blinded external audit via `scripts/ext_worker_run.py` using **`grok`** with **`grok-4.7`** (fail-closed `rc=2`, fallback `qwen`/`qwen4-max` or `commandcode`/`deepseek-v4-pro` ONLY if grok errors/times out; **ZERO Claude** per H4; **ZERO model/vendor/tier/CLI names inside the audit prompt itself**!).
2. Instruct the external reviewer to perform a ruthless adversarial audit of:
   - `Spec.lean` & `VerifyAxioms.lean` (`83` theorems — especially scrutinize the 49-piece universal Bernstein Polar-Express proof for edge gaps, interval coverage `[10^-5, 1]`, degree/scaling bugs, vacuity, `lakefile.toml` `0` packages, axiom cleanliness, and `192D` orthogonality / non-involutivity `U^T` proof!).
   - `PREREGISTRATION.md`, `verify_p396.py`, `cispo_objective.py`, `test_p396.py`, `results.json`, `REPORT.md` (exact-Q verifications, whether CISPO vs GRPO toy RL sim is honest & non-rigged, strict JSON `type(x) is int`, zero bare `assert`s, `R5` controls hitting real verifiers, `3x -I` determinism, clean-room zero reuse from `license:null`).
   - Return structured findings classified strictly as `P0`, `P1`, `P2` with exact file/line references and explicit verdict (`PASS` iff `0 P0` and `0 P1`, else `REVISE`).
3. Independently run on the live target directory (CPU-only, `nice -n 10`):
   - `lake build` + `leanchecker --fresh VerifyAxioms` (`RC=0`) + `#print axioms` check (`0` `Classical.choice`/`sorryAx`/`ofReduceBool`/`trustCompiler`).
   - `3x -I -B` bit-identical check on `verify_p396.py` & `test_p396.py`.
   - `aletheia mutate` kill-rate check on `verify_p396.py`.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/studies/p396_cispo_muon_exact" --safety-scan --include-host-hygiene --prereg-check --lean-audit --allow-project-import Spec --strict-ancestors`.
4. Save full critique to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_P396_R1.md`, write authoritative audit report `$HOME/Projects/expedition/verification/reports/AUDIT_P396_CISPO_MUON_R1.md`, append concise row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, verify `audit-check --safety-scan --include-host-hygiene` on the report (`0` findings), and clean up snapshot (`SNAP_GONE=1`).

## Done Contract
Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `PASS`/`REVISE`, `P0|P1|P2` counts, exact P0/P1 bullet list if any, `leanchecker`/`mutate`/`audit-check` receipts, report path + SHA-256, `SNAP_GONE=1`) and `swarm_wait(since=<head>)` in the SAME final turn.
