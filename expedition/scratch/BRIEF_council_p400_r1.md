# Brief: council-p400-r1 (Blinded External R1 Audit of `studies/p400_beckmann_bbp_exact/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.

## Target & Snapshot Hygiene
- Target directory: `$HOME/Projects/expedition/studies/p400_beckmann_bbp_exact/` (`78` Pure-`Init` Lean 4.36.0 theorems + exact-Q Beckmann-Hodge-Farkas & BBP early-stopping `bbp_early_stop.py`).
- Snapshot root: `$HOME/.cache/aletheia-snaps/p400_audit/r1/` (copy clean tree excluding `.lake/build`, `.git`, `__pycache__`; `chmod -R a-w`; delete cleanly via `chmod -R u+w` + `rm -rf` + `rmdir` after verdict so `SNAP_GONE=1`).

## Blinded External Verification (`SOP-11`)
1. Run blinded external audit via `scripts/ext_worker_run.py` using **`commandcode`** with **`deepseek-v4-pro`** (fail-closed `rc=2`, fallback `qwen`/`qwen4-max` ONLY if commandcode errors; **ZERO Claude** per H4; **ZERO model/vendor/tier/CLI names inside the audit prompt itself**!).
2. Instruct the external reviewer to perform a ruthless adversarial audit of:
   - `Spec.lean` & `VerifyAxioms.lean` (vacuity, trivial/hardcoded theorems, hidden axioms, `lakefile.toml` packages, Lean lexer/checker soundness, universal quantification vs finite-instance tricks).
   - `PREREGISTRATION.md`, `verify_p400.py`, `bbp_early_stop.py`, `test_p400.py`, `results.json`, `REPORT.md` (strict JSON `type(x) is int`, zero bare `assert`s, tautology traps, `R5` negative controls actually hitting real verifiers, `3x -I` determinism, overclaiming synthetic vs real LLM calibration, license/clean-room hygiene).
   - Return structured findings classified strictly as `P0` (blocking/soundness), `P1` (major defect), `P2` (minor/polish) with exact file/line references and explicit verdict (`PASS` iff `0 P0` and `0 P1`, else `REVISE`).
3. Independently run on the live target directory (CPU-only, `nice -n 10`):
   - `lake build` + `leanchecker` (`RC=0`) + `#print axioms` check (`0` `Classical.choice`/`sorryAx`/`ofReduceBool`/`trustCompiler`).
   - `3x -I -B` bit-identical check on `verify_p400.py` & `test_p400.py`.
   - `aletheia mutate` kill-rate check on `verify_p400.py`.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/studies/p400_beckmann_bbp_exact" --safety-scan --prereg-check --lean-audit --allow-project-import Spec --strict-ancestors`.
4. Save full critique to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_P400_R1.md`, write authoritative audit report `$HOME/Projects/expedition/verification/reports/AUDIT_P400_BECKMANN_BBP_R1.md`, append concise row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, verify `audit-check --safety-scan --include-host-hygiene` on the report (`0` findings), and clean up snapshot (`SNAP_GONE=1`).

## Done Contract
Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `PASS`/`REVISE`, `P0|P1|P2` counts, exact P0/P1 bullet list if any, `leanchecker`/`mutate`/`audit-check` receipts, report path + SHA-256, `SNAP_GONE=1`) and `swarm_wait(since=<head>)` in the SAME final turn.
