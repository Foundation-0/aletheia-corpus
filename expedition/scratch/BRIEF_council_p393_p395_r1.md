# Brief: council-p393-p395-r1 (Blinded External R1 Audit of `studies/p393_p395_cgls_grind/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.

## Target & Snapshot Hygiene
- Target directory: `$HOME/Projects/expedition/studies/p393_p395_cgls_grind/` (`84` Pure-`Init` Lean 4.36.0 theorems + `30x4=120` live `grind`/`omega`/`decide`/constructive axiom tomography + exact-Q CGLS & ABBA/Thue-Morse thermal cancellation).
- Snapshot root: `$HOME/.cache/aletheia-snaps/p393_p395_audit/r1/` (copy clean tree excluding `.lake/build`, `.git`, `__pycache__`; `chmod -R a-w`; delete cleanly via `chmod -R u+w` + `rm -rf` + `rmdir` after verdict so `SNAP_GONE=1`).

## Blinded External Verification (`SOP-11`)
1. Run blinded external audit via `scripts/ext_worker_run.py` using **`qwen`** with **`qwen4-max`** (fail-closed `rc=2`, fallback `commandcode`/`deepseek-v4-pro` ONLY if qwen errors; **ZERO Claude** per H4; **ZERO model/vendor/tier/CLI names inside the audit prompt itself**!).
2. Instruct the external reviewer to perform a ruthless adversarial audit of:
   - `Spec.lean` & `VerifyAxioms.lean` (`84` theorems, vacuity, universal vs finite-instance checks, `lakefile.toml` `0` packages, `-DwarningAsError`, axiom cleanliness).
   - `PREREGISTRATION.md`, `verify_p393_p395.py`, `test_p393_p395.py`, `results.json`, `REPORT.md` (live `grind`/`omega` tomography claims, whether `omega` `∧`-leak and `constructor <;> omega` clearance are genuinely demonstrated on live Lean 4.36.0 and not mocked/hardcoded, exact-Q CGLS & ABBA/Thue-Morse thermal math, strict JSON `type(x) is int`, zero bare `assert`s, `R5` negative controls hitting real verifiers, `3x -I` determinism, clean-room licensing).
   - Return structured findings classified strictly as `P0`, `P1`, `P2` with exact file/line references and explicit verdict (`PASS` iff `0 P0` and `0 P1`, else `REVISE`).
3. Independently run on the live target directory (CPU-only, `nice -n 10`):
   - `lake build` + `leanchecker Spec` & `--fresh VerifyAxioms` (`RC=0`) + `#print axioms` check (`0` `Classical.choice`/`Quot.sound`/`sorryAx`/`ofReduceBool`/`trustCompiler`).
   - `3x -I -B` bit-identical check on `verify_p393_p395.py` & `test_p393_p395.py`.
   - `aletheia mutate` kill-rate check on `verify_p393_p395.py`.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/studies/p393_p395_cgls_grind" --safety-scan --include-host-hygiene --prereg-check --lean-audit --allow-project-import Spec --strict-ancestors`.
4. Save full critique to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_P393_P395_R1.md`, write authoritative audit report `$HOME/Projects/expedition/verification/reports/AUDIT_P393_P395_CGLS_GRIND_R1.md`, append concise row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, verify `audit-check --safety-scan --include-host-hygiene` on the report (`0` findings), and clean up snapshot (`SNAP_GONE=1`).

## Done Contract
Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `PASS`/`REVISE`, `P0|P1|P2` counts, exact P0/P1 bullet list if any, `leanchecker`/`mutate`/`audit-check` receipts, report path + SHA-256, `SNAP_GONE=1`) and `swarm_wait(since=<head>)` in the SAME final turn.
