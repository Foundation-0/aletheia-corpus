# Council Router Brief: `council-q129-a1-r2` — Blinded R2 Confirmation Audit of `Track S261 / EXP-Q129` Arm 1

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` and follow `SOP-11`, `SOP-17`, and `SOP-20`.
Keep total context `<200K` (`rg -n` and `<=120L` slices only; external CLI inspects full snapshot tree).

## Target & Assignment
- **Target directory:** `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm1_smooth_dag_theory/`
- **Read-only anchors (copy into snapshot):**
  - `$HOME/Projects/expedition/track-s261-transverse-interpretability/PREREG_Q129.md`
  - Prior R1 defect list ONLY (strip model/vendor/CLI headers before passing to blinded auditor — NEVER include model/vendor/CLI names inside the blinded prompt!). Read `$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM1_R1.md` yourself so you include a neutral, blinded checklist of `P1-1` and `P2-1..P2-5` for R2 verification!
- **External CLI Router (`H4` non-Claude):** Run via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` using **`--cli muse --model muse-wonder-full-1.0`** (RO flags per `profiles/council-router.md`: `--reasoning-effort low --max-model-steps 24 --disable-write --disable-shell --approval-mode never --json` + L1 `"SINGLE agent; 0 workflow tools"`).
- **Snapshot Discipline (`SOP-11`):** Create ONE clean snapshot at `$HOME/.cache/aletheia-snaps/s261_arm1_r2_audit/` (`chmod -R a-w`). Run independent live checks YOURSELF in `/tmp/s261_arm1_r2_audit_run` (`lake build && lake env lean VerifyAxioms.lean`, `3x` `python3 -I -B arm1_verify.py --check`, `python3 -I -B arm1_verify.py --test`, `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <file> --safety-scan --include-host-hygiene --strict-ancestors --lean-audit`, workspace hygiene `LAKE=0/PYC=0/ELF=0/CRLF=0/SYMLINKS=0`) and pass the concise live results + read-only snapshot path to the blinded auditor.
- **STRICT BLINDING (`SOP-11`):** Include **ZERO** model names, vendor names, tier names, or CLI names inside the prompt given to the external auditor!
- **R2 Audit Focus:** Confirm EVERY SINGLE ONE of `P1-1` + `P2-1..P2-5` is genuinely closed AND check that the newly added Lean theorem (`bilinearGate_directional_deriv_exact`), state-machine lexer, ancestor `O_DIRECTORY|O_NOFOLLOW` walk, and 23 tamper tests introduced **ZERO** regressions (`0 P0 / 0 P1 / 0 P2`).
- **Report Output:** Write final R2 report (recording exact `harness / model` `muse / muse-wonder-full-1.0` ONLY in report header & `AUDIT_LOG.md`, NEVER in blinded prompt) to `$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM1_R2.md`, verify `audit-check --safety-scan --include-host-hygiene`, append 1 entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, and **DELETE** `$HOME/.cache/aletheia-snaps/s261_arm1_r2_audit/` + `/tmp/s261_arm1_r2_audit_run` (`chmod -R u+w` first + `rm -rf` + `rmdir` check).

## Closing Protocol (`SOP-17` — MANDATORY)
Post a concise `<=8`-line / `<=1,500 B` `[done]` summary to the swarm board with R2 verdict (`PASS — DEFECTS: NONE` or exact remaining `P0/P1/P2`), live Lean/Python parity, and SHA-256 of `AUDIT_S261_Q129_ARM1_R2.md`, and call `swarm_wait(since=<last_seq>)` in the **SAME final turn**. Never end with `tool_calls=[]`.
